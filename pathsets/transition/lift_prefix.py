"""Construct and check the nested seven-level prefixes for m = 32,...,46."""
from math import comb
from pathlib import Path

BASE = [
    0, 32, *range(30),
    28, 23, 27, 25, 30, 26, 29, 31, 31, 22, 24, 28, 30, 25, 23, 29,
    19, 30, 14, 20, 15, 18, 21, 31, 30, 18, 16, 20, 15, 19, 17, 31,
    30, 13, 19, 24, 29, 18, 22, 10, 25, 12, 22, 28, 23, 10, 27, 24,
    27, 17, 23, 26, 29, 13, 30, 11, 28, 26, 14, 22, 24, 13, 27, 10,
    15, 17, 16, 7, 6, 28, 18, 26, 29, 20, 16, 8, 19, 27, 14, 17,
    15, 24, 8, 14, 21, 9, 19, 22, 20, 24, 23, 6, 9, 14, 21, 18,
    18, 20, 11, 29, 11, 22, 10, 21, 20, 30, 13, 26, 24, 30, 12, 20,
    20, 24, 19, 21, 10, 20, 13, 24, 25, 28, 19, 20, 13, 19, 21, 28,
    12, 25, 10, 15, 11, 16, 15, 30, 15, 17, 10, 26, 23, 25, 14, 26,
    17, 24, 13, 16, 12, 16, 11, 13, 11, 16, 15, 22, 15, 17, 16, 22,
    26, 29, 6, 21, 8, 29, 9, 27, 7, 27, 9, 15, 15, 21, 7, 17,
    17, 19, 7, 26, 17, 28, 6, 9, 7, 9, 26, 28, 6, 28, 7, 30,
    6, 21, 7, 17, 17, 21, 7, 25, 15, 17, 14, 25, 6, 24, 8, 17,
    8, 16, 9, 22, 9, 30, 14, 16, 7, 16, 20, 25, 7, 24, 8, 23,
]

# First tuple gets the new label. Each vertex of the second tuple
# receives its parent's old label before that parent is changed.
STEPS = [
    ((33, 43, 52, 61), (66, 86, 104, 122)),
    ((35, 47, 53, 59), (71, 95, 107, 119)),
    ((38, 60, 81, 92, 100, 108), (77, 121)),
    ((32, 51, 87, 90, 117, 123), (64, 103)),
    ((46, 57, 65, 73, 99, 109), (93, 114)),
    ((34, 50, 85, 91, 113, 124), (69, 101)),
    ((41, 48), ()), ((42, 62), ()), ((45, 54), ()), ((37, 58), ()),
    ((44, 59), ()), ((35, 61), ()), ((40, 63), ()), ((33, 49), ()),
]


def trees():
    tree = BASE.copy()
    yield tree
    for t, (fresh, moved) in enumerate(STEPS, start=32):
        tree = tree.copy()
        for v in moved:
            tree[v] = tree[v // 2]
        for v in fresh:
            tree[v] = t
        tree[1] = t + 1
        yield tree


def paths(tree):
    masks = [0] * 256
    for v in range(2, 256):
        assert 0 <= tree[v] < tree[1]
        bit = 1 << tree[v]
        assert not masks[v // 2] & bit
        masks[v] = masks[v // 2] | bit
    return masks[128:]


def losses(rows, m):
    hit = [0] * m
    for j, path in enumerate(rows):
        while path:
            x = path & -path
            hit[x.bit_length() - 1] |= 1 << j
            path ^= x
    counts = [0] * 9

    def visit(survive, rejected, size):
        if not survive:
            free = m - size - rejected.bit_count()
            for k in range(size, 9):
                counts[k] += comb(free, k - size)
        elif size < 8:
            choices = rows[survive.bit_length() - 1] & ~rejected
            while choices:
                x = choices & -choices
                visit(survive & ~hit[x.bit_length() - 1], rejected, size + 1)
                rejected |= x
                choices ^= x

    visit((1 << 128) - 1, 0, 0)
    return counts


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O")
    prior = None
    for tree in trees():
        m = tree[1]
        rows = paths(tree)
        if prior is not None:
            t = 1 << (m - 1)
            assert all(b & ~(a | t) == 0 for a, b in zip(prior, rows))
        changed = 0 if prior is None else sum(a != b for a, b in zip(prior, rows))
        bad = losses(rows, m)
        deficit = 2 * (46 - m) + 4 * max(34 - m, 0) + 8 * max(38 - m, 0)
        assert bad[:8] == [0, 0] + [comb(m, j) for j in range(6)]
        assert bad[8] == comb(m, 6) + deficit
        path = Path(__file__).with_name(f"lift_free_{m}.bin")
        assert path.read_bytes() == bytes(tree[1:])
        print(f"{m} changed={changed} deficit={deficit} reachable={comb(m, 8) - bad[8]}")
        prior = rows


if __name__ == "__main__":
    verify()
