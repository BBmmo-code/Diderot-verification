"""Validate breadth-first d=8 witnesses with integer masks, no Java dependency."""
from pathlib import Path
from math import comb
import sys


CERTIFICATES = {
    30: ("eight_30.bin", 0, None),
    31: ("eight_31.bin", 98, "eight_prefix_7.bin"),
    32: ("eight_free_32.bin", 84, "lift_free_32.bin"),
}


def prefix_counts(tree, extra):
    # Record the paths that avoid each label, then intersect over an omission set.
    m, depth = tree[0], 7
    all_paths = (1 << (1 << depth)) - 1
    avoid = [all_paths] * m
    for i in range(1 << depth):
        pos = i + (1 << depth)
        while pos > 1:
            bit = 1 << i
            label = tree[pos - 1]
            assert avoid[label] & bit
            avoid[label] ^= bit
            pos >>= 1
    bad = [0] * 9

    def visit(first, size, viable):
        if viable == 0:
            for j in range(size, 9):
                bad[j] += comb(m - first, j - size)
        elif size < 8:
            for a in range(first, m):
                visit(a + 1, size + 1, viable & avoid[a])

    visit(0, 0, all_paths)
    expected = [0, 0] + [comb(m, i) for i in range(7)]
    expected[8] += extra
    assert bad == expected, bad
    print(f"m={m} depth={depth} forbidden={bad}", flush=True)
    return comb(m, 8) - bad[8]


def verify(m):
    name, extra, prefix = CERTIFICATES[m]
    tree = Path(__file__).with_name(name).read_bytes()
    leaves = 1 << (m - 8)
    assert len(tree) == 2 * leaves - 1 and tree[0] == m
    if prefix:
        assert tree[:255] == Path(__file__).with_name(prefix).read_bytes()
    expected = leaves if m == 30 else prefix_counts(tree, extra)
    seen = bytearray(1 << (m - 3))

    def walk(i, remaining):
        if i > 1:
            bit = 1 << tree[i - 1]
            assert bit & remaining, i
            remaining ^= bit
        if i < leaves:
            return walk(2 * i, remaining) + walk(2 * i + 1, remaining)
        assert remaining.bit_count() == 8
        j = remaining >> 3
        b = 1 << (remaining & 7)
        if seen[j] & b:
            return 0
        seen[j] |= b
        return 1

    distinct = walk(1, (1 << m) - 1)
    print(f"m={m} leaves={leaves} distinct={distinct}", flush=True)
    assert distinct == expected, (distinct, expected)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    for m in list(map(int, sys.argv[1:])) or CERTIFICATES:
        verify(m)