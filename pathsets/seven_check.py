"""Read complete BFS byte trees, validate all paths and count every forbidden prefix set."""
from pathlib import Path
from math import comb
import sys


def prefix_counts(tree, m):
    # Each bit represents one of the 64 paths of length 6.
    avoid = [(1 << 64) - 1 for _ in range(m)]
    for i in range(64):
        pos = i + 64
        while pos > 1:
            avoid[tree[pos - 1]] &= ~(1 << i)
            pos >>= 1
    bad = [0] * 8

    def visit(start, size, paths):
        if not paths:
            for j in range(size, 8):
                bad[j] += comb(m - start, j - size)
        elif size < 7:
            for a in range(start, m):
                visit(a + 1, size + 1, paths & avoid[a])
    visit(0, 0, (1 << 64) - 1)
    return bad


def verify(m):
    assert 26 <= m <= 30
    leaves = 1 << (m - 7)
    tree = Path(__file__).with_name(f"seven_{m}.bin").read_bytes()
    assert len(tree) == leaves * 2 - 1 and tree[0] == m
    seen = bytearray(1 << (m - 3))

    def walk(i, available):
        if i > 1:
            bit = 1 << tree[i - 1]
            assert bit & available
            available ^= bit
        if i < leaves:
            walk(i * 2, available)
            walk(i * 2 + 1, available)
        else:
            assert available.bit_count() == 7
            seen[available >> 3] |= 1 << (available & 7)

    walk(1, (1 << m) - 1)
    distinct = sum(x.bit_count() for x in seen)
    if m == 26:
        assert distinct == leaves
    else:
        assert distinct == comb(m, 7) - comb(m, 5) - 5 * (30 - m)
        failure = prefix_counts(tree, m)
        assert failure == [0, 0, 1, m, comb(m, 2), comb(m, 3), comb(m, 4), comb(m, 7) - distinct]
        print(f"m={m} forbidden={failure}", flush=True)
    print(f"m={m} leaves={leaves} distinct={distinct}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to check assertions.")
    for m in (list(map(int, sys.argv[1:])) or range(26, 31)):
        verify(m)
