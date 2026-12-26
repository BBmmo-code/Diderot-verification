"""Independent top-down checks of complete labellings and shallow obstruction counts."""
import json
from itertools import combinations
from math import comb
from pathlib import Path
from sys import argv


def inspect(m, d):
    path = Path(__file__).with_name(
        f"seven_{m}.bin" if d == 7 else f"seed4_{m}_{d}.json")
    tree = path.read_bytes() if d == 7 else json.loads(path.read_text(encoding="utf-8"))
    leaf = 1 << (m - d)
    assert len(tree) == 2 * leaf - 1 and type(tree[0]) is int and tree[0] == m
    if (m, d) == (14, 4):
        assert tree[1:15] == list(range(14))
    outputs = set()
    full = (1 << m) - 1

    def walk(i, used):
        if i >= leaf:
            assert used.bit_count() == m - d
            outputs.add(used)
            return
        for child in (2 * i, 2 * i + 1):
            x = tree[child - 1]
            assert type(x) is int and 0 <= x < m and not used >> x & 1
            walk(child, used | (1 << x))

    walk(1, 0)
    print(path.name, "leaves", leaf, "distinct", len(outputs), flush=True)
    if m in (13, 17, 22, 26):
        assert len(outputs) == leaf
        return

    # Bit p records the occurrence of one label on the p-th prefix path.
    width = 1 << (d - 1)
    masks = [0] * m
    for p in range(width):
        node = width + p
        while node > 1:
            masks[tree[node - 1]] |= 1 << p
            node //= 2
    all_paths = (1 << width) - 1
    losses = []
    for j in range(d + 1):
        lost = 0
        for omission in combinations(range(m), j):
            hit = 0
            used = full
            for x in omission:
                hit |= masks[x]
                used -= 1 << x
            lost += hit == all_paths
            if j == d:
                assert (used in outputs) == (hit != all_paths), (m, d, omission)
        losses.append(lost)
    print("  prefix losses", losses, flush=True)
    expected = [0, 0] + [comb(m, j - 2) for j in range(2, d + 1)]
    if d == 7:
        expected[d] += 5 * (30 - m)
    assert losses == expected


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Re-run without -O.")
    if len(argv) == 1:
        for d, b in [(4, 14), (5, 18), (6, 23)]:
            for m in (b - 1, b):
                inspect(m, d)
    else:
        for m in map(int, argv[1:]):
            inspect(m, 7)
