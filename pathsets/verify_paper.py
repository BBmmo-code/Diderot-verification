"""Small certificates in the manuscript, with direct exhaustive prefix tests."""
from itertools import combinations
from pathlib import Path
import json
from math import comb


def verify(tree, m, d, expected):
    k = m - d
    assert len(tree) == (2 << k) - 1 and tree[0] == m
    assert all(type(x) is int and 0 <= x < m for x in tree[1:])

    def labels(i):
        path = set()
        while i > 1:
            a = tree[i - 1]
            assert a not in path
            path.add(a)
            i //= 2
        return frozenset(path)

    outputs = {labels(i) for i in range(1 << k, 2 << k)}
    assert len(outputs) == expected
    print(f"m={m} d={d} leaves={1<<k} distinct={len(outputs)}")
    if m in (6, 10):
        prefix = [labels(i) for i in range(1 << (d - 1), 1 << d)]
        for j in range(d + 1):
            lost = sum(all(not p.isdisjoint(D) for p in prefix)
                       for D in combinations(range(m), j))
            assert lost == (comb(m, j - 2) if j >= 2 else 0)
        assert len(outputs) == comb(m, d) - lost


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions by running without -O.")
    seeds = json.loads(Path(__file__).with_name("enum_seeds.json").read_text())
    verify(list(map(int, "5" "01" "2323" "43414042")), 5, 2, 8)
    verify(list(map(int, "6" "01" "2534" "13240205" "3314132345452523")), 6, 2, 14)
    verify(seeds["9"], 9, 3, 64)
    verify(seeds["10"], 10, 3, 110)
