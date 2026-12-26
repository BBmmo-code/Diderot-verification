"""Standard-library check of the trees, small enumeration and collision counts."""
from collections import Counter
from functools import cache
from itertools import combinations
import json
from math import comb
from pathlib import Path


def inspect_tree(tree, m, k):
    """DFS from root, checking legality before descending either branch."""
    assert len(tree) == (2 << k) - 1 and tree[0] == m
    leaves = Counter()

    def visit(node, path):
        label = tree[node - 1]
        assert type(label) is int and 0 <= label <= m and label not in path
        path = path | {label}
        if len(path) == k + 1:
            leaves[frozenset(range(m + 1)) - path] += 1
        else:
            visit(2 * node, path)
            visit(2 * node + 1, path)

    visit(1, set())
    assert sum(leaves.values()) == 1 << k
    return leaves


def exact_families(m, k):
    """All unordered-set outputs. No permutation quotient or containment pruning."""
    @cache
    def families(prefix):
        if prefix.bit_count() == k:
            return {1 << prefix}
        choices = set()
        for a in range(m):
            if not prefix & (1 << a):
                choices.update(families(prefix | (1 << a)))
        return {left | right for left in choices for right in choices}

    results = families(0)
    return len(results), max(result.bit_count() for result in results)


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def collision_differences(m, d):
    """Expand each of h+1 boundary edges as empty or two independent subtrees."""
    # catalan[j]: the number of rooted ordered shapes of j expanded vertices.
    catalan = [1]
    for j in range(1, d + 1):
        catalan.append(sum(catalan[i] * catalan[j - i - 1] for i in range(j)))
    extensions = [1] + [0] * d
    differences = []
    for h in range(d + 1):
        extensions = [sum(extensions[i] * catalan[j - i] for i in range(j + 1))
                      for j in range(d + 1)]
        if h == 0:
            continue
        ideal = sum(extensions[j] * choose(m - 2 * (h + j), d - h - j - 1)
                    for j in range(d - h))
        assert ideal == choose(m - h + 1, d - h - 1)
        differences.append(choose(m - 2 * h + 1, d - h) - ideal)
    return differences


if __name__ == "__main__":
    seeds = json.loads(Path(__file__).with_name("enum_seeds.json").read_text())
    for m, k, expected in [(6, 4, 14), (8, 5, 32), (9, 6, 64), (10, 7, 110)]:
        tree = seeds[str(m)]
        leaves = inspect_tree(tree, m, k)
        assert len(leaves) == expected
        multiple = sorted(Counter(leaves.values()).items())
        print(f"n={m+1} r={k+1} distinct={len(leaves)} multiplicities={multiple}")
        if m in (6, 10):
            assert len(set(tree[1:7])) == 6
            missing = [s for s in combinations(range(m), m - k) if frozenset(s) not in leaves]
            print("  missing complements:", missing)
    for m, k in [(0, 0), (4, 4), (5, 3), (6, 4)]:
        count, best = exact_families(m, k)
        assert best == min(1 << k, comb(m, k) - choose(m, m - k - 2))
        print(f"n={m+1} r={k+1} families={count} best={best}")
    for m, d in [(6, 2), (10, 3), (14, 4), (18, 5), (23, 6), (27, 7)]:
        delta = collision_differences(m, d)
        assert min(delta) > 0
        print(f"m={m} d={d} delta={delta}")
    m, d = 27, 7
    ideal = comb(m, d) - comb(m, d - 2)
    assert ideal == 807300 and ideal < 1 << (m - d)
    # A repeated pair of positions in the first four levels has <=7 ancestors.
    def parents(pos):
        return {pos >> i for i in range(1, pos.bit_length())}

    assert max(len(parents(a) | parents(b)) for a, b in combinations(range(2, 32), 2)) == 7
    assert min(delta[:-1]) >= 15 and delta[-1] == 1
    assert comb(m - 6 - 6, 1) == 15
    print(f"n=28 r=21 candidate={ideal} first_ball_upper={ideal-3} (Part I, Section 5 uses all five groups)")
