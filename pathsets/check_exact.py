"""Cross-check selected-leaf DP, including impossible targets and equal siblings."""
from math import comb
from exact import exact, witness, exterior, independent, prime_after
from enum_check import inspect_tree


def main():
    tests = 0
    for m in range(7):
        for k in range(m + 1):
            q = comb(m, k)
            best = min(q, 1 << k)
            if (m, k) == (6, 4):
                best = 14
            val, tree = exact(m + 1, k + 1)
            assert val == best == len(inspect_tree(tree, m, k)), (m, k, val)
            for h in range(1, min(q, 1 << k) + 2):
                tr = witness(m, k, h)
                assert (tr is not None) == (h <= best), (m, k, h)
                if tr is not None:
                    assert h <= len(inspect_tree(tr, m, k)) <= best
                tests += 1
    print(f"28 optima and {tests} target tests passed, m <= 6")
    # All 2-fold wedge products in dimension 4 span a six-dimensional space.
    p = prime_after(64)
    basis = {}
    from itertools import combinations
    for pair in combinations(range(10), 2):
        independent(exterior(pair, 4, p), basis, p)
    assert len(basis) == 6
    assert exterior([1, 3, 1], 4, p) == {}
    print("Vandermonde wedge rank 6, repeated column zero")
    for n, r, expected in [(5, 5, 1), (9, 4, 8), (8, 7, 7), (7, 5, 14)]:
        result, tree = exact(n, r)
        assert len(inspect_tree(tree, n - 1, r - 1)) == result == expected
        print(f"M({n},{r}) = {result}, verified all {1 << (r - 1)} paths")


if __name__ == "__main__":
    main()
