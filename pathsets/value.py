"""Formula lookup. In the remaining range return the exact matrix degree expression."""
import argparse
from math import comb
from construct_mod import layout


def full_length(d):
    best = [0]
    parts = [0, 1, 3, 6, 9, 12, 16, 19]
    for i in range(1, d + 1):
        best.append(max(best[i - j] + parts[j] for j in range(1, min(i, 7) + 1)))
    return best[d]


def formula(n, r):
    if not 1 <= r <= n:
        raise ValueError("require 1 <= r <= n")
    m, k, d = n - 1, r - 1, n - r
    if not k or not d:
        return 1
    if k <= d:
        return 1 << k
    if d == 1:
        return m
    if d <= 7:
        if m < (0, 0, 6, 10, 14, 18, 23, 27)[d]:
            return 1 << k
        correction = 5 * max(30 - m, 0) if d == 7 else 0
        return comb(m, d) - comb(m, d - 2) - correction
    if k <= full_length(d):
        return 1 << k
    if m >= d*d and m >= layout(d)[2]:
        return comb(m, d) - comb(m, d - 2)
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("r", type=int)
    args = parser.parse_args()
    answer = formula(args.n, args.r)
    if answer is not None:
        print(f"M({args.n},{args.r}) = {answer}")
    else:
        m, k = args.n - 1, args.r - 1
        H = min(1 << k, comb(m, k) - comb(m - 2, k))
        print(f"m={m} k={k} H={H}")
        print("M = degree of sum_{j=0}^H trace(G[empty,j]) z^j (Part I, Section 2).")
        print("Outside the Part I lookup. Try transition/value_plus.py. The exponential matrix computation was not run.")
