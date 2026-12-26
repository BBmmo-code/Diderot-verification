"""Evaluate the short formulae. For other inputs report the location of the exact expression."""
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from construct_mod import layout


def full_length(d):
    return 3*d - 2*((d+7)//8) - int(d in (2, 3, 4, 5, 10, 11))


def threshold(d):
    return (2 if d % 2 else 3)*(1 << ((d+1)//2))-2


def deficit(m, d):
    if d % 2:
        return 5*max(0, threshold(d)-m)
    a = 1 << (d//2)
    return (2*max(0, 3*a-2-m) + 4*max(0, 9*a//4-2-m)
            + 8*max(0, 5*a//2-2-m))


def short_formula(n, r):
    if not 1 <= r <= n:
        raise ValueError("require 1 <= r <= n")
    m, k, d = n-1, r-1, n-r
    if not k or not d:
        return 1
    if k <= full_length(d):
        return 1 << k
    if d == 1:
        return m
    if d <= 8 or (d >= 43 and m >= threshold(d-1)):
        correction = 0 if d <= 6 else deficit(m, d)
        return comb(m, d)-comb(m, d-2)-correction
    if d < 43 and m >= max(d*d, layout(d)[2]):
        return comb(m, d)-comb(m, d-2)
    return None


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("python -B value_plus.py n r")
    n, r = map(int, sys.argv[1:])
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    ans = short_formula(n, r)
    if ans is not None:
        print(f"M({n},{r}) = {ans}")
    else:
        m, d = n-1, n-r
        print(f"m={m} k={r-1} d={d}. No short case here.")
        print("Use Theorem 4, equations (4)-(8), or the companion matrix algorithm.")
        if m >= threshold(d-1):
            print("Upper bound:", min(1 << (r-1), comb(m, d)-comb(m, d-2)-deficit(m, d)))
        print("The large integer expression was not evaluated.")

