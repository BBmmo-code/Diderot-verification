"""Exact arithmetic for the three estimates, including the d = 63,64 extension."""
from fractions import Fraction
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O")

triples = sum(1 for r in range(7) for j in range(r + 1) for z in range(7 - r))
assert triples == 84
for d in (63, 64, 65):
    unit = triples * 2**10 * (d + 6)
    cost0 = unit * (d + 6)
    cost1 = cost0 + 2**28 + 2**7
    tight = unit * 5 + 2**28 + 2**7
    A = 2 ** ((d + 1) // 2)
    q8_num = 4 ** (d + 7) * d**2 * (8 * comb(d + 8, 2)) ** 8
    if d == 65:
        ratio2 = Fraction((8 * (cost1 + 2*d + 1))**2, 2**d)
        step2 = Fraction((72 * d**4)**2, 2**d)
        first = Fraction(q8_num, 2**(4*d) * factorial(8))
        base2 = Fraction((9216 * d**3)**2, 2**d)
        assert ratio2 < Fraction(855, 1000) and step2 < Fraction(45, 1000)
        assert first < Fraction(49, 1000) and base2 < Fraction(174, 1000)
        assert Fraction(d + 7, d + 6)**4 < 2
        assert Fraction(d + 1, d)**8 < 2 and Fraction(d + 1, d)**18 < 4
        print(d, cost0, cost1, *(float(x) for x in (ratio2, step2, first, base2)))
    else:
        assert 8 * max(cost0, tight + 2*d + 1) < A
        first = Fraction(q8_num, A**8 * factorial(8))
        step = Fraction(72 * d**4, A)
        base = Fraction(9216 * d**3, A)
        eta = Fraction(32 * d**2, A)
        assert first < Fraction(3, 20) and step <= Fraction(9, 32)
        assert first / (1 - step) < Fraction(1, 2)
        assert eta < Fraction(1, 2) and base <= Fraction(9, 16)
        assert base**d / (4 * (1 - eta)) < Fraction(1, 2)
        print(d, cost0, tight, *(float(x) for x in (first, step, base)))
