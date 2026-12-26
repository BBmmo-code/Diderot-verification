"""Rational checks for the transition estimates. No imports from the construction."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, sqrt


def earlier_bounds():
    d = 100
    a = 2**50
    cost = 2**31 * (d+6)**2 + 2**28 + 2**7 + 2*d + 1
    rho = F(864*d**4, a)
    small = 4**(d-1) * rho**8 / d**14 / (1-rho)
    large = F(96**2*d**4, a)**d / (4*(1-F(96*d*d, a)))
    assert 8*cost < a and rho < F(1, 2) and small < F(1, 2) and large < F(1, 2)
    assert (d+1)**8 < 2*d**8 and (d+1)**18 < 4*d**18
    print(f"d=100 small={float(small):.12g} large={float(large):.12g}")
    d = 65
    triples = sum((r+1)*(7-r) for r in range(7))
    assert triples == 84
    cost = triples * 2**10 * (d+6)**2 + 2**28 + 2**7 + 2*d + 1
    cost2 = F((8*cost)**2, 2**d)
    first = F(4**(d+7)*d**2 * (8*comb(d+8, 2))**8, factorial(8)*2**(4*d))
    step2 = F((72*d**4)**2, 2**d)
    base2 = F((9216*d**3)**2, 2**d)
    assert cost2 < F(855, 1000) and first < F(49, 1000)
    assert step2 < F(45, 1000) and base2 < F(174, 1000)
    assert (d+7)**4 < 2*(d+6)**4 and (d+1)**8 < 2*d**8 and (d+1)**18 < 4*d**18
    print(f"d=65 cost^2={float(cost2):.12g} first={float(first):.12g} "
          f"step^2={float(step2):.12g} base^2={float(base2):.12g}")


def forbidden(d):
    total = split = 0
    for r in range(5):
        for j in range(r+1):
            for z in range(5-r):
                n, c = d+r+z, 4-r-z
                cover = 2*(n+(n+1)*(2**c-1))
                assert cover < 2**(c+1)*(d+5)
                f = 2**(r-j+1)
                near = sum(2**h for h in range(j+z+1))
                assert 1+2*near < 2**(2+j+z) and 1+near == 2**(1+j+z)
                total += f * 2**(2+j+z) * 2**(c+1)
                split += (f//2 if j < r else f) * (1+near) * 2**(c+1)
    assert (total, split) == (8960, 3200)
    return total*(d+5), split*(d+5)


def check(d):
    a, A = (d+1)//2, 2**((d+1)//2)
    palette = (3*A//2 if d % 2 else 2*A)-2
    assert palette-3*d >= A and a-2-4 > 4
    weight = 0
    for t in range(d//2, a+2):
        s = 2*t-d+1
        groups = 2**(s+1) if s < 2 else 2**s
        assert t-4 >= s+1 and 2*t-s+1 == d
        assert 2**(t-s+1)//(2 if s < 2 else 1) >= A//4
        weight += groups*2**(a+1-t)
    assert weight + 8 - 1 <= 39
    for t in range(a+2, d):
        s = 2*t-d+1
        assert palette-((s+2)*2**(d-t)-2) >= A//4
    D0, split = forbidden(d)
    unique = D0 + 40*5*128 + 32 + 3*d+1
    branch = split + 39*22*3*128 + 32 + 3*d+1
    old = D0 + 39*22*5*128 + 32 + 3*d+1
    assert max(unique, branch) < A//8 and (old < A//8) == (d >= 45)
    assert D0+2*8960 < 2*D0 and 16*(d+2)**18 < 2**9*d**18
    assert (d+2)**2 < 2*d**2 and (d+2)**5 < 4*d**5
    assert all(h+1-2*(h-d-4) >= d+2 for h in range(d+5, d+8))
    step = F(200*d**2, A)
    prev = None
    direct = F()
    for h in range(d+8, 3*d+1):
        e = h+1-d
        central = comb(2*h, h)
        assert central**2*(h+1) <= 16**h
        term = F(8*comb(h+1, 2), A)**e / factorial(e)
        direct += central//(h+1) * term
        q2 = F(16**h, (h+1)**3) * term**2
        if prev is None:
            first2 = q2
        else:
            assert q2 < step**2 * prev
        prev = q2
    eta, base = F(4*d*d, A), F(576*d**5, A**2)
    large = base**d/(4*(1-eta))
    assert first2 < F(868, 1000)**2 and step < F(93, 1000)
    assert first2 < (F(96, 100)*(1-step))**2 and direct < F(96, 100)
    assert eta < F(2, 1000) and base < F(6, 1000) and large < F(1, 100)
    if d >= 45:
        assert first2 < F(51, 1000)**2 and step < F(51, 1000)
        assert base < F(2, 1000)
    print(f"d={d} D0={D0} old={old} split={branch} unique40={unique} A/8={A//8}")
    print(f"  Q9={sqrt(first2):.12g} step={float(step):.12g} "
          f"geometric={sqrt(first2)/(1-step):.12g} Catalan={float(direct):.12g}")
    print(f"  eta={float(eta):.12g} base={float(base):.12g} large={float(large):.12g}")


def suffix(items, reserves):
    if len(items) == 1:
        yield ()
        return
    first, *rest = items
    for path in suffix(rest, reserves):
        yield (first, *path)
    if reserves:
        for path in suffix(rest, reserves[1:]):
            yield (reserves[0], *path)
    else:
        for path in suffix(items[:-1], reserves):
            yield (items[-1], *path)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    earlier_bounds()
    for d in (43, 44, 45, 46):
        check(d)
    for n in range(1, 11):
        for d in range(1, n+1):
            labels = set(range(n+d-1))
            paths = list(suffix(list(range(n)), list(range(n, n+d-1))))
            assert len(paths) == 2**(n-1) and all(len(set(p)) == n-1 for p in paths)
            missed = {frozenset(labels.difference(p)) for p in paths}
            assert all(frozenset(S) in missed for S in combinations(range(n), d))
    print("55 fixed suffix trees OK")
