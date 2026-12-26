"""Finite consistency checks for the colored-grid and wreath-product note.
Run with Python 3.10+ and assertions enabled. Standard library only.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random


def check_kernel():
    # 1D affinity squared. Factor out q^(b/2), then the two tails are rational.
    for s in list(range(1, 100)) + [1000, 10**6]:
        q = 1 - F(1, 2*s)
        assert 2*q/(1-q*q) <= 2*s
        if s <= 1000:
            assert q**s >= F(1, 2)
        assert 4*q/(1+q)**2 <= 1 - F(1, 16*s*s)
        for b in range(41):
            middle = (b+1)*(1-q)/(1+q)
            tails = 2*q/(1+q)
            assert middle+tails == 1+b*(1-q)/(1+q)
            assert q**b * (middle+tails)**2 <= (4*q/(1+q)**2)**b
    # Bound both infinite series by replacing exponentials by powers of 1/16.
    assert sum(F(3**i, factorial(i)) for i in range(5)) > 16
    x = F(1, 16)
    series = x/(1-x)**2 - x
    assert series == F(31, 3600)
    assert series/8 < F(1, 512)
    assert series/16 < F(1, 1000)
    assert (F(1, 16)-F(1, 512))*F(3, 4) > F(1, 32)
    assert F(1, 32)-F(1, 1000) > F(1, 40)


def radius(k, s):
    assert k > 0 and k & (k-1) == 0
    return k*128*s*s*(k.bit_length()-1) + (k-1)*s


def dist(x, y):
    return abs(x[0]-y[0])+abs(x[1]-y[1])


def extract(path, start, k, s):
    assert dist(path[start], path[-1]) >= radius(k, s)
    if k == 1:
        return [path[start]]
    left = extract(path, start, k//2, s)
    gap = k*128*s*s
    i = len(path)-1
    while min(dist(path[i], u) for u in left) >= gap:
        i -= 1
        assert i >= start
    right = extract(path, i+1, k//2, s)
    assert min(dist(u, v) for u in left for v in right) >= gap
    assert min(dist(u, right[0]) for u in left) <= gap+s
    assert max(dist(path[start], u) for u in left+right) <= radius(k, s)
    return left+right


def check_witnesses():
    rng = Random(37529)
    for s, m in product((1, 2, 4), (1, 2, 4, 8, 16)):
        path = [(0, 0)]
        while path[-1][0] < radius(m, s):
            x, y = path[-1]
            step = rng.randint(1, s)
            dx, dy = rng.choice(((1,0), (1,0), (1,0), (-1,0), (0,1), (0,-1)))
            path.append((x+dx*step, y+dy*step))
        assert all(dist(x, y) <= s for x, y in zip(path, path[1:]))
        leaves = extract(path, 0, m, s)
        assert len(set(leaves)) == m
        for j in range(1, m.bit_length()):
            k = 1 << j
            pairs = sum((i^l).bit_length() == j for i in range(m) for l in range(i))
            assert pairs == m*k//4


def check_lamps():
    for s in range(1, 15):
        k = 3*s+1
        period = k*s
        # The forbidden block [0,s) can be translated to any other block.
        for x in range(-period, period):
            if x % period < s:
                continue
            for y in range(x-s, x+s+1):
                if y % period >= s:
                    assert x//period == y//period
    # Directed-neighbour counting for every nonempty subset of the 4-cube.
    n = 4
    for a in range(1, 1 << (1 << n)):
        subset = [x for x in range(1 << n) if (a >> x) & 1]
        d = max((x ^ y).bit_count() for x in subset for y in subset)
        near = set(subset) | {x ^ (1 << j) for x in subset for j in range(n)}
        assert (d+1)*len(near) >= (n-d)*len(subset)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_kernel()
    check_witnesses()
    check_lamps()
    print('OK: 101 kernel parameters, series bounds, 15 paths, 14 lamp scales, 65535 cube subsets')
