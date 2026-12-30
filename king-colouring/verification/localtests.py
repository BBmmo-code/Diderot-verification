"""Check the local leading ideals and the connected examples. Python 3.10+."""

from collections import Counter
from itertools import combinations
from math import comb


def rank(rows, p):
    basis = {}
    for row in rows:
        v = row.copy()
        while any(v):
            k = next(i for i, x in enumerate(v) if x)
            if k not in basis:
                f = pow(v[k], -1, p)
                basis[k] = [(x*f) % p for x in v]
                break
            v = [(x-v[k]*y) % p for x, y in zip(v, basis[k])]
    return len(basis)


def ideals(m, p):
    layer = [[a for a in range(1 << m) if a.bit_count() == d] for d in range(m+1)]
    bad = layer[4] + (layer[5] if m == 9 else [])
    lo = m-7
    gen = {2: (1, 2, 4) if m == 8 else (2, 4), 3: (lo, 3),
           5: (lo, 5), 7: (lo,)}[p]
    evaluation = []
    prev = 0
    dims = []
    for d, masks in enumerate(layer):
        evaluation.extend([int(a & b == a) for b in bad] for a in masks)
        value = rank(evaluation, p) if d <= 5 else len(bad)
        # Once interpolation is onto, adding columns cannot change the rank.
        if d == 5:
            assert value == len(bad)
        products = ([int(a & b == a) for b in masks]
                    for j in gen if j <= d for a in layer[d-j])
        dims.append(len(masks) - rank(products, p))
        assert value - prev == dims[-1]
        prev = value
    assert dims == ([1, 7, 20, 28, 14, 0, 0, 0, 0] if m == 8
                    else [1, 9, 35, 75, 90, 42, 0, 0, 0, 0])
    print("m", m, "p", p, "degrees", gen, "quotient", dims)


def expansion():
    for k in range(10):
        y = list(range(k))
        a = list(range(k, 9))
        b = list(range(9, 18-k))
        prod = Counter(tuple(sorted(f+g)) for f in combinations(y+a, 2)
                       for g in combinations(y+b, 2) if set(f).isdisjoint(g))
        low = {v: c for v, c in prod.items() if sum(i >= k for i in v) <= 1}
        want = {v: 6 for v in combinations(y, 4)}
        want.update({v+(i,): 3 for v in combinations(y, 3) for i in a+b})
        assert low == want


def connected(t, mixed):
    s = 16*t
    edges = []
    adj = [set() for _ in range(2*s)]
    blue = Counter()
    visits = Counter()
    for g in range(2*t):
        for b in range(9):
            block = []
            for i in range(8):
                j = 8*g+i
                target = j
                if b == 7 and mixed and g >= t:
                    target = j+1 if i % 4 != 3 else j-3
                if b == 8:
                    target = (j+1) % s
                block.append((2*j+1, 2*target))
            assert len(set(x for e in block for x in e)) == 16
            assert len(set(a//2 == b_//2 for a, b_ in block)) == 1
            edges.append(block)
            for a, c in block:
                adj[a].add(c)
                adj[c].add(a)
                visits.update((a, c))
            for e in block[:4] if b < 6 else block[4:]:
                blue.update(e)
    assert visits == Counter({i: 9 for i in range(2*s)})
    assert all(blue[i] in (2, 3, 6, 7) and comb(blue[i], 2) % 2
               for i in range(2*s))
    seen = {0}
    todo = [0]
    while todo:
        for j in adj[todo.pop()] - seen:
            todo.append(j)
            seen.add(j)
    assert len(seen) == 2*s
    m = 4*sum(block[0][0]//2 != block[0][1]//2 for block in edges)
    assert m == (12 if mixed else 8)*t
    assert m < s - s//4 + 1 and m < 2*(s-s//2)


if __name__ == "__main__":
    for m in (8, 9):
        for p in (2, 3, 5, 7):
            ideals(m, p)
    expansion()
    for t in range(1, 21):
        for mixed in (False, True):
            connected(t, mixed)
    print("OK: 8 ideals, 10 common-core lengths, 40 connected examples")
