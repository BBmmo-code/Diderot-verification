"""Independent finite checks of the shape, palette, and integer formulas. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def threshold(d):
    return (2 if d % 2 else 3) * (1 << ((d + 1) // 2)) - 2


def deficit(m, d):
    A = 1 << ((d + 1) // 2)
    if d % 2:
        return 5 * max(0, 2*A-2-m)
    return sum(c * max(0, p*A//4-2-m) for c, p in [(2, 12), (4, 9), (8, 10)])


def check_bounds():
    for d in range(8, 151):
        m = threshold(d-1)
        z = m-2*d
        assert z >= 2*d-2 and 3*(z+5) >= (d-1)**2 and deficit(m, d) <= 7*z+14
        for h in range(1, d+1):
            gap = comb(m-2*h+1, d-h)-choose(m-h+1, d-h-1)
            assert gap > 7*z+14 if h <= d-2 else gap == (z+2 if h == d-1 else 1)
    d = 100
    P = 1 << (d//2)
    D0 = (1 << 31)*(d+6)**2
    D1 = D0+(1 << 28)+(1 << 7)
    rho = Fraction(864*d**4, P)
    first = 4**(d-1)*rho**8/d**14
    ratio = Fraction(96**2*d**4, P)
    second = ratio**d/(4*(1-Fraction(96*d*d, P)))
    assert D1+2*d+1 < P//8 and rho < Fraction(1, 2) and first < Fraction(1, 4)
    assert ratio < Fraction(1, 2) and second < Fraction(1, 2)
    print(f"d=100 D0={D0} D1={D1} rho={float(rho):.12g} "
          f"tail1={float(first/(1-rho)):.12g} tail2={float(second):.12g}")
    # Sharper estimates from the review. Square where necessary to avoid sqrt(2).
    d = 65
    D0 = 84*(1 << 10)*(d+6)**2
    cost = D0+(1 << 28)+(1 << 7)+2*d+1
    cost_sq = Fraction((8*cost)**2, 1 << d)
    first = Fraction(4**(d+7)*d*d*(8*comb(d+8, 2))**8, factorial(8)*(1 << (4*d)))
    step_sq = Fraction((72*d**4)**2, 1 << d)
    base_sq = Fraction((9216*d**3)**2, 1 << d)
    assert cost_sq < 1 and max(first, step_sq, base_sq) < Fraction(1, 4)
    assert (d+7)**4 < 2*(d+6)**4 and (d+1)**8 < 2*d**8 and (d+1)**18 < 4*d**18
    print(f"d=65 cost^2={float(cost_sq):.12g} first={float(first):.12g} "
          f"step^2={float(step_sq):.12g} base^2={float(base_sq):.12g}")


def pair(labels, forbidden):
    if not labels:
        return []
    x = labels[0]
    for i, y in enumerate(labels[1:], 1):
        if (min(x, y), max(x, y)) in forbidden:
            continue
        rest = pair(labels[1:i]+labels[i+1:], forbidden)
        if rest is not None:
            return [x, y]+rest


def balls(d):
    # Heap indexing. The incoming edge of vertex x is numbered x.
    path = {1: {1}}
    for x in range(2, 1 << d):
        path[x] = path[x//2] | {x}
    groups = []
    incidence = {x: set() for x in path}
    for s in range((d-1) % 2, d, 2):
        b = (d-1-s)//2
        for v in range(1 << s, 2 << s):
            core, top, new = [], [], []
            for x in path:
                # Distance to representative = graph distance to x + depth of x.
                dist = len(path[x] ^ path[v])+len(path[x])-1
                if dist > d-1:
                    continue
                incidence[x].add(v)
                group = new if len(path[x]) == s+b+1 else core if dist < d-1 else top
                group.extend([2*x, 2*x+1])
            assert len(core+top+new) == (s+2)*(2 << b)-2 and len(new) == 2 << b
            if b:
                assert len(top) == s*(1 << b)
            groups.append((s, core, top, new))
    for x, y in combinations_with_replacement(path, 2):
        h = len(path[x] | path[y])
        common = incidence[x] & incidence[y]
        assert bool(common) == (h <= d)
        if h == d:
            assert len(common) == 1
        if h == d-1:
            assert len(common) <= 3
    return groups


def colour(m, d, groups):
    first = (d-1) % 2
    label = {e: e-2 for e in range(2, 2 << (d//2))}
    for s, core, top, new in groups:
        old = {label[e] for e in core+top}
        assert len(old) == len(core)+len(top)
        used = [label[e] for e in top]
        spare = sorted(set(range(m))-old)
        size = len(new)
        if s == first:
            cycle = used+spare
            items = [cycle[(len(used)+i) % len(cycle)] for i in range(size)]
            step = size//2
        else:
            items = (spare+used)[:size]
            step = size
        for j in range(0, size, step):
            forbidden = {tuple(sorted(used[i:i+2])) for i in range(0, len(used), 2)}
            block = pair(items[j:j+step], forbidden)
            assert block is not None and len(set(block)) == step
            for e, c in zip(new[j:j+step], block, strict=True):
                assert e not in label and 0 <= c < m
                label[e] = c
            used.extend(block)
    assert len(label) == (2 << d)-2
    return label


def shapes(d):
    current = {frozenset([1])}
    for h in range(1, d+1):
        assert len(current) == comb(2*h, h)//(h+1)
        following = set()
        for U in current:
            boundary = tuple(e for x in U for e in (2*x, 2*x+1) if e not in U)
            assert len(boundary) == h+1
            yield tuple(U-{1}), boundary
            if h < d:
                following.update(U | {e} for e in boundary)
        current = following


def check_construction(d):
    groups = balls(d)
    all_shapes = list(shapes(d))
    for m in range(threshold(d-1), threshold(d)+2):
        label = colour(m, d, groups)
        actual = collisions = 0
        for inside, outside in all_shapes:
            I, O = set(map(label.__getitem__, inside)), set(map(label.__getitem__, outside))
            assert len(I) == len(inside) and not I & O
            if len(O) < len(outside):
                assert len(O) == d and len(outside) == d+1
                collisions += 1
            actual += choose(m-len(I)-len(O), d-len(O))
        assert actual == comb(m, d-2)+deficit(m, d)
        assert collisions == deficit(m, d)
    print(f"d={d} m={threshold(d-1)}..{threshold(d)+1} shapes={len(all_shapes)} OK")


def check_power(m, k, witness):
    # Work only with the support of the polynomial. Coefficients are positive.
    V = sorted((x for x in range(1 << m) if x.bit_count() <= k), key=int.bit_count)
    T = {x for x in V if x.bit_count() == k}
    arcs = [(x, i) for x in V if x not in T for i in range(m) if not (x >> i) & 1]
    N = (1 << k)-1+len(T)
    R = 3*N+1
    u = R**len(arcs) if witness else 1
    w = {x: u*R**(j+1) for j, x in enumerate(V)}
    J = sum(w[x] for x in T)-w[0]
    terms = {0} | {w[x] for x in T}
    for x in V:
        if x in T:
            continue
        opts = [0]
        for j, (s, i) in enumerate(arcs):
            if s == x:
                t = s | (1 << i)
                opts.append(w[t]+u*(t in T)+(R**j if witness else 0))
        terms.update(a+b-w[x] for a, b in combinations_with_replacement(opts, 2) if a or b)
    assert min(terms) == 0
    lo, hi = J, J+R*u
    Z = max(z for z in map(sum, combinations_with_replacement(terms, N)) if lo <= z < hi)-J
    # Independent exhaustive merge of complete binary subtrees.
    def families(x):
        if x in T:
            return {frozenset([x])}
        side = set().union(*(families(x | (1 << i)) for s, i in arcs if s == x))
        return {left | right for left, right in combinations_with_replacement(side, 2)}

    best = max(map(len, families(0)))
    assert Z//u == best
    if witness:
        count = Counter({0: 1})
        for x in V:
            if x in T:
                continue
            out = 0
            for j, (s, i) in enumerate(arcs):
                if s == x:
                    f = Z//R**j % R
                    count[s | (1 << i)] += f
                    out += f
            assert count[x] <= out <= 2*count[x]
        assert all(count[x] <= 1 for x in T) and sum(count[x] for x in T) == best
    return best


if __name__ == "__main__":
    check_bounds()
    for d in (8, 9, 10):
        check_construction(d)
    for m, k in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1)]:
        best = check_power(m, k, False)
        assert check_power(m, k, True) == best
        print(f"m={m} k={k} both powers={best} OK")
