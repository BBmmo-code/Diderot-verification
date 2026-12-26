"""Independent small checks of Part II, Sections 9 and 10. Run without -O."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, prod


def raw_trees(m, k):
    """Keep heap indices, so shared edges count once and equal labels can repeat."""
    def trees(node, s, depth):
        if depth == k:
            yield ((s, frozenset()),)
            return

        def branch(child):
            for a in range(m):
                if s >> a & 1:
                    continue
                for leaves in trees(child, s | 1 << a, depth + 1):
                    yield tuple((t, path | {(child, s, a)}) for t, path in leaves)

        for left, right in product(branch(2 * node), branch(2 * node + 1)):
            yield left + right

    support = set()
    optimum = 0
    for leaves in trees(1, 0, 0):
        size = len({s for s, _ in leaves})
        optimum = max(optimum, size)
        for j in range(1, size + 1):
            for chosen in combinations(leaves, j):
                if len({s for s, _ in chosen}) == j:
                    edges = set().union(*(path for _, path in chosen))
                    support.add((j, tuple(sorted((s, a) for _, s, a in edges))))
    return optimum, support


def rebuild(m, k, score, arcs):
    f, labels, level = Counter(arcs), {}, {1: 0}
    for _ in range(k):
        nxt = {}
        for s in set(level.values()):
            parents = sorted(v for v in level if level[v] == s)
            children = [2 * v + i for i in (0, 1) for v in parents]
            row = [a for a in range(m) for _ in range(f.pop((s, a), 0))]
            assert len(parents) <= len(row) <= len(children)
            for v, a in zip(children, row):
                labels[v], nxt[v] = a, s | 1 << a
        level = nxt
    assert not f and len(level) == len(set(level.values())) == score
    masks = [0, 0]
    for v in range(2, 2 << k):
        s = masks[v // 2]
        a = labels[v] if v in labels else next(i for i in range(m) if not s >> i & 1)
        assert not s >> a & 1
        masks.append(s | 1 << a)
    assert all(masks[v] == s for v, s in level.items())
    return len(set(masks[-(1 << k):]))


def window(base, N, J, width):
    """Sparse exact multiplication. No flow constraints or limb assumptions here."""
    def power(t):
        out = {0: 1}
        for _ in range(t):
            new = Counter()
            for x, a in out.items():
                for y, b in base.items():
                    new[x + y] += a * b
            out = new
        return out

    left = power(N // 2)
    right = left if N % 2 == 0 else power(N - N // 2)
    ys = sorted(right)
    answer = Counter()
    for x, a in left.items():
        lo = bisect_left(ys, J - x)
        hi = bisect_left(ys, J + width - x)
        for y in ys[lo:hi]:
            answer[x + y - J] += a * right[y]
    return answer


def formula(m, k, fixed, record, optimum, raw):
    H = 1 << m
    states = [(j, s) for j in range(k + 1) for s in range(H)
              if fixed or s.bit_count() == j]
    terms = [s for j, s in states if j == k]
    edges = [(s, a) for j, s in states if j < k for a in range(m) if not s >> a & 1]
    N = (1 << k) - 1 + len(terms)
    R = 3 * N + 1
    bound = 1 + len(terms) + (len(states) - len(terms)) * (m*m + (1 if fixed else 2)*m)
    b = bound**N + 1
    p = (m*H if fixed else len(edges)) if record else 0
    u = R**p
    w = {(j, s): R**(p+1+i) for i, (j, s) in enumerate(states)}
    J = sum(w[k, s] for s in terms) - w[0, 0]
    if fixed:
        assert J == R**(p+1+k*H) * ((R**H-1)//(R-1)) - R**(p+1)
        rank = {(s, a): m*s+a for s in range(H) for a in range(m)}
    else:
        rank = {e: i for i, e in enumerate(edges)}
        for j, s in states:
            colex = sum(comb(a, i) for i, a in enumerate(
                (a for a in range(m) if s >> a & 1), 1))
            assert states.index((j, s)) == sum(comb(m, i) for i in range(j)) + colex
            for a in range(m):
                if (s, a) in rank:
                    assert rank[s, a] == sum((m-i)*comb(m, i) for i in range(j)) + (
                        m-j)*colex + a - (s % (1 << a)).bit_count()
    weight = {e: R**i if record else 0 for e, i in rank.items()}
    direct = (m == 1 and not record) or (not fixed and m <= 2 and k == 1)
    base = Counter([0] + [w[k, s] for s in terms])
    if direct:
        A = 1 + sum(b**w[k, s] for s in terms)
    for j, s in states:
        if j == k:
            continue
        delta = int(j + 1 == k)
        assert delta or k - j - 2 >= 0
        add = []
        for a in range(m):
            z = 2**a
            h, l = divmod(s, 2*z)
            assert s == 2*h*z+l and (l < z) == (not s >> a & 1)
            if l < z:
                add.append(w[j+1, s+z] + weight[s, a] + delta*u)
        for length in (1, 2):
            for chosen in product(add, repeat=length):
                y = sum(chosen) - w[j, s]
                assert 0 < y < 4*R**(p+1+(k+1)*H)
                base[y] += 1 if fixed or length == 2 else 2
        if direct:
            t = sum(b**x for x in add)
            q, rem = divmod(t*t + (1 if fixed else 2)*t, b**w[j, s])
            assert rem == 0
            A += q
    assert sum(base.values()) <= bound
    digits = window(base, N, J, R*u)
    assert digits and 0 < max(digits.values()) < b
    if direct:
        assert A == sum(c*b**x for x, c in base.items())
        assert (A**N // b**J) % b**(R*u) == sum(c*b**x for x, c in digits.items())
    assert set(digits) == {j*u + sum(weight[e] for e in arcs) for j, arcs in raw}
    assert max(digits) // u == optimum
    if record:
        decoded = set()
        for Z in digits:
            arcs = tuple(sorted(e for e, v in weight.items() for _ in range(Z // v % R)))
            score = Z // u
            decoded.add((score, arcs))
            assert score <= rebuild(m, k, score, arcs) <= optimum
        assert decoded == raw


def test_four_levels():
    # M(7,5) certificate in Part I, Section 1. Pick one leaf per mask.
    m, k = 6, 4
    labels = [None, 6, 0, 1, 2, 5, 3, 4, 1, 3, 2, 4, 0, 2, 0, 5,
              3, 3, 1, 4, 1, 3, 2, 3, 4, 5, 4, 5, 2, 5, 2, 3]
    masks, leaves = [0, 0], {}
    for v in range(2, 2 << k):
        s, a = masks[v//2], labels[v]
        assert 0 <= a < m and not s >> a & 1
        masks.append(s | 1 << a)
        if v >= 1 << k:
            leaves.setdefault(masks[v], v)
    assert len(leaves) == comb(m, k) - comb(m-2, k) == 14
    live = {v >> j for v in leaves.values() for j in range(k+1)}
    arcs = [(masks[v//2], labels[v]) for v in live if v > 1]
    assert rebuild(m, k, 14, arcs) == 14
    H, p = 1 << m, m * (1 << m)
    N = (1 << k) - 1 + H
    R = 3*N+1
    u = R**p
    w = lambda j, s: R**(p+1+j*H+s)
    J = R**(p+1+k*H) * ((R**H-1)//(R-1)) - R**(p+1)
    actions = [w(k, s) for s in range(H) if s not in leaves]
    for v in live:
        j, s = v.bit_length()-1, masks[v]
        if j < k:
            actions.append(sum(w(j+1, masks[t]) + R**(m*s+labels[t]) + (j+1 == k)*u
                               for t in (2*v, 2*v+1) if t in live) - w(j, s))
    assert len(actions) <= N and min(actions) > 0
    Z = sum(actions) - J
    assert Z // u == 14
    assert all(Z // R**i % R == arcs.count(divmod(i, m)) for i in range(p))


def G(j, z, T):
    nums = [1, -z, z*(z+1), -z*(z*z+4*z+1), z*(z**3+11*z*z+11*z+1)]
    L = [Fraction(a, (z-1)**(i+1)) for i, a in enumerate(nums)]
    g = z**T * sum(comb(j, i)*T**(j-i)*L[i] for i in range(j+1)) - L[j]
    assert g == sum(x**j * z**x for x in range(T))
    return int(g)


def box(T, t, equations):
    # A monomial is (coefficient, polynomial powers, exponential bases).
    F = [(d*e, tuple(x+y for x, y in zip(p, q)), tuple(x*y for x, y in zip(a, b)))
         for eq in equations for (d, p, a), (e, q, b) in product(eq, repeat=2)]
    h = 1 + sum(d*d * prod(T**i * z**T for i, z in zip(p, a)) for d, p, a in F)
    D = 1 << (2*h)
    Y = ((1 << h)-1) * sum(d * prod(G(i, z * D**(T**j), T)
        for j, (i, z) in enumerate(zip(p, a))) for d, p, a in F)
    count = 0
    for x in product(range(T), repeat=t):
        f = sum(sum(d*prod(v**i * z**v for v, i, z in zip(x, p, a))
                    for d, p, a in eq)**2 for eq in equations)
        idx = sum(v*T**j for j, v in enumerate(x))
        assert 0 <= f < h and (Y // D**idx) % D == ((1 << h)-1) * f
        count += f == 0
    assert Y >= 0 and weight_check(Y) == h*(T**t-count)
    return count


def geometric_gcd(a, c):
    B = a+1
    return ((B**(a*c)-1)*(B**(a*(c+1))-1) //
            (B**(a*c)*(B**c-1)*(B**a-1))) % B


def weight_check(Y):
    if Y <= 128:
        c = 1 << (2*Y)
        X = c + 1
        a = (1+X)**(2*Y) // X**Y % X
        assert a == comb(2*Y, Y)
        g = geometric_gcd(a, c) if Y <= 4 else gcd(a, c)
        assert g == 1 << Y.bit_count()
        return g.bit_length()-1
    return Y.bit_count()


def arithmetic():
    for j, z, T in product(range(5), (2, 3, 11), range(1, 6)):
        G(j, z, T)
    eq1 = [(1, (2, 0), (1, 1)), (-1, (0, 1), (1, 1))]
    eq2 = [(1, (0, 0), (2, 1)), (-1, (0, 1), (1, 1)), (-1, (0, 0), (1, 1))]
    for T in (2, 3, 4):
        assert box(T, 2, [eq1, eq2]) == 2
    # w = 2^x 3^y, then a separate box for s = 2hz + l, z = 2^h.
    assert box(2, 3, [[(1, (0, 0, 1), (1, 1, 1)), (-1, (0, 0, 0), (2, 3, 1))]]) == 1
    one = (1, 1, 1, 1)
    assert box(2, 4, [[(1, (1, 0, 0, 0), one), (-2, (0, 1, 1, 0), one),
                       (-1, (0, 0, 0, 1), one)],
                      [(1, (0, 0, 1, 0), one), (-1, (0, 0, 0, 0), (1, 2, 1, 1))]]) == 2
    assert box(1, 1, [[(1, (0,), (1,))]]) == 0
    assert box(2, 1, [[(1, (0,), (1,))]]) == 0
    assert box(3, 1, [[(0, (0,), (1,))]]) == 3
    for a, c in product(range(1, 20), repeat=2):
        assert geometric_gcd(a, c) == gcd(a, c)
    for Y in range(129):
        weight_check(Y)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    arithmetic()
    print("G0..G4, 8 boxes, 361 gcd pairs, 129 weights (full expression Y=0..4): OK")
    for m in range(4):
        for k in range(m+1):
            optimum, raw = raw_trees(m, k)
            if k == 0:
                assert optimum == rebuild(m, k, 1, ()) == 1
                continue
            for fixed, record in product((False, True), repeat=2):
                if not fixed or m <= 2:
                    formula(m, k, fixed, record, optimum, raw)
            print(f"m={m} k={k} max={optimum} witnesses={len(raw)} OK")
    print("k=0 for m=0..3: OK")
    test_four_levels()
    print("M(7,5)=14: certificate, encoded exponent and rebuild OK")
