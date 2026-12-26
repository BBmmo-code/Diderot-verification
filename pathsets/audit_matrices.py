"""Check the integer Gram recurrence, its coefficients and PSD backtracking."""
from collections import Counter
from functools import cache
from math import comb

from matrix_exact import traces


def squared_norm(family, h):
    # Cauchy--Binet. Bareiss elimination on the small positive definite Gram matrix.
    if not family:
        return 1
    a = [[sum((x*y)**i for i in range(h)) for y in family] for x in family]
    prev = 1
    for i in range(len(a)-1):
        for row in a[i+1:]:
            for j in range(i+1, len(a)):
                row[j], remainder = divmod(a[i][i]*row[j] - row[i]*a[i][j], prev)
                assert not remainder
        prev = a[i][i]
    return a[-1][-1]


def check(m, k, h):
    @cache
    def splits(i, j):
        result = []
        for a in range(1 << h):
            if a.bit_count() != i:
                continue
            for b in range(1 << h):
                if b.bit_count() != j or a & b:
                    continue
                inversions = sum((a >> x).bit_count() for x in range(h) if b >> x & 1)
                result.append((a | b, a, b, (-1)**inversions))
        return result

    def tensor(i, j, parent=None, left=None, right=None):
        out = Counter()
        for a, x, y, s in splits(i, j):
            for b, u, v, t in splits(i, j):
                if parent is None:
                    out[a, b] += s*t*left[x, u]*right[y, v]
                elif left is None:
                    out[x, u] += s*t*parent[a, b]*right[y, v]
                else:
                    out[y, v] += s*t*parent[a, b]*left[x, u]
        return out

    def outer(col):
        return Counter({(i, j): a*b for i, a in col.items() for j, b in col.items()})

    def dot(d, r):
        return sum(x*r[j, i] for (i, j), x in d.items())

    def children(s):
        return [s | (1 << i) for i in range(m) if not (s >> i) & 1]

    @cache
    def matrix(s, j, slot=False):
        if j == 0:
            return Counter({(0, 0): 1})
        t = k - s.bit_count()
        r = Counter()
        if slot:
            for child in children(s):
                r.update(matrix(child, j))
        elif not t:
            if j == 1:
                r = outer({1 << i: s**i for i in range(h)})
        elif j <= 2**t:
            for i in range(j+1):
                left, right = matrix(s, i, True), matrix(s, j-i, True)
                if left and right:
                    r.update(tensor(i, j-i, left=left, right=right))
        return r

    @cache
    def direct(s, slot=False):
        r = Counter({(): 1})
        if slot:
            for child in children(s):
                for f, n in direct(child).items():
                    if f:
                        r[f] += n
        elif s.bit_count() == k:
            r[(s,)] = 1
        else:
            r.clear()
            for f, x in direct(s, True).items():
                for g, y in direct(s, True).items():
                    if len(f)+len(g) <= h and set(f).isdisjoint(g):
                        r[tuple(sorted(f+g))] += x*y
        return r

    def recover(s, j, slot, d):
        assert dot(d, matrix(s, j, slot)) > 0
        if j == 0:
            return (), {0: 1}
        if slot:
            for a in children(s):
                if dot(d, matrix(a, j)) > 0:
                    return recover(a, j, False, d)
        elif s.bit_count() == k:
            return (s,), {1 << i: s**i for i in range(h)}
        else:
            for i in range(j+1):
                left, right = matrix(s, i, True), matrix(s, j-i, True)
                if not left or not right:
                    continue
                dl = tensor(i, j-i, parent=d, right=right)
                if dot(dl, left) == 0:
                    continue
                f, u = recover(s, i, True, dl)
                dr = tensor(i, j-i, parent=d, left=outer(u))
                g, v = recover(s, j-i, True, dr)
                w = Counter()
                for a, x, y, sign in splits(i, j-i):
                    w[a] += sign*u[x]*v[y]
                assert dot(d, outer(w)) > 0
                return tuple(sorted(f+g)), w
        raise AssertionError("positive trace but no descent")

    coeff = [0]*(h+1)
    for f, count in direct(0).items():
        coeff[len(f)] += count*squared_norm(f, h)
    for j in range(h+1):
        identity = Counter({(a, a): 1 for a in range(1 << h) if a.bit_count() == j})
        assert dot(identity, matrix(0, j)) == coeff[j]
        if coeff[j]:
            f, w = recover(0, j, False, identity)
            assert f in direct(0) and len(f) == j
            assert sum(x*x for x in w.values()) == squared_norm(f, h)
    print("m,k,H", m, k, h, "degree", max(j for j,c in enumerate(coeff) if c),
          "max coefficient bits", max(coeff).bit_length())
    return coeff


if __name__ == "__main__":
    for m in range(6):
        for k in range(m+1):
            upper = comb(m, k) - (comb(m-2, k) if m >= 2 and k else 0)
            assert check(m, k, min(2**k, upper)) == traces(m+1, k+1)
    check(4, 4, 3)  # degrees 2, 3 must vanish
    check(5, 3, 5)  # truncated below the true optimum
