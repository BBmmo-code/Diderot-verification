"""Integer matrix formula. No optimization over trees or witness families."""
from functools import cache
from itertools import combinations
from math import comb


def traces(n, r):
    if not 1 <= r <= n:
        raise ValueError("require 1 <= r <= n")
    m, k = n - 1, r - 1
    H = min(1 << k, comb(m, k) - (comb(m - 2, k) if m >= 2 and k else 0))
    unit = {(0, 0): 1}

    rows = [[sum(1 << i for i in indices) for indices in combinations(range(H), j)]
            for j in range(H + 1)]

    @cache
    def split(mask, size):
        """Return (left row, right row, sign) for each shuffle of the basis vectors."""
        positions = [a for a in range(H) if mask >> a & 1]
        out = []
        for indices in combinations(range(len(positions)), size):
            left = sum(1 << positions[i] for i in indices)
            swaps = sum(i - a for a, i in enumerate(indices))
            out.append((left, mask ^ left, (-1) ** swaps))
        return out

    @cache
    def node(s, j):
        if not j:
            return unit
        t = k - s.bit_count()
        if j > min(1 << t, comb(m - k + t, t)):
            return {}
        if t == 0:
            return {(1 << a, 1 << b): s ** (a + b) for a in range(H) for b in range(H)}
        mat = {}
        for i in range(max(0, j - (1 << (t - 1))), min(j, 1 << (t - 1)) + 1):
            left, right = slot(s, i), slot(s, j - i)
            if not left or not right:
                continue
            for u in rows[j]:
                for v in rows[j]:
                    z = sum(au * av * left.get((x, y), 0) * right.get((xx, yy), 0)
                            for x, xx, au in split(u, i) for y, yy, av in split(v, i))
                    if z:
                        mat[u, v] = mat.get((u, v), 0) + z
        return mat

    @cache
    def slot(s, j):
        if not j:
            return unit
        mat = {}
        for a in range(m):
            if not s >> a & 1:
                for uv, x in node(s | (1 << a), j).items():
                    mat[uv] = mat.get(uv, 0) + x
        return mat

    result = [sum(node(0, j).get((u, u), 0) for u in rows[j]) for j in range(H + 1)]
    node.cache_clear()
    slot.cache_clear()
    split.cache_clear()
    return result


if __name__ == "__main__":
    from sys import argv
    if len(argv) == 3:
        coeff = traces(*map(int, argv[1:]))
        print("trace coefficients =", coeff)
        print("M =", max(j for j, t in enumerate(coeff) if t))
    else:
        for m in range(6):
            for k in range(m + 1):
                coeff = traces(m + 1, k + 1)
                expected = min(1 << k, comb(m, k))
                assert all(x > 0 for x in coeff[:expected + 1])
                assert not any(coeff[expected + 1:])
                print(f"M({m+1},{k+1}) = {expected}")
