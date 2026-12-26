"""Exact representative-family DP. Standard library only, intended for small examples."""
from functools import cache
from math import comb, isqrt


def prime_after(n):
    p = n + 1
    while any(p % i == 0 for i in range(2, isqrt(p) + 1)):
        p += 1
    return p


def exterior(family, h, p):
    """Coordinates of the wedge of Vandermonde columns, indexed by row masks."""
    v = {0: 1}
    for x in sorted(family):
        col = [pow(x, i, p) for i in range(h)]
        w = {}
        for rows, value in v.items():
            for i, factor in enumerate(col):
                bit = 1 << i
                if rows & bit:
                    continue
                sign = -1 if (rows >> i).bit_count() & 1 else 1
                j = rows | bit
                w[j] = (w.get(j, 0) + sign * value * factor) % p
        v = {j: x for j, x in w.items() if x}
    return v


def independent(v, pivots, p):
    """Incremental exact row reduction over the prime field."""
    while v:
        j = min(v)
        if j not in pivots:
            inv = pow(v[j], -1, p)
            pivots[j] = {i: x * inv % p for i, x in v.items()}
            return True
        factor = v[j]
        for i, x in pivots[j].items():
            y = (v.get(i, 0) - factor * x) % p
            if y:
                v[i] = y
            else:
                v.pop(i, None)
    return False


def witness(m, k, h):
    """Find h distinct selected leaves or return None. Root is already fixed."""
    if not 1 <= h <= min(1 << k, comb(m, k)):
        return None
    p = prime_after(1 << m)
    empty = frozenset()

    @cache
    def dp(s, j, slot):
        # One slot chooses a label. A full node combines two slots.
        t = k - s.bit_count()
        q = comb(m - k + t, t)
        if j == 0:
            return {empty: None}
        if t == 0:
            return {frozenset([s]): None} if j == 1 and not slot else {}
        if j > min(q, 1 << (t - int(slot))):
            return {}

        def candidates():
            if slot:
                for a in range(m):
                    if not (s >> a) & 1:
                        for f, tr in dp(s | (1 << a), j, False).items():
                            yield f, (a, tr)
            else:
                half = 1 << (t - 1)
                for i in range(max(0, j - half), j // 2 + 1):
                    left = dp(s, i, True)
                    if not left:
                        continue
                    right = dp(s, j - i, True)
                    for f, x in left.items():
                        for g, y in right.items():
                            if f.isdisjoint(g):
                                yield f | g, (x, y)

        kept, pivots = {}, {}
        limit = comb(min(q, h), j)
        for f, tr in candidates():
            if f in kept:
                continue
            # When q <= h all local columns are independent. Keep each distinct family.
            if j == h or q <= h or independent(exterior(f, h, p), pivots, p):
                kept[f] = tr
                if len(kept) == limit:
                    break
        return kept

    if k == 0:
        return [m]

    def at_root():
        # After renaming, the two labels are 0,1 or 0,0. Do not exclude equal siblings.
        half = 1 << (k - 1)
        for b in reversed(range(min(2, m))):
            for i in range(max(0, h - half), h // 2 + 1):
                left = dp(1, i, False)
                if not left:
                    continue
                right = dp(1 << b, h - i, False)
                for f, x in left.items():
                    for g, y in right.items():
                        if f.isdisjoint(g):
                            return ((0, x), (b, y))

    result = at_root()
    if result is None:
        dp.cache_clear()
        return None
    tree = [m]

    def fill(i, s, tr):
        if s.bit_count() == k:
            return
        for b in (0, 1):
            edge = tr[b] if tr else None
            if edge:
                a, child = edge
            else:
                a = next(a for a in range(m) if not (s >> a) & 1)
                child = None
            pos = 2 * i + b
            tree[pos - 1] = a
            fill(pos, s | (1 << a), child)

    tree.extend([None] * ((2 << k) - 2))
    fill(1, 0, result)
    dp.cache_clear()
    return tree


def exact(n, r):
    if not 1 <= r <= n:
        raise ValueError("require 1 <= r <= n")
    m, k, d = n - 1, r - 1, n - r
    if k <= d:
        return 1 << k, [m] + [2 * i + b for i in range(k) for b in [0, 1] * (1 << i)]
    if d == 0:
        return 1, [m] + [i for i in range(k) for _ in range(2 << i)]
    upper = min(1 << k, comb(m, k) - comb(m - 2, k))
    for h in range(upper, 0, -1):
        tree = witness(m, k, h)
        if tree is not None:
            return h, tree
    raise AssertionError("at least one leaf is always possible")


if __name__ == "__main__":
    from argparse import ArgumentParser
    from enum_check import inspect_tree
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("r", type=int)
    args = parser.parse_args()
    value, tree = exact(args.n, args.r)
    assert len(inspect_tree(tree, args.n - 1, args.r - 1)) == value
    print("M =", value)
    print("BFS tree =", tree)
