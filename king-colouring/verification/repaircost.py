"""Integer squarefree checks for changes of pairing. Run with assertions enabled."""

from collections import Counter
from itertools import combinations


PRIVATE = 0b01111011   # x_0, x_1, y_0, ..., y_3


def group(k):
    # k = 0 unchanged, k = 1 remove an X pair, k = 2 remove a Y pair.
    # Bit 8 is u, 9 is v, 10 is r, 11 is s.
    X = {i: 1 for i in range(3 - int(k == 1))}
    Y = {i + 3: 1 for i in range(5 - int(k == 2))}
    A = X | Y
    B = X | {i: -1 for i in Y}
    rows = [{8: 1, **A}, {8: 1, **{i: -A[i] for i in A}},
            {9: -1, **B}, {9: -1, **{i: -B[i] for i in B}}]
    if k:
        for r, c in zip(rows, [10, 11, 10, 11] if k == 1 else [10, 11, 11, 10]):
            r[c] = 1
    ans = {0: 1}
    for j, row in enumerate(rows):
        for _ in range(2):
            tmp = Counter()
            for mask, coeff in ans.items():
                for i, x in row.items():
                    if mask >> i & 1 == 0:
                        tmp[mask | (1 << i)] += coeff*x
            ans = {v: c for v, c in tmp.items() if c}
        if j == 2:
            assert ans[PRIVATE] == -48
    if not k:
        assert not ans
        return
    assert all(m >> 10 for m in ans)
    left = {m & 1023: c for m, c in ans.items() if m >> 10 == 1}
    right = {m & 1023: c for m, c in ans.items() if m >> 10 == 2}
    assert left == right
    assert left[PRIVATE | (1 << 8)] == 96
    assert left[PRIVATE | (1 << 9)] == -96
    assert all((m >> 8) in (1, 2) for m in left)
    print("changed type", k, "four-row terms", len(ans), "linear in r", len(left))


def matchings(points):
    if not points:
        yield []
        return
    for i in range(1, len(points)):
        for sub in matchings(points[1:i]+points[i+1:]):
            yield [(points[0], points[i])] + sub


def nonzero(forms):
    ans = {0: 1}
    for form in forms:
        tmp = Counter()
        for i, sign in form:
            for mask, a in ans.items():
                if mask >> i & 1 == 0:
                    tmp[mask | (1 << i)] += sign*a
        ans = {m: c for m, c in tmp.items() if c}
    return bool(ans)


def block():
    total = 0
    table = Counter()
    for pairs in matchings(list(range(8))):
        total += 1
        forms = [[] for _ in range(4)]
        for edge, (i, j) in enumerate(pairs):
            if i//2 != j//2:
                forms[i//2].append((edge, 1))
                forms[j//2].append((edge, -1))
        moved = [i for i in range(4) if forms[i]]
        best = 0
        for r in range(len(moved)+1):
            for full in combinations(moved, r):
                new = nonzero([forms[i] for i in full])
                ninth = nonzero([[(i, 1), ((i-1) % 4, -1)] for i in full])
                assert ninth
                if new:
                    best = r
        table[len(moved), best] += 1
    assert total == 105
    assert table == {(0, 0): 1, (2, 2): 12, (3, 2): 32, (4, 4): 60}
    print("changed and usable groups", dict(sorted(table.items())))


if __name__ == "__main__":
    for k in range(3):
        group(k)
    block()
