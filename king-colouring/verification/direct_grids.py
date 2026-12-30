"""Independent pointwise check. Encode each generating function in one integer.

All grid denominators divide d. The digit base exceeds d**9, the sum of
all coefficients. This tests the three pointwise inequalities separately
from both expectation calculations.
"""
from itertools import combinations, combinations_with_replacement, product
from math import lcm, prod
from fractions import Fraction
from direct_pairs import DATA, GRIDS, matrices, vector


def verify(index):
    t = DATA[index]
    grid = GRIDS[index]
    assert len(grid) in (2, 5)
    for row in grid:
        assert 0 <= row[0] and row[-1] <= 1
        assert all(x < y for x, y in zip(row, row[1:]))
    d = lcm(*(x.denominator for row in grid for x in row))
    den = d**9
    width = den.bit_length()
    mask = (1 << width) - 1
    smallest = None
    common_scale = None

    def factor(x):
        a = int(x*d)
        assert a == x*d
        return (a << width) + d - a

    def check(tot, scale, price):
        nonlocal smallest, common_scale
        digits = tot >> (4 * width)
        loss = (digits & mask) + ((digits >> width) & mask)
        diff = price*den - scale*10**9*loss
        assert diff >= 0, (index, loss, price, scale)
        assert common_scale is None or common_scale == scale
        common_scale = scale
        if smallest is None or diff < smallest:
            smallest = diff

    def multis(items, size):
        return combinations_with_replacement(range(len(items)), size)

    base = grid[0] + grid[1]
    cut = len(grid[0])
    bits = [int(i >= cut) for i in range(len(base))]
    nums = list(map(factor, base))
    count = 0
    mat = matrices(index)
    if 'group' in t:
        B, D = mat[0]
        for row in multis(base, 9):
            k = sum(bits[i] for i in row)
            price = 28 * sum(t['C'][k][i] for i in row)
            for i, j in combinations(row, 2):
                price += 7*B[i][j] + (k-bits[i]-bits[j])*D[i][j]
            check(prod(nums[i] for i in row), 252, price)
            count += 1
    elif t['part'] == [1, 4, 4]:
        full = base + grid[1]
        heavy = list(map(factor, full))
        ranges = (range(cut), range(cut, len(base)), range(len(base), len(full)))
        (U, UD), (V, VD), (Y, YD), (Z, ZD) = mat
        for k, (r, s) in enumerate(combinations_with_replacement(range(3), 2)):
            for a, b in product(combinations_with_replacement(ranges[r], 4),
                                combinations_with_replacement(ranges[s], 4)):
                block = prod(heavy[i] for i in a+b)
                same = [(i, j, int(other > 0)) for row, other in ((a, s), (b, r))
                        for i, j in combinations(row, 2)]
                for p, e in enumerate(bits):
                    C = t['C'][2*k+e]
                    value = 4 * (sum(C[i] for i in a+b) + C[len(full)+p])
                    value += sum(U[i][j]+mark*UD[i][j]+V[i][j]+e*VD[i][j]
                                 for i, j, mark in same)
                    value += sum(Y[i][j]+e*YD[i][j] for i in a for j in b)
                    value += sum(Z[i][p]+int(other>0)*ZD[i][p]
                                 for row, other in ((a, s), (b, r)) for i in row)
                    check(block*nums[p], 36, value)
                    count += 1
    else:
        part = t['part']
        m = part[-1]
        q = 9 - m
        valid = {sum(z) for n in range(len(part)) for z in combinations(part[:-1], n)}
        for state, st in enumerate(t['states']):
            ids = st['ids']
            assert len(ids) == len(set(ids))
            assert set(st['C']) == {str(k) for k in valid}
            cells = grid[2+state] if len(grid) == 5 else base
            heavy = [factor(cells[i]) for i in ids]
            # Verify the stated support of every distinguished position.
            for i in range(8):
                for j in range(8-i):
                    loc = (int(state>0), i, j)
                    rows, _ = vector(grid, loc, 0, 0, (-1, -1, 1)[state], 'H')
                    assert all(label in ids for label, weight in rows if weight)
            HH, D, HO, OO = mat[state]
            for a in multis(heavy, m):
                lead = prod(heavy[i] for i in a)
                high = sum(HH[i][j] for i, j in combinations(a, 2))
                bias = sum(D[i][j] for i, j in combinations(a, 2))
                cross = [sum(HO[i][j] for i in a) for j in range(len(base))]
                for b in multis(base, q):
                    k = sum(bits[j] for j in b)
                    if k not in valid:
                        continue
                    C = st['C'][str(k)]
                    singles = sum(C[i] for i in a) + sum(C[len(ids)+j] for j in b)
                    low = sum(OO[i][j] for i, j in combinations(b, 2))
                    value = q*(4*singles+high+low+sum(cross[j] for j in b)) + k*bias
                    check(lead*prod(nums[j] for j in b), 36*q, value)
                    count += 1
    print('table', index, 'minimum slack in price units', Fraction(smallest, common_scale*den))
    return count


if __name__ == '__main__':
    total = 0
    for i, row in enumerate(DATA):
        n = verify(i)
        print(row.get('group', tuple(row.get('part', ()))), n, flush=True)
        total += n
    assert total == 11256375
    print('Independent integer check:', total, 'inequalities')
