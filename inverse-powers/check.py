"""Exact finite certificates for the inverse-power threshold recurrence.

Run with Python 3.10+ and the standard library. No floating point enters
the checks. Index j starts at zero after subtracting the first position.
"""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def weight(xs, target, power):
    assert target > xs[-1]
    return sum(Q(1, (target - x)**power) for x in xs)


def trajectory(power, n):
    xs = [0]
    for _ in range(n):
        x = xs[-1] + 1
        while weight(xs, x + 1, power) > Q(1, 2):
            x += 1
        assert weight(xs, x, power) > Q(1, 2) >= weight(xs, x + 1, power)
        xs.append(x)
    return xs


def main():
    xs = trajectory(2, 30)
    print("mu=2, x[0..29]", *xs[:30])
    assert xs[:10] == [0, 1, 2, 3, 4, 5, 7, 8, 9, 11]
    assert all(xs[j] == 3*j//2 - 3 for j in range(10, 31))
    # Induction uses just the preceding 20 positions. Older positions are
    # separated by at least one unit, hence their total is below 1/20.
    lower = sum(Q(1, ((3*k+1)//2)**2) for k in range(1, 21))
    upper = sum(Q(1, (3*k//2+1)**2) for k in range(1, 21)) + Q(1, 20)
    assert lower > Q(501, 1000) and upper < Q(492, 1000)
    print("20-term lower bound:", lower)
    print("20 terms plus tail upper bound:", upper)
    for j in (30, 31):
        y = 3*j//2 - 3
        for k in range(1, 21):
            d = y - (3*(j-k)//2 - 3)
            assert 3*k//2 <= d <= (3*k+1)//2
    assert trajectory(3, 40) == list(range(41))
    mid = trajectory(1, 100)
    print("mu=1, x[10], x[100]:", mid[10], mid[100])
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
