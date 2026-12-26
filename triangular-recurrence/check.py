"""Numerical checks for TriangularRecurrence.pdf. Run python -B -S check.py."""
from math import exp, log, log1p, lgamma


def update(row, n, width):
    # row[d] stores x(n,d) = n*y(n,d), including the prescribed column d=0.
    v = [row[0]]
    for d in range(1, min(n, width) + 1):
        q = row[d] - row[d - 1]
        v.append(row[d] + exp(-n * log1p(q / n)))
    if n + 1 <= width:
        v.append(float(n + 1))
    return v


def check_full_rows(limit):
    row = [0.0, 1.0]
    harmonic = [0.0]
    for n in range(1, limit + 1):
        harmonic.append(harmonic[-1] + 1.0 / n)
        assert row[n] == n
        for d in range(1, n + 1):
            x = row[d]
            assert row[d - 1] <= x
            assert d * (harmonic[n] - harmonic[d]) < x
            assert d * log(n) - lgamma(d + 1) < x
            assert x <= d * row[1] - lgamma(d + 1) + 1e-10
        row = update(row, n, limit)
    print(f"All {limit * (limit + 1) // 2} entries of the first {limit} rows passed.")


def show_correction():
    # By Theorem 1 the normalized corrections approach 1/6 for each fixed column.
    row = [0.0, 1.0]
    print("n      n*(x(n,d) - d log(n) + log(d!))/(d log(n)^3) for d=1,2,5")
    for n in range(1, 1000001):
        if n in (100, 1000, 10000, 100000, 1000000):
            values = [n * (row[d] - d * log(n) + lgamma(d + 1)) /
                      (d * log(n)**3) for d in (1, 2, 5)]
            print(n, *(f"{v:.8f}" for v in values))
        row = update(row, n, 5)


def check_boundaries():
    ones = [1.0, 1.0]
    negative = [-1.0, 1.0]
    for n in range(1, 16):
        ones = update(ones, n, 16)
        negative = update(negative, n, 16)
        # Prescribe y(n+1,0) before the next transition.
        ones[0] = n + 1
        negative[0] = -(n + 1)
        assert all(x == n + 1 for x in ones)
        assert all(negative[i] <= negative[i + 1] for i in range(n + 1))
    assert negative[1] < 2 < sum(1 / j for j in range(2, 17))
    print("Alternative boundaries passed. x(16,1) with y(n,0)=-1:", negative[1])


def check_auxiliary_bounds():
    row = [0.0, 1.0]
    harmonic = 1.0
    first = None
    for n in range(1, 301):
        w = row[1]
        assert w <= 1 + log(n)
        assert w > log(n) - log(2)
        if n >= 2:
            assert exp(row[2] / 2) >= exp(1.0) + (n - 2) / 2
        for d in range(2, n + 1):
            assert row[d] < d * w
            assert row[d] >= 1 + (d - 1) * log(n) - lgamma(d)
            assert row[d] > d * log(n) - lgamma(d + 1) - log(2)
            assert row[d] > d * log(n / d)
        if w < harmonic - 1 and first is None:
            first = n
            print("First observed failure with both auxiliary bounds:",
                  n, w, harmonic - 1)
        row[0] = -(n + w) * (2 ** (1.0 / n) - 1)
        row = update(row, n, 300)
        assert abs(row[1] - w - 0.5 * exp(-n * log1p(w / n))) < 1e-12
        harmonic += 1.0 / (n + 1)
    assert first == 44


if __name__ == "__main__":
    check_boundaries()
    check_auxiliary_bounds()
    check_full_rows(800)
    show_correction()
