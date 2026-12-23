"""Exact integer upper certificates for the lower bounds at steps 5 through 14.

Run `python -B check_martingale.py`. No external packages are needed.
"""
SCALE = 10**12


def step(values, mesh):
    """Majorize one martingale step at every grid node using integer arithmetic."""
    end = len(values) - 1
    out = [values[0]]
    for j in range(1, end):
        best = mesh * values[j]
        for k in range(max(0, j - mesh), min(j, end - mesh)):
            # a=(k+t)/mesh, 0<=t<=1. The interpolated chord times mesh is
            # C + B*t + A*t*t. Maximize it exactly before rounding upwards.
            left, right = values[k], values[k + mesh]
            dl = values[k + 1] - left
            dr = values[k + mesh + 1] - right
            r = j - k
            C = (mesh - r) * left + r * right
            B = left - right + (mesh - r) * dl + r * dr
            A = dl - dr
            best = max(best, C, C + B + A)
            if 0 < B < -2 * A:
                best = max(best, C + (B * B - 4 * A - 1) // (-4 * A))
        out.append((best + mesh - 1) // mesh)
    out.append(values[-1])
    return out


def bound(n, d, mesh, two):
    values = [SCALE] + [0] * (d * mesh - 1) + [SCALE if two else 0]
    for _ in range(n):
        values = step(values, mesh)
    return values


def verify():
    mesh = 20
    cases = (
        # n, distance, one-step grid shift from the center, far, central
        (9, 6, 1, 52428373332, 109991355993),
        (11, 7, 0, 42564963915, None),
        (13, 8, 0, 31959207905, None),
        (16, 9, 0, 28798691171, None),
        (19, 10, 0, 25240209095, None),
        (22, 11, 0, 21774723472, None),
        (25, 12, 0, 18602919681, None),
        (28, 13, 0, 15792589213, None),
        (32, 14, 0, 14861963991, None),
        (36, 15, 0, 13739412385, None),
    )
    for n, d, shift, far, central in cases:
        midpoint = d * mesh // 2
        one = bound(n, d, mesh, False)
        assert one[midpoint + shift] == far
        assert one[-1] == 0
        assert 2 * n * far < SCALE
        print(f"n={n}, d={d}: far endpoint <= {far}/{SCALE} < 1/{2*n}")
        if shift:
            both = bound(n, d, mesh, True)
            assert both[midpoint - shift] == both[midpoint + shift] == central
            assert n * central < SCALE
            print(f"n={n}, d={d}: both endpoints <= {central}/{SCALE} < 1/{n}")


if __name__ == "__main__":
    verify()
