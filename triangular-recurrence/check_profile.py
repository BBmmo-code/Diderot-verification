"""Check column differences and sampling identities in TriangularRecurrence.pdf."""
from math import comb, exp, fsum, log, log1p


def check(rows=200):
    # Store epsilon directly so the final row can be recomputed by sampling.
    A, C, logfact = [0.0], [0.0], [0.0]
    x = [0.0, 1.0]
    err, residual = [], {}
    for n in range(1, rows + 1):
        L = log(n)
        A.append(A[-1] + (L/(n-1) if n > 1 else 0.0))
        C.append(C[-1] + ((L*L/2 + A[n])/(n-1) if n > 1 else 0.0))
        logfact.append(logfact[-1] + L)
        nxt, enew = [0.0], [0.0]
        for d in range(1, n+1):
            r = x[d] - x[d-1]
            if n >= 2:
                assert max(0, log((n-1)/d))-1e-11 <= r <= x[1]-log(d)+1e-11
            nxt.append(x[d] + exp(-n*log1p(r/n)))
            w = L**3/6 + (0.5-A[d])*L + C[d]
            enew.append(n*(x[d]-d*L+logfact[d])/d-w)
        nxt.append(n+1.0)
        if n == 2:
            initial = enew[1]
        if n >= 3:
            residual[n] = [enew[d] - ((n-d-1)*err[d] + (d-1)*err[d-1])/(n-2)
                           for d in range(1, n)]
        x, err = nxt, enew
    N = rows - 2
    for d in (1, 2, 17, rows//2, rows-2, rows-1):
        K = d-1
        terms = [initial]
        for m, eps in residual.items():
            a = m-2
            terms.append(fsum(comb(K, j)*comb(N-K, a-j)/comb(N, a)*eps[j]
                              for j in range(max(0, a+K-N), min(a, K)+1)))
        assert abs(fsum(terms)-err[d]) < 1e-9
    print('Column differences and six independent sampling identities passed.')


if __name__ == '__main__':
    check()
