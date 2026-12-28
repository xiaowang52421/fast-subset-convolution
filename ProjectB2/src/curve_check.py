"""Exact finite-field checks for the coupled evaluation construction.

All vectors use increasing powers. Only NumPy integer arrays and Python modular
inversion are used. With P=10007 and the fixed sizes below every matrix product
is well inside signed 64-bit range. Run without -O (checks are assertions).
"""
from dataclasses import dataclass
from itertools import product
from math import prod
import numpy as np

P = 10007


@dataclass(frozen=True)
class Pencil:
    q: tuple
    s: tuple
    a: tuple
    h: tuple

    @property
    def r(self):
        return len(self.q) - 1

    @property
    def e(self):
        return len(self.h) - 1

    @property
    def d(self):
        return 2 * self.r - 2 + self.e


def eye(n):
    return np.eye(n, dtype=np.int64)


def invdet(matrix):
    """Return determinant and inverse in F_P, or (0, None) if singular."""
    n = matrix.shape[0]
    w = np.column_stack((matrix % P, eye(n)))
    det = 1
    for j in range(n):
        pivots = np.flatnonzero(w[j:, j])
        if len(pivots) == 0:
            return 0, None
        k = j + int(pivots[0])
        if k != j:
            w[[j, k]] = w[[k, j]]
            det = -det
        pivot = int(w[j, j])
        det = det * pivot % P
        w[j] = w[j] * pow(pivot, -1, P) % P
        v = w[:, j].copy()
        v[j] = 0
        w = (w - v[:, None] * w[j]) % P
    return det, w[:, n:]


def matpoly(coeffs, mat):
    value = np.zeros_like(mat)
    unit = eye(len(mat))
    for c in reversed(coeffs):
        value = (value @ mat + int(c) * unit) % P
    return value


def companion(coeffs):
    assert coeffs[-1] % P == 1
    n = len(coeffs) - 1
    x = np.diag(np.ones(n-1, dtype=np.int64), -1)
    x[:, -1] = -np.array(coeffs[:-1], dtype=np.int64) % P
    return x


def kron(items):
    res = 1
    for item in items:
        res = np.kron(res, item) % P
    return res


def fibre(c, t):
    assert c.q[-1] == 1 and len(c.s) <= c.r and len(c.a) <= c.e + 1
    qt = np.array(c.q, dtype=np.int64)
    qt[:len(c.s)] -= t * np.array(c.s, dtype=np.int64)
    x = companion(qt)
    s = matpoly(c.s, x)
    a, h = matpoly(c.a, x), matpoly(c.h, x)
    ds, inv = invdet(s)
    assert ds != 0
    columns = np.empty((c.r, c.d+1), dtype=np.int64)
    columns[:, 0] = inv[:, 0]
    for j in range(1, c.d+1):
        columns[:, j] = x @ columns[:, j-1] % P
    return a, h, columns


def expected(c):
    """Original moments by the recurrence for q, independently of the coupling."""
    x = companion(c.q)
    p = matpoly(c.s, x) @ matpoly(c.a, x) % P
    det, inverse = invdet(p)
    assert det
    moments = np.zeros(c.d+1, dtype=np.int64)
    moments[:c.r] = inverse[-1]
    for j in range(c.r, c.d+1):
        moments[j] = -sum(c.q[k] * int(moments[j-c.r+k])
                          for k in range(c.r)) % P
    assert invdet(np.array([moments[j:j+c.r] for j in range(c.r)]))[0]
    return moments


def interpolate(points, values):
    n = len(points)
    a = np.ones((n, n), dtype=np.int64)
    xs = np.array(points, dtype=np.int64)
    for i in range(1, n):
        a[:, i] = a[:, i-1] * xs % P
    determinant, inv = invdet(a)
    assert determinant
    return inv @ np.stack(values) % P


def check(cases, lam):
    """Certify D, the moment numerators and an evaluation formula over a
    splitting field. A squarefree D is required for this particular check only.
    """
    volume = prod(c.r for c in cases)
    length = volume + sum(c.e * (volume // c.r) for c in cases)
    deg_b = 1 + sum(c.e for c in cases)
    # det(B) and the row lambda*top*adj(B)*(tensor_i s_i(C_i)^-1 f_i(C_i)).
    # C_i is affine, det(s_i(C_i)) is constant by the resultant identity.
    bound = max(volume * deg_b,
                (volume-1) * deg_b + sum(c.d + (c.r-1)**2 for c in cases))
    ts, values = [], []
    for t in range(P):
        aa, hh, ff = zip(*(fibre(c, t) for c in cases))
        b = (lam * kron(aa) - t * kron(hh)) % P
        det, inv = invdet(b)
        if det == 0:
            continue
        row = lam * (inv[-1] @ kron(ff) % P) % P
        values.append(np.r_[det, det * row % P])
        ts.append(t)
        if len(ts) == bound + 1:
            break
    assert len(ts) == bound+1
    result = interpolate(ts, values)
    assert result[length, 0] and not result[length+1:, 0].any()
    assert not result[length:, 1:].any()
    d = result[:length+1, 0]
    n = result[:length, 1:]
    assert d[0] and np.array_equal(n[0], kron(expected(c) for c in cases)*d[0] % P)

    # In the etale algebra F_P[t]/D the coordinates of the labelled points
    # are N_x/N_1. A direct comparison there checks *every* monomial and pole.
    tmat = companion(d * pow(int(d[-1]), -1, P) % P)
    dp = np.arange(1, length+1) * d[1:] % P
    assert invdet(matpoly(dp, tmat))[0] != 0, 'test needs a squarefree eliminant'
    det, iden = invdet(matpoly(n[:, 0], tmat))
    assert det
    unit = eye(length)
    shape = tuple(c.d+1 for c in cases)
    aa, hh = unit, unit
    powers = []
    for i, c in enumerate(cases):
        shift = prod(shape[i+1:])
        x = matpoly(n[:, shift], tmat) @ iden % P
        assert not ((matpoly(c.q, x) - tmat @ matpoly(c.s, x)) % P).any()
        aa = aa @ matpoly(c.a, x) % P
        hh = hh @ matpoly(c.h, x) % P
        qs = matpoly([k*v for k,v in enumerate(c.q) if k], x)
        ss = matpoly([k*v for k,v in enumerate(c.s) if k], x)
        assert invdet((qs - tmat @ ss) % P)[0]
        pw = [unit]
        for _ in range(c.d):
            pw.append(pw[-1] @ x % P)
        powers.append(pw)
    assert not ((lam * aa - tmat @ hh) % P).any()
    assert invdet(aa)[0] and invdet(hh)[0]
    for k, exps in enumerate(product(*(range(d0) for d0 in shape))):
        v = n[:, 0]
        for pows, exp in zip(powers, exps):
            v = pows[exp] @ v % P
        assert np.array_equal(v, n[:, k]), exps
    return volume, length, n.shape[1], len(ts)


def examples():
    # Each s*a modulo q specifies the inverse of the moment multiplier.
    a = Pencil((0,0,1), (1,2), (1,), (3,1))
    b = Pencil((0,0,-1,1), (2,1,4), (5,2), (2,-2,1))
    c = Pencil((0,0,0,1), (1,3,2), (2,1), (7,5))
    d = Pencil((0,0,1,-2,1), (5,1,1,2), (1,), (4,1))
    f = Pencil((0,0,1), (1,), (1,), (9,7,1))
    yield (a,), 11
    yield (b,), 71
    yield (a,b), 19
    yield (d,c), 29
    yield (a,c,f), 61
    yield (a,b,c), 59


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    print(f'Prime {P}. Volume, length, basis monomials, interpolation samples')
    for cs, l in examples():
        print(tuple(c.r for c in cs), check(cs, l))
