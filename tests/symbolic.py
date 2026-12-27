"""Exact certificates in Q and in Q[t]/(Phi_9), including denominators.

The faithful regular representation of the cyclotomic algebra makes all checks
ordinary rational matrix identities.  The check on denominators is separate.
"""
from itertools import product
import sympy as s


def index(i, r):
    return slice(i * r, (i + 1) * r)


def patch(matrix, ids, r, dim=4):
    out = s.eye(dim * r)
    for i, j in product(range(len(ids)), repeat=2):
        out[index(ids[i], r), index(ids[j], r)] = matrix[index(i, r), index(j, r)]
    return out


def allowed(x, ell):
    q = s.denom(x)
    while q % ell == 0:
        q //= ell
    return q == 1


def comm(a, b):
    return a * b * a.inv() * b.inv()


def verify_word(ell):
    if ell == 2:
        r = 1
        u = s.eye(r)
        a = 2 * u
        H = s.Matrix([[1, 1], [1, -1]])
        A, B = patch(H, (0, 1), r, 3), patch(H, (1, 2), r, 3)
        factors = [A, s.diag(1, -1, 1), B, A]
        pivot, coeff = 2 * u, u / 8
    else:
        r = 6
        u = s.eye(r)
        t = s.zeros(r)
        for j in range(r - 1):
            t[j + 1, j] = 1
        t[0, 5] = t[3, 5] = -1
        assert t**6 + t**3 + u == s.zeros(r)
        a = t
        w = t**3
        D = s.Matrix.vstack(*(s.Matrix.hstack(*(w**(i*j) for j in range(3))) for i in range(3)))
        assert D.inv() == s.Matrix.vstack(*(
            s.Matrix.hstack(*(w**((-i*j) % 3) for j in range(3))) for i in range(3))) / 3
        factors = [D.inv(), s.diag(u, t, -u-t), D]
        pivot = (u - w)*(u - w*t)/3
        coeff = (u + t + t**2)*(t*(u + t)).inv()/3
        for k in range(1, 9):
            assert all(allowed(x, ell) for x in (u - t**k).inv())
    M = s.prod(factors)
    ident = s.eye(3*r)
    P = s.diag(u, s.zeros(2*r))
    Q = M*P*M.inv()
    assert M[:r, :r] == s.zeros(r)
    assert M[r:2*r, :r] == pivot and M.inv()[:r, :r] == coeff
    assert Q*Q == Q and P*Q == s.zeros(3*r)
    d = s.diag(a, u, u)
    d1 = M*d*M.inv()
    C = comm(d, d1)
    g = (a-u)*(a.inv()-u)
    assert C == ident + s.diag(g, g, g)*Q*P
    E = comm(s.diag(u, a, u), C)
    lam = (a-u)*g*pivot*coeff
    scale = s.diag(u, lam.inv(), u)
    shear = scale*E*scale.inv()
    L = s.Matrix([[1, 0], [1, 1]])
    assert shear == patch(s.kronecker_product(L, u), [0, 1], r, 3)
    for b in [*factors, d, M, C, scale, pivot, coeff, lam]:
        assert all(allowed(x, ell) for m in (b, b.inv()) for x in m)
    # Place four copies of the 3-by-3 word in four coordinates.
    W = s.prod(patch(shear, p, r) for p in [(0, 2, 1), (1, 3, 0), (0, 1, 2), (2, 3, 0)])
    assert W == s.kronecker_product(L, L, u)
    print(f"p={ell}, rank={r}: localized word, units, commutators, L tensor L verified")


def verify_glue():
    a, b, x, y, l, m = s.symbols("a b x y l m")
    assert s.expand((a*l+b*m)*x - (a*(l*x)+b*(m*x))) == 0
    I = s.eye(2)
    A = s.Matrix([[1, 2], [3, 4]])
    assert A.adjugate()*A == A.det()*I
    # A polynomial two-parameter example over an integral polynomial ring.
    P = s.Matrix([[1, x, x**2], [1, y, y**2], [1, l, l**2]])
    assert s.factor(P.det()) == s.factor((y-x)*(l-x)*(l-y))
    assert (P.adjugate()*P-P.det()*s.eye(3)).applyfunc(s.expand) == s.zeros(3)
    print("Vandermonde and adjugate identities verified in Z[x,y,l]")


if __name__ == "__main__":
    verify_word(2)
    verify_word(3)
    verify_glue()
