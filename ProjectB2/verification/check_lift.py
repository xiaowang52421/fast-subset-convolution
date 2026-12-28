"""Exact integral rank construction for an example with three local blocks.

Use different block orderings at 2, 3 and 5. The old and the short power
bases both lose digits. Direct multiplication in the original basis is
an independent reference. The test does not construct a modular curve.
"""
from itertools import product
from math import prod
from sympy import Matrix, Poly, diag, eye, symbols, zeros, ZZ
from sympy.ntheory.modular import crt

X = symbols("X")
PRIMES = (2, 3, 5)
# Blocks Z[w]/(w^2 - u*w - v); primitive element is alpha + beta*w.
BLOCKS = ((0, 2, 1, 2), (1, -1, 3, 3), (0, -1, 5, 5))
H = 2 * len(BLOCKS)


def multiply(a, b):
    data = []
    for i, (u, v, _, _) in enumerate(BLOCKS):
        r, s = a[2*i:2*i+2, 0]
        t, w = b[2*i:2*i+2, 0]
        data.extend((r*t + v*s*w, r*w + s*t + u*s*w))
    return Matrix(data)


def polynomial(vec):
    return Poly.from_list(list(reversed(vec)), X, domain=ZZ)


def coefficients(poly, length):
    return Matrix([poly.nth(j) for j in range(length)])


def vp(integer, p):
    n = abs(int(integer))
    assert n > 0
    value = 0
    while n % p == 0:
        n //= p
        value += 1
    return value


def integral(A):
    return all(all(z.as_numer_denom()[1] % p for p in PRIMES) for z in A)


def verify():
    units = Matrix([1, 0] * (H // 2))
    x = Matrix([z for row in BLOCKS for z in row[2:]])
    columns = [units]
    for _ in range(1, H):
        columns.append(multiply(columns[-1], x))
    U = Matrix.hstack(*columns)
    V = Matrix(2*H-1, 2*H-1, lambda i,j: i**j)
    du, dv = U.det(), V.det()
    assert all(vp(du, p) for p in PRIMES)
    k = [3*vp(du,p)+vp(dv,p)+1 for p in PRIMES]
    moduli = [p**e for p,e in zip(PRIMES,k)]
    def lift(i, vals):
        # Permute the three exact factors differently at the three primes.
        residues = [vals[(i+j) % len(BLOCKS)] for j in range(len(PRIMES))]
        answer, _ = crt(moduli, residues)
        return int(answer)

    fac = [Poly((X-a)**2-u*b*(X-a)-v*b*b,X,domain=ZZ) for u,v,a,b in BLOCKS]
    F = prod(fac)
    assert F.gcd(F.diff()).degree() == 0
    new, changes = [], []
    for i in range(len(BLOCKS)):
        new.append(Poly(X**2 + sum(lift(i,[f.nth(j) for f in fac])*X**j
                                  for j in range(2)), X, domain=ZZ))
        changes.append(Matrix([[1,lift(i,[z[2] for z in BLOCKS])],
                               [0,lift(i,[z[3] for z in BLOCKS])]]))
    G = prod(new)
    assert G != F
    C = diag(*changes)
    R = Matrix.hstack(*(Matrix.vstack(*(coefficients(Poly(X**i,X,domain=ZZ).rem(g),2)
                                         for g in new)) for i in range(H)))
    assert not integral(U.inv()) and not integral(C.inv())
    J = C * R * U.inv()
    assert integral(J) and integral(J.inv())

    def block_product(i, s, t):
        # Per-block multiplication in the C-coordinate basis.
        a, b = -new[i].nth(1), -new[i].nth(0)
        r, w = changes[i].inv()*s
        l, z = changes[i].inv()*t
        return changes[i]*Matrix([r*l+b*w*z, r*z+w*l+a*w*z])

    B = eye(2)
    for i, u, v in product(range(len(new)), range(2), range(2)):
        assert integral(block_product(i, B[:,u], B[:,v]))
    K = coefficients(G-F,H)/(du**2*dv)
    assert integral(K)
    # Evaluate the bilinear correction via integer adjugates, including scaling.
    adj = V.adjugate()
    def correct(j):
        f = polynomial(adj[:,j])
        q = f.quo(G)
        return U*coefficients(((G-F)*q).rem(F),H)/(du**2*dv)
    L = Matrix.hstack(*(correct(j) for j in range(2*H-1)))
    assert integral(L)
    W = V[:,:H]*U.adjugate()
    assert integral(W)
    T = eye(H)
    nonzero = 0
    for i,j in product(range(H), repeat=2):
        a,b = J[:,i],J[:,j]
        blocks = [block_product(k,a[2*k:2*k+2,0],b[2*k:2*k+2,0]) for k in range(H//2)]
        base = J.inv()*Matrix.vstack(*blocks)
        fix = L*W[:,i].multiply_elementwise(W[:,j])
        nonzero += int(fix != zeros(H,1))
        assert base + fix == multiply(T[:,i],T[:,j])
    assert nonzero
    print(f'local lift: {H**2} exact basis pairs, {nonzero} nonzero corrections, primes={PRIMES}, precision={k}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    verify()
