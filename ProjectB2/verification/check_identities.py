"""Exact symbolic checks for rank insertion, chirped evaluations and Gauss sums."""
from sympy import (Matrix, Poly, ZZ, cyclotomic_poly, eye, expand,
                   kronecker_product, symbols)


def symbolic():
    t, u, v = symbols("t u v")
    zero = Matrix([1, 0])
    for P in (Matrix([[1, 0], [t, 1]]), Matrix([[1, t], [0, 1]])):
        for left, right in ((1, 1), (2, 4), (8, 1)):
            f = Matrix(symbols(f"f0:{left*right}"))
            inserter = kronecker_product(eye(left), P.inv()*zero, eye(right))
            after = kronecker_product(eye(left), P, eye(right))*inserter*f
            assert (after-kronecker_product(eye(left), zero, eye(right))*f).applyfunc(expand).is_zero_matrix
    W = Matrix([[1,u],[1,v]])
    # Conjugating this monomial matrix interchanges frequency characters.
    assert W*Matrix([[0,u*v],[1,0]]) == Matrix([[0,u],[v,0]])*W
    # Geometric Vandermonde via i*j = B(i)+B(j)+j-B(i-j) with B(i)=i*(i-1)/2.
    B = lambda i: i*(i-1)//2
    m = 7
    V = Matrix(m, m, lambda i,j: t**(i*j))
    L = Matrix.diag(*(t**B(i) for i in range(m)))
    R = Matrix.diag(*(t**(B(j)+j) for j in range(m)))
    C = Matrix(m,m,lambda i,j: t**(-B(i-j)))
    assert L*C*R == V
    # The no-wrap k-input shift blocks have distinct base-(k+1) sums.
    for k in range(2,9):
        sums = {i+(k+1)*j+(k+1)**2*(k-i-j)
                for i in range(k+1) for j in range(k+1-i)}
        assert len(sums) == (k+2)*(k+1)//2
    print("symbolic: insertion, monomial swap, geometric Vandermonde, product offsets")


def gauss(p, g):
    """Simultaneous reduction modulo Phi_p(x) and Phi_m(t), over Z."""
    x, t = symbols("x t")
    m = (p-1)//2
    assert m % 2 and pow(g,m,p) == 1 and len({pow(g,i,p) for i in range(m)}) == m
    F = Poly(cyclotomic_poly(p,x),x,domain=ZZ[t])
    G = Poly(cyclotomic_poly(m,t),t,domain=ZZ[x])

    def reduce(h):
        a = Poly(h,x,domain=ZZ[t]).rem(F)
        return Poly(a.as_expr(),t,domain=ZZ[x]).rem(G).as_expr()

    def orbit(sign,j):
        return sum(t**((-i*j)%m)*x**((sign*pow(g,i,p))%p) for i in range(m))

    for j in range(m):
        for sign in (-1,1):
            if j == 0 and sign == 1:
                continue
            A = orbit(1,j) + sign*orbit(-1,j)
            B = orbit(1,-j) + sign*orbit(-1,-j)
            assert reduce(A*B - sign*p) == 0
    u = orbit(1,0)
    assert reduce(u*u+u+(p+1)//4) == 0
    gamma = orbit(1,1)+orbit(-1,1)
    w = 1
    for _ in range(m):
        w = reduce(w*gamma)
    assert w != 0 and not w.has(x)
    print(f"Gauss: p={p}, m={m}, {2*m-1} inverse pairs, quadratic and binomial identities")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    symbolic()
    for pair in ((7,2),(11,3),(19,4)):
        gauss(*pair)
