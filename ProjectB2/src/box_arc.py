"""Explicit exact decompositions for small equal-sided boxes.

The coefficient ring is Q[w]/(w^2-u*w+1), u = -1,0,1 for b = 3,4,6.
The demonstration uses only one-coordinate flags. They suffice for odd b
and for n=2. The general theorem pairs coordinates when b is even and n>2.
"""
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

class Quadratic:
    __slots__ = ('r', 's')
    u: int

    def __init__(self, r, s=0):
        self.r, self.s = r, s

    def __neg__(self):
        return type(self)(-self.r, -self.s)

    def __add__(self, y):
        if isinstance(y, Quadratic):
            assert self.u == y.u
            return type(self)(self.r+y.r, self.s+y.s)
        return type(self)(self.r+y, self.s)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        if isinstance(y, Quadratic):
            assert self.u == y.u
            a, b, c, d = self.r, self.s, y.r, y.s
            return type(self)(a*c-b*d, a*d+b*c+self.u*b*d)
        return type(self)(self.r*y, self.s*y)

    __rmul__ = __mul__

    def __pow__(self, m):
        assert m >= 0
        return prod([self]*m, start=type(self)(1))

    def __bool__(self):
        return bool(self.r or self.s)


@cache
def quad_type(b):
    class Quad(Quadratic):
        __slots__ = ()
        u = {3:-1,4:0,6:1}[b]
    return Quad


def permutation(b, side):
    c = b//2
    def cost(j):
        if side == 0:
            return j
        if side == 1:
            return (j+c) % b
        if b % 2:
            return 3*c-j-(j+c) % b
        return 2*c-2-2*(j % c) + j//c
    return sorted(range(b), key=cost)


def linear_factors(indices, roots):
    Quad = type(roots[0])
    coeffs = [Quad(1)]
    for j in indices:
        coeffs = [-roots[j]*a+c for a,c in zip(coeffs+[Quad(0)], [Quad(0)]+coeffs)]
    return coeffs


def cut(r, count, roots):
    """Ray polynomial with leading low term Z^r and count prescribed roots.
    For r<b, use the monic remainder at those roots and Z^b=1 on the sample.
    """
    Quad = type(roots[0])
    b = len(roots)
    if count == 0:
        return {r:Quad(1)}
    if r >= b:
        coeffs = linear_factors(range(count), roots)
        # Divide by the constant term, a signed root of unity.
        inv = roots[(-count*(count-1)//2) % b] * (-1)**count
        return {r+j:v*inv for j,v in enumerate(coeffs)}
    rem = [Quad(0)]*r + [Quad(1)]
    divisor = linear_factors(range(count), roots)
    for j in range(r-count, -1, -1):
        c = rem[j+count]
        for k, a in enumerate(divisor):
            rem[j+k] = rem[j+k] - c*a
    return {r:Quad(1), **{b+j:-a for j,a in enumerate(rem) if a}}


def make_side(b, n, side, roots, indices, rays, losses):
    Quad = type(roots[0])
    order = permutation(b, side)
    values = [[prod((roots[y]-roots[h] for h in order[:i]), start=Quad(1))
               for i in range(b)] for y in range(b)]
    # Tables indexed by ray, input monomial, and power of the last coordinate.
    table = []
    for y, count in zip(rays,losses):
        cols = []
        for a in indices:
            q = prod((values[j][i] for i,j in zip(a, y)), start=Quad(1))
            v = cut(sum(a), count if side == 0 else 0, roots)
            col = {r:q*c for r,c in v.items() if q and c}
            assert all(r <= b-1+sum(order.index(j) for j in y)
                       + (count if side == 0 else 0) for r in col)
            cols.append(col)
        table.append(cols)
    # Recover the t=0 matrix by inverse finite Fourier sums over ray indices.
    # Only monomials with every exponent below b survive. The matrix is
    # unit lower triangular in (total degree, final exponent) order.
    change = []
    for i,a in enumerate(indices):
        entries = []
        for k,e in enumerate(indices):
            h = sum(e)
            x = sum((row[i].get(h, Quad(0)) *
                     roots[(-sum(u*v for u,v in zip(y, e))) % b]
                     for y,row in zip(rays, table)), start=Quad(0)) * Fraction(1,len(rays))
            if k == i:
                assert x.r == 1 and x.s == 0
            elif x:
                assert k > i
                entries.append((k,x))
        change.append(entries)
    return table, change


def formula(b,n):
    if b not in (3,4,6) or n < 2 or (b % 2 == 0 and n != 2):
        raise ValueError('demo supports b=3 with n>=2 or (b,n)=(4,2),(6,2)')
    Quad = quad_type(b)
    w = Quad(0,1)
    roots = [w**j for j in range(b)]
    D = n*(b-1)
    N = b**n
    d = ((n+1)*(b-1)+2*b-1)//(2*b)
    indices = sorted(product(range(b),repeat=n), key=lambda a:(sum(a),a[-1]))
    rays = list(product(range(b),repeat=n-1))
    orders = [permutation(b,h) for h in range(3)]
    losses = [D+b*d+b-1-3*(b-1)-sum(order.index(j) for order in orders for j in y)
              for y in rays]
    assert all(0 <= k <= b for k in losses)
    tables = [make_side(b,n,h,roots,indices,rays,losses) for h in range(3)]
    samples = list(range(1,d+2))
    terms = []
    for z in samples:
        weight = prod(Fraction(v**b,v**b-z**b) for v in samples if v != z)
        for iy,y in enumerate(rays):
            for j in range(b):
                t = roots[j]*z
                factor = roots[(sum(y)-j*D) % b] * (weight/Fraction(N*z**D))
                forms = []
                for table,change in tables:
                    row = [sum((c*t**r for r,c in col.items()),start=Quad(0)) for col in table[iy]]
                    for i in reversed(range(N)):
                        for k,x in change[i]:
                            row[i] = row[i] - row[k]*x
                    forms.append(row)
                if not any(forms[0]):
                    assert z == 1 and j < losses[iy]
                    continue
                forms[0] = [a*factor for a in forms[0]]
                terms.append(forms)
    assert len(terms) == N + (n+1)*(b-1)*N//(2*b)
    return indices, terms
