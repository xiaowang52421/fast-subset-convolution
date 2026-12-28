"""Tests of Appendix I over integral jets and over residue rings.

The mixed box uses the fixed free ring Z[u]/(u^2-u+1) with nodes
0, 1, u. Their differences are units, also in residue characteristic 2.
Perform the lift over the integers and specialize afterwards.
"""
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import sys
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.box_arc import quad_type, linear_factors

Q = quad_type(6)
ZERO, ONE, U = Q(0), Q(1), Q(0,1)
NODES = (ZERO, ONE, U)
SIDES = (2,3,2)
INDICES = tuple(product(*(range(d) for d in SIDES)))
D = sum(d-1 for d in SIDES)
H = 2*D+1
MODS = (2,3,4,6,8,9,12,30,72,998244353)


def jet(a, j=0):
    return tuple(a if i == j else ZERO for i in range(H))


def mul(a,b):
    return tuple(sum((a[i]*b[k-i] for i in range(k+1)), ZERO) for k in range(H))


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def neg(a):
    return tuple(-x for x in a)


def inv(a):
    # Every inversion in this test starts with a constant of norm 1.
    c = Q(a[0].r+a[0].s,-a[0].s)
    assert not c*a[0]-ONE
    b = [c]
    for k in range(1,H):
        b.append(-c*sum((a[k-i]*b[i] for i in range(k)),ZERO))
    assert all(not (x-y) for x,y in zip(mul(a,b),jet(ONE)))
    return tuple(b)


def evaluate(f,x):
    y = jet(ZERO)
    for a in reversed(f):
        y = add(mul(y,x),a)
    return y


def grid(c):
    d = len(c)
    q = linear_factors(range(d),NODES)
    L = [add(jet(q[j]),jet(Q(c[j]),d-j)) for j in range(d)]+[jet(ONE)]
    roots = []
    for i in range(d):
        r = jet(NODES[i])
        den = prod((NODES[i]-NODES[j] for j in range(d) if j!=i), start=ONE)
        slope = inv(jet(den))[0]
        for k in range(1,H):
            r = add(r,jet(-slope*evaluate(L,r)[k],k))
        assert not any(evaluate(L,r))
        roots.append(r)
    V = [[jet(ONE)] for _ in range(d)]
    for row,r in zip(V,roots):
        for _ in range(d-1):
            row.append(mul(row[-1],r))
    cols = []
    for i,r in enumerate(roots):
        basis = [jet(ONE)]
        for j,s in enumerate(roots):
            if i == j:
                continue
            basis = [add(neg(mul(u,s)),v)
                     for u,v in zip(basis+[jet(ZERO)], [jet(ZERO)]+basis)]
        scale = inv(evaluate(basis,r))
        cols.append([mul(v,scale) for v in basis])
    return V, list(zip(*cols))


def apply(Ms,f):
    for i, M in enumerate(Ms):
        g = {}
        for x in INDICES:
            t = jet(ZERO)
            for j, a in enumerate(M[x[i]]):
                y = (*x[:i],j,*x[i+1:])
                t = add(t,mul(a,f[y]))
            g[x] = t
        f = g
    return f


def by_grid(c,f,g):
    V,W = zip(*(grid(row) for row in c))
    def encode(values):
        return apply(V,{x:jet(Q(values[x]),D-sum(x)) for x in INDICES})
    a,b = encode(f),encode(g)
    y = apply(W,{x:mul(a[x],b[x]) for x in INDICES})
    result = {}
    for x in INDICES:
        z = y[x][2*D-sum(x)]
        assert z.s == 0
        result[x] = z.r
    return result


def school(c,f,g):
    out = dict.fromkeys(INDICES,0)
    def reduce(x,v):
        for i,d in enumerate(SIDES):
            if x[i]>=d:
                for j,r in enumerate(c[i]):
                    reduce((*x[:i],x[i]-d+j,*x[i+1:]),-r*v)
                return
        out[x] += v
    for x,y in product(INDICES,repeat=2):
        reduce(tuple(i+j for i,j in zip(x,y)),f[x]*g[y])
    return out


def check_insertion():
    # No common axis matrix. Compare complete transformed columns.
    Ps = [sp.Matrix([[1,i+1,2],[0,1,i+3],[0,0,1]]) for i in range(3)]
    P = sp.kronecker_product(*Ps)
    enlarged = sp.kronecker_product(P,sp.eye(3))
    checks = 0
    for label in range(3):
        for i in range(4):
            A = sp.zeros(81,27)
            expected = sp.zeros(81,27)
            for j,x in enumerate(product(range(3),repeat=3)):
                def row(y):
                    return sum(3**(3-u)*z for u,z in enumerate(y))
                if i == 3:
                    A[row((*x,label)),j] = 1
                    expected[row((*x,label)),j] = 1
                    continue
                expected[row((*x[:i],label,*x[i+1:],x[i])),j] = 1
                v = Ps[i].inv()[:,label]
                for u,w in product(range(3),repeat=2):
                    A[row((*x[:i],u,*x[i+1:],w)),j] = v[u]*Ps[i][w,x[i]]
            assert enlarged*A == expected*P
            checks += 81*27
    print("mixed insertion:",checks,"integer matrix entries")


def check_flags():
    x,y = sp.symbols("x y")
    P = sp.Matrix([[1+x*y,x],[y,1]])
    I, O = sp.eye(2), sp.zeros(2)
    block = lambda A,B,C,D: A.row_join(B).col_join(C.row_join(D))
    left = block(I,P,O,I)
    T = left*block(I,O,-P.inv(),I)*left*block(O,-I,I,O)
    assert (T-sp.diag(P,P.inv())).applyfunc(sp.expand) == sp.zeros(4)
    for l in range(1,8):
        for flags in product((0,1),repeat=l):
            power = 0
            for i,flag in enumerate(flags):
                power += (1-2*flag)*(1<<i)
                if not flag:
                    break
            else:
                power += 1<<l
            assert power == 1
    # Work in the free extension with relation u * product(u-a_i) = 1.
    t = sp.Symbol("t")
    for modulus in MODS:
        factors = [t,t-2,t-3,t-6]
        relation = sp.Poly(prod(factors)-1,t,domain=sp.ZZ)
        for i,z in enumerate(factors):
            u = prod(factors[:i]+factors[i+1:])
            rem = sp.Poly(z*u,t,domain=sp.ZZ).rem(relation)
            assert [int(a)%modulus for a in rem.all_coeffs()] == [1]
    print("flag transfer, 254 prefix patterns and free-extension units passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    check_insertion()
    check_flags()
    rng = Random(630212)
    for mod in MODS:
        c = [[rng.randrange(-8,9) for _ in range(d)] for d in SIDES]
        f,g = [{x:rng.randrange(-17,18) for x in INDICES} for _ in range(2)]
        a,b = by_grid(c,f,g),school(c,f,g)
        assert a==b
        assert all(a[x]%mod==b[x]%mod for x in INDICES)
    print(f"mixed monic box {SIDES}: {len(MODS)*len(INDICES)} exact integer and modular outputs")
