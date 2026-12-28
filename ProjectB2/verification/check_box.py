"""Exact equality of every coefficient using integer pairs, independently
of the generator's field arithmetic and its basis changes.
"""
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from box_arc import formula


def verify(b, n, expected):
    # Identify w by the integer identity w+w^(-1) = u.
    u = {3:-1, 4:0, 6:1}[b]
    idx, data = formula(b,n)
    N = b**n
    assert set(idx) == set(product(range(b), repeat=n)) and len(idx) == N
    assert len(data) == expected
    den = lcm(*(part.denominator for abc in data for row in abc for z in row
                for part in (z.r,z.s)))
    def scale(x):
        assert type(x) in (int,Fraction) and den % x.denominator == 0
        return x.numerator * (den//x.denominator)
    values = [[[0,0] for _ in range(N)] for _ in range(N*N)]
    for abc in data:
        a,b1,c = [[(scale(z.r),scale(z.s)) for z in row] for row in abc]
        for i,(e,f) in enumerate(a):
            for j,(g,h) in enumerate(b1):
                p,q = e*g-f*h,e*h+f*g+u*f*h
                if not (p or q):
                    continue
                pq = p+u*q
                for elem,(r,s) in zip(values[i*N+j],c):
                    elem[0] += p*r-q*s
                    elem[1] += q*r+pq*s
    ones = 0
    for i,j,k in product(range(N),repeat=3):
        ok = all(x+y+z == b-1 for x,y,z in zip(idx[i],idx[j],idx[k]))
        assert values[i*N+j][k] == [den**3 if ok else 0,0], (b,n,i,j,k)
        ones += ok
    assert ones == (b*(b+1)//2)**n
    print(f'b={b} n={n} terms={expected} coefficients={N**3} ones={ones} common_vector_den={den}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    for case in [(3,2,18),(4,2,34),(3,3,63),(6,2,81)]:
        verify(*case)
