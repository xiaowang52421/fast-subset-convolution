"""Rational rank decompositions from the two-bit interpolation flags.

Each rank-one term stores a rational coefficient and three primitive integer
vectors. Bit 0 is the low bit. Inputs on the third side use complements of
output indices. No third-party dependencies are needed.
"""
from fractions import Fraction
from functools import reduce
from itertools import product
from math import gcd, prod


def pair_axis(index, side):
    # Around the three corners 00 -> 10 -> 01 -> 00.
    vertices = (0, 1, 2)
    low, high = vertices[side], vertices[(side + 1) % 3]
    return index, low, high


def flags(m, side):
    """Low and high vertex on each 2-bit piece, and an optional last bit."""
    blocks = [pair_axis(j, side) for j in range(0, m-1, 2)]
    if m % 2:
        low = int(side == 2)
        blocks.append((m-1, low, low ^ 1))
    return blocks


def vertex_value(v, j, binary):
    b = (v >> j) & 1
    return b if binary else 2*b-1


def rootlist(mask, m, layout, binary):
    """q_mask is the product of x_j minus the listed coordinate roots."""
    roots = []
    for first, low, high in layout:
        width = min(2, m-first)
        bits = mask >> first & ((1 << width)-1)
        # A degree-two polynomial is supported on the high vertex alone.
        pivot = (high ^ 3) if bits == 3 else low
        for j in range(width):
            if (bits >> j) & 1:
                roots.append((first+j, vertex_value(pivot, j, binary)))
    return roots


def table(n, side, binary):
    """Return pairs (highest allowed degree, degree-preserving corrected row)."""
    m = n if binary else n-1
    layout = flags(m, side)
    roots = [rootlist(s, m, layout, binary) for s in range(1 << m)]
    rows = []
    for y in range(1 << m):
        q = [prod(vertex_value(y, j, binary)-v for j, v in r) for r in roots]
        cap = max(s.bit_count() for s, x in enumerate(q) if x)
        if binary:
            rows.append((cap, q))
        else:
            # At t=0 the only correction terms carry the homogenizing bit.
            # Its inverse adds back the degree-one drops in q.
            low = [q[s] + sum(v*q[s ^ (1 << j)] for j, v in r)
                   for s, r in enumerate(roots)]
            row = low + q
            assert max(s.bit_count() for s, x in enumerate(row) if x) == cap+1
            rows.append((cap+1, row))
    return rows


def primitive(c, forms):
    result = []
    for row in forms:
        d = reduce(gcd, row)
        if next(x for x in row if x) < 0:
            d = -d
        result.append([x//d for x in row])
        c *= d
    return [c.numerator, c.denominator, *result]


def interpolate(nodes):
    return [prod((Fraction(t, t-s) for t in nodes if t != s), start=Fraction(1))
            for s in nodes]


def formula(n, binary=False, infinity=None):
    """Over Q. In odd characteristic these formulas can be reduced whenever
    all denominators remain units. The binary variant uses {0,t} instead.
    """
    if n < 1:
        raise ValueError('positive n required')
    if infinity is None:
        infinity = (n % 2 == 1) if binary else n % 4 in (0, 1)
    d = (n+1)//2 if binary else n//4+1
    bases = [table(n, side, binary) for side in range(3)]
    cut = not binary and n % 4 == 2
    samples = list(range(1, d+2-int(infinity)))
    ts = samples if binary else [z*z for z in samples]
    terms = []
    m = n if binary else n-1
    for z, coeff in zip(samples, interpolate(ts)):
        for y in range(1 << m):
            for a in ((z,) if binary else (z, -z)):
                sign = (-1)**(m-y.bit_count())
                c = coeff * Fraction(sign, (1 if binary else 2**n)*a**n)
                if cut:
                    # Multiply the functional by 1+(x_{n-1}-x_n)/2. On low
                    # vertices this becomes 1-x_n. One sheet disappears at t=1.
                    if not (y & (1 << (n-2))):
                        c *= 1-a
                        if c == 0:
                            continue
                forms = [[x*a**s.bit_count() for s, x in enumerate(t[y][1])]
                         for t in bases]
                if cut:
                    # Undo multiplication by that unit in the special fibre:
                    # 1 - x_{n-1}/2 + x_n/2 - x_{n-1} x_n/2.
                    p, q = 1 << (n-2), 1 << (n-1)
                    row = forms[0]
                    forms[0] = [2*v - (0 if s & p else row[s|p])
                                + (0 if s & q else row[s|q])
                                - (0 if s & (p|q) else row[s|p|q])
                                for s, v in enumerate(row)]
                    c /= 2
                terms.append(primitive(c, forms))
    if infinity:
        cap = n+d if binary else n+2*d
        for y in range(1 << m):
            heights = [t[y][0] for t in bases]
            if sum(heights) > cap:
                raise ValueError('single-term leading-layer test not applicable')
            if sum(heights) == cap:
                forms = [[x if s.bit_count() == a else 0
                          for s, x in enumerate(t[y][1])] for t, a in zip(bases, heights)]
                sign = (-1)**(m-y.bit_count())
                c = Fraction(sign*prod(-t for t in ts), 1 if binary else 2**m)
                terms.append(primitive(c, forms))
    return terms


def product_table(n, f, g, binary=False):
    result = [Fraction(0) for _ in range(1 << n)]
    for num, den, a, b, c in formula(n, binary):
        u = sum(x*y for x,y in zip(a, f))
        v = sum(x*y for x,y in zip(b, g))
        w = Fraction(num*u*v, den)
        for j, z in enumerate(reversed(c)):
            result[j] += w*z
    assert all(x.denominator == 1 for x in result)
    return [int(x) for x in result]


if __name__ == '__main__':
    import json
    import sys
    n = int(sys.argv[1])
    json.dump({'n': n, 'terms': formula(n)}, sys.stdout,
              ensure_ascii=False, separators=(',', ':'))
    print()
