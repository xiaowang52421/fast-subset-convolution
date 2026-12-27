"""Blockwise integer bilinear formula for ordinary polynomial multiplication."""
from functools import lru_cache
from .packets import rem_monic, convolve
from .correction import Correction


def shape(n):
    r = 1 << ((2*n-1).bit_length()-1).bit_length()
    b = r//2
    s = 2*((n+b-1)//b)-1
    return b, s, r


@lru_cache(maxsize=8)
def plan(s, r):
    return Correction(s, r)


def multiply_counted(x, y):
    n = len(x)
    assert len(y) == n and n > 0
    if n <= 8:
        return convolve(x, y), n*n
    b, s, r = shape(n)
    assert 2*b-1 <= r < n and 2*s*r <= 10*n
    code = plan(s, r)

    def split(w):
        return [tuple(w[i:i+b])+(0,)*(r-len(w[i:i+b])) for i in range(0, n, b)]

    products = []
    count = 0
    for left, right in zip(code.encode(split(x)), code.encode(split(y)), strict=True):
        prod = []
        for u, v in zip(left, right, strict=True):
            a, calls = multiply_counted(list(u), list(v))
            count += calls
            prod.append(tuple(rem_monic(a, code.A.f)))
        products.append(prod)
    totals = code.recover(tuple(range(s)), *products)
    out = [0]*(s*b+b-1)
    for i, z in enumerate(totals):
        assert not any(z[2*b-1:])
        for j in range(2*b-1):
            out[b*i+j] += z[j]
    assert not any(out[2*n-1:])
    return out[:2*n-1], count
