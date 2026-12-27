"""Two division-free scaled products over a ring with identity.

Scalar 0 in a padded position denotes the central additive zero.  Ring
elements used in experiments implement multiplication by Python integers.
All divisions in the source manipulate lengths or compile integer constants.
"""
from math import isqrt
from .packets import bezout, convolve


def fold(f, p, q):
    """Reduce in the power basis of Phi_q for q a power of p in {2,3}."""
    a = [0] * q
    for i, x in enumerate(f):
        a[i % q] += x
    step = q // p
    d = q - step
    return [a[i] - a[d + i % step] for i in range(d)]


def shift(a, t, p, q):
    return fold([0] * (t % q) + a, p, q)


def transform(x, p, q, sign):
    """Unnormalized radix-p transform with formal root T of order q."""
    n = len(x)
    if n == 1:
        return x
    cols = [transform(x[j::p], p, q, sign) for j in range(p)]
    out = []
    for i in range(n):
        h = i % (n // p)
        row = cols[0][h]
        for j in range(1, p):
            v = shift(cols[j][h], sign * i * j * (q // n), p, q)
            row = [a + b for a, b in zip(row, v, strict=True)]
        out.append(row)
    return out


def scaled_product(x, y, p, cutoff=16):
    """Return (p-power scale, scale times the full product)."""
    n = len(x)
    assert n == len(y) and n >= 1
    b = isqrt(n - 1) + 1
    m = (n + b - 1) // b
    q = p
    while q < 2 * m - 1 or q - q // p < 2 * b - 1:
        q *= p
    d = q - q // p
    if n <= cutoff or d >= n:
        return 1, convolve(x, y)

    def split(z):
        return [[z[i*b+j] if j < b and i*b+j < n else 0 for j in range(d)] for i in range(q)]

    u = transform(split(x), p, q, 1)
    v = transform(split(y), p, q, 1)
    pairs = [scaled_product(a, c, p, cutoff) for a, c in zip(u, v, strict=True)]
    factor = pairs[0][0]
    assert all(g == factor for g, _ in pairs)
    z = transform([fold(r, p, q) for _, r in pairs], p, q, -1)
    out = [0] * (2*n - 1)
    for i in range(2*m - 1):
        for j in range(min(2*b - 1, 2*n - 1 - i*b)):
            out[i*b+j] += z[i][j]
    return factor*q, out


def multiply(x, y, cutoff=16):
    if not x or not y:
        raise ValueError("positive lengths required")
    n = max(len(x), len(y))
    a, b = x + [0]*(n-len(x)), y + [0]*(n-len(y))
    d, u = scaled_product(a, b, 2, cutoff)
    e, v = scaled_product(a, b, 3, cutoff)
    p, q = bezout(d, e)
    return [p*x0 + q*y0 for x0, y0 in zip(u, v, strict=True)][:len(x)+len(y)-1]
