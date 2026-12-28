"""Small integral node lists from Project B, version 2026-12-27.1.
The setup uses exact integers only. No divisions are performed in the data ring.
"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod


def primes_through(s):
    return [p for p in range(2, s + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def digits(i, p, r):
    z = []
    for _ in range(r):
        i, d = divmod(i, p)
        z.append(d)
    assert i == 0
    return tuple(z)


def convolve(x, y):
    z = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i + j] += a * b
    return z


def rem_monic(f, g):
    assert g[-1] == 1
    a = list(f)
    d = len(g) - 1
    for j in range(len(f) - 1, d - 1, -1):
        for i in range(d):
            a[j - d + i] -= a[j] * g[i]
    return a[:d]


@lru_cache(None)
def irreducible(p, e):
    for word in product(range(p), repeat=e):
        f = word + (1,)
        if all(any(a % p for a in rem_monic(f, g + (1,)))
               for d in range(1, e // 2 + 1) for g in product(range(p), repeat=d)):
            return f
    raise ArithmeticError("no monic irreducible polynomial found")


def crt_update(a, modulus, b, p):
    return a + modulus * (((b - a) * pow(modulus, -1, p)) % p)


def crt_nodes(s, *, rank=None):
    """Choose a common power-of-two rank and a different small degree per prime."""
    lo = 1 << (max(1, (s - 1).bit_length()) - 1).bit_length()
    r = lo if rank is None else rank
    assert r >= lo and (r & (r-1)) == 0
    poly = [0] * r
    nodes = [[0] * r for _ in range(s)]
    mod = 1
    for p in primes_through(s):
        e = 1
        while p**e < s:
            e *= 2
        assert r % e == 0 and p**e <= s**2
        factor = irreducible(p, e)
        f = [1]
        for _ in range(r // e):
            f = [c % p for c in convolve(f, factor)]
        poly = [crt_update(a, mod, b, p) for a, b in zip(poly, f[:-1], strict=True)]
        nodes = [[crt_update(a, mod, b, p) for a, b in zip(old, digits(i, p, r), strict=True)]
                 for i, old in enumerate(nodes)]
        mod *= p
    return tuple(poly) + (1,), tuple(tuple(v) for v in nodes)


def exact_quotient(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def det(rows):
    """Bareiss elimination with exact integer quotients. det(empty)=1."""
    a = [list(row) for row in rows]
    n, sign, previous = len(a), 1, 1
    if not n:
        return 1
    for k in range(n - 1):
        if a[k][k] == 0:
            pivot = next((i for i in range(k + 1, n) if a[i][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = exact_quotient(a[k][k] * a[i][j] - a[i][k] * a[k][j], previous)
        previous = a[k][k]
    return sign * a[-1][-1]


def bezout(a, b):
    u, v, x, y = 1, 0, 0, 1
    while b:
        q, r = divmod(a, b)
        a, b = b, r
        u, v, x, y = x, y, u - q * x, v - q * y
    assert abs(a) == 1
    return u * a, v * a


def add(u, v):
    return tuple(a + b for a, b in zip(u, v, strict=True))


def scale(a, u):
    return tuple(a * b for b in u)


def sub(u, v):
    return add(u, scale(-1, v))


@dataclass(frozen=True)
class Algebra:
    f: tuple

    @property
    def r(self):
        return len(self.f) - 1

    def basis(self, i):
        return tuple(int(j == i) for j in range(self.r))

    @property
    def zero(self):
        return (0,) * self.r

    @property
    def one(self):
        return self.basis(0)

    def mul(self, a, b):
        return tuple(rem_monic(convolve(a, b), self.f))

    def many(self, factors):
        z = self.one
        for v in factors:
            z = self.mul(z, v)
        return z

    def regular(self, a):
        return tuple(zip(*(self.mul(a, self.basis(i)) for i in range(self.r)), strict=True))

    def norm(self, a):
        return det(self.regular(a))

    def scaled_inverse(self, a, D):
        M = self.regular(a)
        q = exact_quotient(D, det(M))
        b = tuple(q * (-1)**j * det([row[:j] + row[j+1:] for row in M[1:]])
                  for j in range(self.r))
        assert self.mul(a, b) == scale(D, self.one)
        return b

    def poly_mul(self, x, y):
        z = [self.zero] * (len(x) + len(y) - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i+j] = add(z[i+j], self.mul(a, b))
        return z



class Lane:
    """Node list with a common integral decoding scale."""
    def __init__(self, f, nodes):
        self.A = A = Algebra(f)
        self.nodes = nodes
        self.D = prod(A.norm(sub(b, a)) for j, b in enumerate(nodes) for a in nodes[:j])
        assert self.D != 0
        self.weights = tuple(A.scaled_inverse(
            A.many(sub(a, b) for j, b in enumerate(nodes) if j != i), self.D)
            for i, a in enumerate(nodes))


    @lru_cache(None)
    def decoder(self, active):
        """Rows of the inverse transposed Vandermonde times D, over the algebra."""
        A = self.A
        result = []
        for i in active:
            w = A.mul(self.weights[i], A.many(sub(self.nodes[i], b)
                      for j, b in enumerate(self.nodes) if j not in active))
            q = [w]
            for j in active:
                if i != j:
                    q = A.poly_mul(q, [scale(-1, self.nodes[j]), A.one])
            result.append(q)
        return result

    @lru_cache(None)
    def power(self, i, k):
        return self.A.many([self.nodes[i]] * k)


@lru_cache(None)
def two_lanes(s):
    lists = Lane((0, 1), tuple((i,) for i in range(s))), Lane(*crt_nodes(s))
    assert gcd(lists[0].D, lists[1].D) == 1
    return lists
