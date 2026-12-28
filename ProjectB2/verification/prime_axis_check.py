"""Exact checks for one prime axis over Z/432Z, with neither 2 nor 3 invertible.

The primitive fifth root is formal.  The cyclic prime is 11.  The first
check uses two Fourier orbits and their quadratic/binomial basis.  The
second independently evaluates the common-parameter deformation in jets,
including both endpoints, then compares against direct cyclic multiplication.
Only Python's standard library is used.
"""

from math import comb
from random import Random


MOD = 16 * 27
P = 11
M = 5
G = 3
R = 4
H = 2 * R + 2


class Scalar(tuple):
    """Power basis modulo Phi_5 over Z/432Z."""

    def __new__(cls, *values):
        return tuple.__new__(cls, tuple(x % MOD for x in values))

    def __add__(self, other):
        if isinstance(other, int):
            return Scalar(self[0] + other, *self[1:])
        return Scalar(*(x + y for x, y in zip(self, other, strict=True)))

    __radd__ = __add__

    def __neg__(self):
        return Scalar(*(-x for x in self))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            return Scalar(*(x * other for x in self))
        v = [0] * M
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                v[(i + j) % M] += a * b
        return Scalar(*(x - v[-1] for x in v[:-1]))

    __rmul__ = __mul__

    def __pow__(self, exp):
        assert exp >= 0
        a, b = ONE, self
        while exp:
            if exp % 2:
                a *= b
            b *= b
            exp //= 2
        return a

    def inverse(self):
        # Both 2 and 3 have multiplicative order 4 modulo 5.
        exponent = (2**4 - 1) * 2**3 * (3**4 - 1) * 3**2
        v = self ** (exponent - 1)
        assert v * self == ONE
        return v


ZERO = Scalar(0, 0, 0, 0)
ONE = Scalar(1, 0, 0, 0)
W = Scalar(0, 1, 0, 0)
M_INV = pow(M, -1, MOD)
P_INV = pow(P, -1, MOD)
ORBIT = [pow(G, i, P) for i in range(M)]
assert sorted(ORBIT + [P - a for a in ORBIT]) == list(range(1, P))
assert W**M == ONE and W != ONE


def phase(i):
    return W ** (i % M)


def quotient(a, b):
    """Multiply in the nontrivial factor in its nonzero-residue basis."""
    v = [ZERO] * P
    for i in range(1, P):
        for j in range(1, P):
            v[(i + j) % P] += a[i] * b[j]
    return [t - v[0] for t in v]


def orbit(j, sign):
    a = [ZERO] * P
    for i, pos in enumerate(ORBIT):
        a[sign * pos % P] = phase(-i * j)
    return a


def vector_sum(x, y):
    return [a + b for a, b in zip(x, y, strict=True)]


def scale(c, a):
    return [c * x for x in a]


BASIS_ONE = [ZERO] + [-ONE] * (P - 1)
U = orbit(0, 1)
GAMMA = vector_sum(orbit(1, 1), orbit(1, -1))
POWERS = [BASIS_ONE]
for _ in range(M):
    POWERS.append(quotient(POWERS[-1], GAMMA))
LAMBDA = -POWERS[-1][1]
assert POWERS[-1] == scale(LAMBDA, BASIS_ONE)
assert LAMBDA * LAMBDA.inverse() == ONE
assert vector_sum(quotient(U, U), U) == scale(-3, BASIS_ONE)
BLOCKS = []
for j in range(M):
    gamma_j = vector_sum(orbit(j, 1), orbit(j, -1))
    s = POWERS[j]
    u_s = quotient(U, s)
    kappa, a, b = s[1], u_s[1], u_s[P - 1]
    assert s == scale(kappa, gamma_j)
    assert u_s == vector_sum(scale(a, orbit(j, 1)), scale(b, orbit(j, -1)))
    BLOCKS.append((kappa, a, b, (kappa * (b - a)).inverse()))


def encode(v):
    c = []
    for j, (kappa, a, b, det_inv) in enumerate(BLOCKS):
        def frequency(sign):
            z = sum(phase(j * i) * v[sign * pos % P] for i, pos in enumerate(ORBIT))
            return z * M_INV - (v[0] if j == 0 else ZERO)

        s = frequency(1)
        t = frequency(-1)
        c.append(((s * b - t * a) * det_inv, (t - s) * kappa * det_inv))
    return sum(v), c


def decode(scalar, c):
    v = [ZERO] * P
    for (a, b), power in zip(c, POWERS[:-1], strict=True):
        v = vector_sum(v, vector_sum(scale(a, power), scale(b, quotient(U, power))))
    constant = (scalar - sum(v)) * P_INV
    return [x + constant for x in v]


def jet(c, h):
    return [c] + [ZERO] * (h - 1)


def mul(a, b):
    h = len(a)
    assert h == len(b)
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(h)]


def inv(a):
    v = [a[0].inverse()]
    for k in range(1, len(a)):
        v.append(-v[0] * sum(a[i] * v[k - i] for i in range(1, k + 1)))
    assert mul(a, v) == jet(ONE, len(a))
    return v


def scalar_root(c, h):
    v = jet(ONE, h)
    for k in range(1, h):
        pow_m = v
        for _ in range(M - 1):
            pow_m = mul(pow_m, v)
        v[k] = ((c if k == 1 else ZERO) - pow_m[k]) * M_INV
    return v


def pair_mul(a, b):
    u, v = a
    x, y = b
    return u * x - 3 * v * y, u * y + v * x - v * y


def lift_at_one():
    v = [(ZERO, ONE)]
    for k in range(1, R):
        t, u = (3 * ONE if k == 1 else ZERO), ZERO
        for i in range(1, k):
            a, b = pair_mul(v[i], v[k - i])
            t += a
            u += b
        v.append(pair_mul((t, u), (ONE * P_INV, ONE * (2 * P_INV))))
    return [x for x, _ in v], [y for _, y in v]


def lift_at_zero(start):
    v = [start * ONE]
    for k in range(1, H):
        u = 3 * ONE if k == 1 else ZERO
        u += sum(v[i] * v[k - i] for i in range(1, k))
        v.append(-(2 * start + 1) * u)
    return v


def translate(v, c, h):
    return [sum((v[j] * comb(j, i) * (c ** (j - i)) for j in range(i, len(v))), ZERO)
            for i in range(h)]


ALPHA, BETA = lift_at_one()
U0, U1 = lift_at_zero(0), lift_at_zero(-1)
Y0, Y1 = scalar_root(LAMBDA - 1, H), scalar_root(ONE - LAMBDA.inverse(), R)


def to_split(c):
    cur = jet(ONE, R)
    g = []
    for j in range(M):
        a = [row[j][0] for row in c]
        b = mul([row[j][1] for row in c], inv(BETA))
        a = vector_sum(a, scale(-1, mul(ALPHA, b)))
        g.append((translate(mul(a, cur), -1, H), translate(mul(b, cur), -1, H)))
        cur = mul(cur, inv(Y1))
    rows = []
    for u in (U0, U1):
        for k in range(M):
            v = jet(ZERO, H)
            for a, b in reversed(g):
                v = vector_sum(mul(v, scale(phase(k), Y0)), vector_sum(a, mul(b, u)))
            rows.append(v)
    return rows


def from_split(rows):
    cur0 = jet(ONE, H)
    cur1 = jet(ONE, R)
    out = [[] for _ in range(R)]
    for j in range(M):
        p = []
        for offset in (0, M):
            v = jet(ZERO, H)
            for k in range(M):
                v = vector_sum(v, scale(phase(-j * k) * M_INV, rows[offset + k]))
            p.append(mul(v, cur0))
        b = mul(vector_sum(p[1], scale(-1, p[0])), inv(vector_sum(U1, scale(-1, U0))))
        a = vector_sum(p[0], scale(-1, mul(b, U0)))
        aa = mul(translate(a, 1, R), cur1)
        bb = mul(translate(b, 1, R), cur1)
        aaa = vector_sum(aa, mul(ALPHA, bb))
        bbb = mul(BETA, bb)
        for i in range(R):
            out[i].append((aaa[i], bbb[i]))
        cur0 = mul(cur0, inv(Y0))
        cur1 = mul(cur1, Y1)
    return out


def check():
    for i in range(P):
        v = [int(i == j) * ONE for j in range(P)]
        assert decode(*encode(v)) == v
    rng = Random(1729)
    count = 6
    for _ in range(count):
        def sample():
            return [[Scalar(*(rng.randrange(MOD) for _ in range(M - 1)))
                     for _ in range(P)] for _ in range(R)]

        f, g = sample(), sample()
        sf, a = zip(*(encode(row) for row in f), strict=True)
        sg, b = zip(*(encode(row) for row in g), strict=True)
        sfsg = mul(sf, sg)
        values = [mul(x, y) for x, y in zip(to_split(a), to_split(b), strict=True)]
        product = from_split(values)
        for k in range(R):
            actual = decode(sfsg[k], product[k])
            expected = [sum(f[j][i] * g[k - j][(r - i) % P]
                            for i in range(P) for j in range(k + 1))
                        for r in range(P)]
            assert actual == expected
    print(f"Passed {P} basis inversions and {count * R * P} jet-product coordinates "
          f"modulo {MOD} in the rank-{M - 1} cyclotomic algebra.")


if __name__ == "__main__":
    check()
