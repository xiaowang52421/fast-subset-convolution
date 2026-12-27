"""Check overlap weights, arbitrary central quadratics and the XOR specialization."""
from dataclasses import dataclass
from random import Random

from src.overlap import weighted_union, xor_convolution, shift
from tests.finite import Element, MODULI


@dataclass(frozen=True)
class RootElement:
    """u + v*t modulo q, where t^2 = a*t + b."""
    q: int
    a: int
    b: int
    u: int
    v: int

    def pair(self, u, v):
        return RootElement(self.q, self.a, self.b, u % self.q, v % self.q)

    def parts(self, other):
        if isinstance(other, int):
            return other, 0
        assert (self.q, self.a, self.b) == (other.q, other.a, other.b)
        return other.u, other.v

    def __add__(self, other):
        x, y = self.parts(other)
        return self.pair(self.u+x, self.v+y)

    __radd__ = __add__

    def __neg__(self):
        return self.pair(-self.u, -self.v)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        x, y = self.parts(other)
        return self.pair(self.u*x+self.b*self.v*y,
                         self.u*y+self.v*x+self.a*self.v*y)

    __rmul__ = __mul__


def direct_quadratic(f, g, a, b, q):
    out = [0]*len(f)
    for A, u in enumerate(f):
        for B, v in enumerate(g):
            common = A & B
            J = common
            while True:
                out[(A ^ B) | J] += u*v*a**J.bit_count()*b**(common ^ J).bit_count()
                if J == 0:
                    break
                J = (J-1) & common
    return [x % q for x in out]


def quadratics(rng):
    total = 0
    for q in MODULI:
        for n in range(6):
            for a, b in [(0, 0), (0, 1), (1, 1), (2, 0), (rng.randrange(q), rng.randrange(q))]:
                t = RootElement(q, a, b, 0, 1)
                f, g = [[rng.randrange(q) for _ in range(1 << n)] for _ in range(2)]
                weights = [t.pair(1, 0)]
                for _ in range(n):
                    weights.append(weights[-1]*(a-2*t))
                y = weighted_union(shift(f, t), shift(g, t), weights)
                result = shift(y, -t)
                expected = direct_quadratic(f, g, a, b, q)
                assert result == [t.pair(x, 0) for x in expected]
                total += len(result)
    print(f"Quadratics: {total} constant components, all root components zero")


def check_weighted(rng):
    count = wrong = 0
    for q in MODULI:
        for kind in ("Jet", "UT"):
            for n in range(7):
                size = 1 << n
                def draw(length):
                    return [Element(q, kind, *(rng.randrange(q) for _ in range(3)))
                            for _ in range(length)]
                f, g, w = draw(size), draw(size), draw(n+1)
                h = [0]*size
                h_left = [0]*size
                x = [0]*size
                for A, u in enumerate(f):
                    for B, v in enumerate(g):
                        k = (A & B).bit_count()
                        h[A | B] += u*v*w[k]
                        h_left[A | B] += w[k]*u*v
                        x[A ^ B] += u*v
                assert weighted_union(f, g, w) == h
                assert xor_convolution(f, g) == x
                bad = sum(s != z for s, z in zip(h, h_left, strict=True))
                if kind == "Jet":
                    assert bad == 0
                wrong += bad
                count += size
    assert wrong > 0
    print(f"Right weights and XOR: {count} entries each, {wrong} errors for left weights")


if __name__ == "__main__":
    rng = Random(202612271701)
    check_weighted(rng)
    quadratics(rng)
