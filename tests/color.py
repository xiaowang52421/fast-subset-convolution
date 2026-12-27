"""The exchange layout and a scaled monomial orbit over finite rings.

Polynomial interpolation takes place only in an index field. The data
ring for the orbit calculation is (Z/72)[z]/(z^2).
"""
from itertools import product
from math import gcd
from random import Random

from src.packets import Algebra, irreducible, digits

rng = Random(250727)


def check_layout(p, b):
    H, q = 2, p**b
    assert q >= (H+1)**4
    alg = Algebra(irreducible(p, b))
    el = [digits(i, p, b) for i in range(q)]
    lookup = {e: i for i, e in enumerate(el)}

    def op(a, b, sign):
        return tuple((x+sign*y) % p for x, y in zip(a, b, strict=True))

    def times(a, b):
        return tuple(x % p for x in alg.mul(a, b))

    inverse = {a: next(b for b in el if times(a, b) == alg.one) for a in el[1:]}

    def evaluate(coeffs, point):
        x = alg.zero
        for c in reversed(coeffs):
            x = op(c, times(x, point), 1)
        return x

    def interpolate(points, values):
        coeffs = [alg.zero]*(H+1)
        for i, x in enumerate(points):
            f = [values[i]]
            for j, y in enumerate(points):
                if i == j:
                    continue
                scale = inverse[op(x, y, -1)]
                r = [times(c, scale) for c in f]
                f = [op(u, times(y,v), -1) for u, v in
                     zip([alg.zero]+r, r+[alg.zero], strict=True)]
            coeffs = [op(u, v, 1) for u, v in zip(coeffs, f, strict=True)]
        return coeffs

    count, intermediate_collision = 0, 0
    for _ in range(400):
        colors = rng.sample(range(q), H+1)
        high = [rng.choice(el) for _ in colors]
        poly = interpolate([el[c] for c in colors], high)
        original = [(lookup[y], c) for y, c in zip(high, colors, strict=True)]
        for j in range(1, H+1):
            v = colors.copy()
            for i in range(b):
                # Swap just one radix-p digit in the full color grid.
                d = p**i
                change = (v[j]//d % p - v[0]//d % p)*d
                v[0] += change
                v[j] -= change
                intermediate_collision += len(set(v)) != H+1
            actual = [(lookup[evaluate(poly, el[c])], c) for c in v]
            expected = original.copy()
            expected[0], expected[j] = expected[j], expected[0]
            assert actual == expected
            count += 1
    assert intermediate_collision > 0
    print(f"p={p} q={q}: {count} field-index exchanges; {intermediate_collision} interim collisions")


def units():
    q = 72
    one = (1, 0)

    def mul(x, y):
        a, b = x
        u, v = y
        return a*u % q, (a*v+b*u) % q

    def inv(x):
        a, b = x
        c = pow(a, -1, q)
        return c, -c*c*b % q

    tests = 0
    choices = [x for x in range(q) if gcd(x, q) == 1]
    for H in range(1, 10):
        w = [(rng.choice(choices), rng.randrange(q)) for _ in range(H)]
        diag = [one]
        for value in w:
            diag += [mul(x, value) for x in diag]
        for i, s in product(range(H), range(1 << H)):
            if s & (1 << i) == 0:
                assert mul(diag[s | (1 << i)], inv(diag[s])) == w[i]
                tests += 1
    print(f"Weighted unit edges over dual numbers modulo 72: {tests}")


if __name__ == "__main__":
    check_layout(2, 7)
    check_layout(3, 4)
    units()
