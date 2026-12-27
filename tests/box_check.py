"""Exact local checks for bounded-box multiplication, Python 3.9+.

Check the lifted-node interpolation selector and a negative control.
Independently check idempotent splitting and the linear-factor inverse.
No numerical approximations or external dependencies are used.
"""

from itertools import product
from math import factorial
from random import Random


def check_box(m, r, radical, rng):
    """Compute in (Z/m)[z,tau]/(z^2 + r*z + 1, tau^7)."""
    length = 7
    zero = ((0, 0),) * length

    def monomial(a, b=0, degree=0):
        return zero[:degree] + ((a % m, b % m),) + zero[degree + 1:]

    one = monomial(1)
    zeta = monomial(0, 1)

    def add(*xs):
        return tuple(
            (sum(a for a, b in pairs) % m, sum(b for a, b in pairs) % m)
            for pairs in zip(*xs)
        )

    def neg(x):
        return tuple((-a % m, -b % m) for a, b in x)

    def mul(x, y):
        base = [0] * length
        extension = [0] * length
        for k, (a, b) in enumerate(x):
            if a == b == 0:
                continue
            for j, (c, d) in enumerate(y[:length - k]):
                base[j + k] += a * c - b * d
                extension[j + k] += a * d + b * c - r * b * d
        return tuple((a % m, b % m) for a, b in zip(base, extension))

    def inv(x):
        a, b = x[0]
        u = pow(a * a - r * a * b + b * b, -1, m)
        y = monomial(u * (a - r * b), -u * b)
        for _ in range(3):
            y = mul(y, add(monomial(2), neg(mul(y, x))))
        assert mul(x, y) == one
        return y

    def power(x, exponent):
        result = one
        for _ in range(exponent):
            result = mul(result, x)
        return result

    def combine(xs, ys):
        result = [zero] * (len(xs) + len(ys) - 1)
        for i, x in enumerate(xs):
            for j, y in enumerate(ys):
                result[i + j] = add(result[i + j], mul(x, y))
        return result

    def evaluate(xs, x):
        y = zero
        for c in reversed(xs):
            y = add(c, mul(x, y))
        return y

    def local(c):
        d = len(c)
        nodes = [power(zeta, j) for j in range(d)]
        q = [one]
        for x in nodes:
            q = combine(q, [neg(x), one])
        for j in range(d):
            q[j] = add(q[j], monomial(c[j], degree=d - j))
        derivative = [mul(monomial(j), q[j]) for j in range(1, d + 1)]

        # Three Newton steps lift the roots through precision eight.
        lifted = []
        for x in nodes:
            for _ in range(3):
                correction = mul(evaluate(q, x), inv(evaluate(derivative, x)))
                x = add(x, neg(correction))
            assert evaluate(q, x) == zero
            lifted.append(x)

        lagrange = []
        for i, x in enumerate(lifted):
            basis = [one]
            for j, y in enumerate(lifted):
                if i != j:
                    basis = combine(basis, [neg(y), one])
            scale = inv(evaluate(basis, x))
            lagrange.append([mul(v, scale) for v in basis])

        interpolation = []
        direct = []
        for e in range(2 * d - 1):
            interpolation.append([
                add(*(mul(power(x, e), w[k]) for x, w in zip(lifted, lagrange)))
                for k in range(d)
            ])
            if e < d:
                direct.append([int(k == e) for k in range(d)])
            else:
                direct.append([
                    -sum(c[j] * direct[e - d + j][k] for j in range(d)) % m
                    for k in range(d)
                ])
        return interpolation, direct

    checks = misses = 0
    dims = (2, 3, 2)
    for _ in range(12):
        tables = [
            local([radical * rng.randrange(m // radical) for _ in range(d)])
            for d in dims
        ]
        for es in product(*(range(2 * d - 1) for d in dims)):
            for ks in product(*(range(d) for d in dims)):
                series, target = one, 1
                for (interp, direct), e, k in zip(tables, es, ks):
                    series = mul(series, interp[e][k])
                    target = target * direct[e][k] % m
                gap = sum(es) - sum(ks)
                observed = series[gap] if 0 <= gap < length else (0, 0)
                assert observed == (target, 0)
                misses += (series[0] if gap == 0 else (0, 0)) != (target, 0)
                checks += 1
    return checks, misses


def check_splitting():
    """Test all patterns on triples over Z/216 and a class of two roots."""
    m = 216
    exponent = factorial(m)
    inverse = [pow(u, exponent - 1, m) for u in range(m)]
    flag = [pow(u, exponent, m) for u in range(m)]
    for u, e in enumerate(flag):
        assert e * e % m == e
        assert (1 - e) * pow(u, exponent, m) % m == 0
        assert e * u * inverse[u] % m == e

    triples = nonzero_classes = 0
    for x, y, z in product(range(12), repeat=3):
        selectors = [flag[u % m] for u in (x - y, x - z, y - z)]
        total = 0
        for bits in product([0, 1], repeat=3):
            w = 1
            for e, b in zip(selectors, bits):
                w = w * (e if b else 1 - e) % m
            if sum(bits) == 1:
                assert w == 0
            total += w
        assert total % m == 1

        # On the branch with x,y together and z outside, reduce
        # (X-z) * (-(X+z-x-y)/P(z)) modulo P(X)=(X-x)(X-y).
        w = (1 - selectors[0]) * selectors[1] * selectors[2] % m
        scale = w * inverse[(z - x) * (z - y) % m] % m
        a, b = scale * (x + y - z), -scale
        assert (a - z * b + b * (x + y)) % m == 0
        assert (-z * a - b * x * y) % m == w
        nonzero_classes += w != 0
        triples += 1
    assert nonzero_classes > 0
    return m, triples, nonzero_classes


def check_crt():
    """Compare ordered CRT operations with a monic cubic recurrence."""
    m = 216
    exponent = factorial(m)
    flags = [pow(u, exponent, m) for u in range(m)]
    inverses = [pow(u, exponent - 1, m) % m for u in range(m)]

    def product_poly(x, y):
        out = [0] * (len(x) + len(y) - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                out[i + j] = (out[i + j] + a * b) % m
        return out

    def divide(x, monic):
        rem = x + [0] * max(0, len(monic) - 1 - len(x))
        quotient = [0] * (len(rem) - len(monic) + 1)
        for k in reversed(range(len(quotient))):
            quotient[k] = rem.pop()
            for j, a in enumerate(monic[:-1]):
                rem[k + j] = (rem[k + j] - quotient[k] * a) % m
        return quotient, rem

    def shift(poly, offset):
        out = [poly[-1]]
        for a in reversed(poly[:-1]):
            out = product_poly(out, [offset, 1])
            out[0] = (out[0] + a) % m
        return out

    def relation(indices):
        out = [1]
        for j in indices:
            out = product_poly(out, [-roots[j], 1])
        return out

    patterns = {
        (0, 0, 0): ((0, 1, 2),),
        (0, 1, 1): ((0, 1), (2,)),
        (1, 0, 1): ((0, 2), (1,)),
        (1, 1, 0): ((0,), (1, 2)),
        (1, 1, 1): ((0,), (1,), (2,)),
    }
    checks = 0
    for roots in product(range(12), repeat=3):
        x, y, z = roots
        selectors = [flags[u % m] for u in (x - y, x - z, y - z)]
        full = relation(range(3))
        result = [[0] * 3 for _ in range(5)]
        for bits, classes in patterns.items():
            w = 1
            for e, b in zip(selectors, bits):
                w = w * (e if b else 1 - e) % m
            for indices in classes:
                factor = relation(indices)
                projector = [w]
                for j, r in enumerate(roots):
                    if j not in indices:
                        linear = [-r, 1]
                        q, rem = divide(factor, linear)
                        inv = [-a * inverses[rem[0]] % m for a in q]
                        projector = product_poly(projector, product_poly(linear, inv))
                a = roots[indices[0]]
                translated = shift(factor, a)
                for k in range(5):
                    power = [0] * k + [1]
                    local = divide(shift(power, a), translated)[1]
                    lifted = product_poly(shift(local, -a), projector)
                    term = divide(lifted, full)[1]
                    for j, c in enumerate(term):
                        result[k][j] = (result[k][j] + c) % m
        for k, coefficients in enumerate(result):
            assert coefficients == divide([0] * k + [1], full)[1]
            checks += 1
    return checks


def main():
    rng = Random(271227)
    results = [check_box(*args, rng) for args in ((8, 1, 2), (27, 0, 3))]
    checked, missed = map(sum, zip(*results))
    assert (checked, missed) == (12960, 1258)
    print(f"{checked} selected coefficients, {missed} negative-control failures")
    differences, triples, classes = check_splitting()
    print(f"{differences} differences, {triples} triples, {classes} nonzero inverse branches")
    print(f"{check_crt()} cubic reductions with all idempotent patterns")


if __name__ == "__main__":
    main()
