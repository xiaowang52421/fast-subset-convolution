"""Finite checks for Appendix G. Ordinary integer arithmetic with modular reduction.

The lifted-root test uses small primes exceeding the axis lengths, so distinct
residues already give a separating grid. The separate CRT test starts after
splitting and works with zero divisors in the same ring as the scalar inputs.
"""
from itertools import combinations, product
from math import factorial, prod
from random import Random


def mul(a, b, m, limit):
    z = [0]*limit
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(b), limit-i)):
                z[i+j] += x*b[j]
    return [x % m for x in z]


def points_poly(roots, m):
    z = [1]
    for x in roots:
        z = mul(z, [-x, 1], m, len(z)+1)
    return z


def rem(f, q, m):
    z = f + [0]*max(0, len(q)-1-len(f))
    while len(z) >= len(q):
        v = z.pop()
        base = len(z)-len(q)+1
        for j, c in enumerate(q[:-1]):
            z[base+j] = (z[base+j]-v*c) % m
    return z


def eval_poly(f, x, m):
    v = 0
    for y in reversed(f):
        v = (v*x+y) % m
    return v


def scalar(a, v, m):
    return [v*x % m for x in a]


def add(a, b, m):
    return [(x+y) % m for x, y in zip(a, b, strict=True)]


def series_eval(polynomial, t, m):
    v = [0]*len(t)
    for x in reversed(polynomial):
        v = add(mul(v, t, m, len(t)), x, m)
    return v


def product_series(a, b, m):
    n = len(a[0])
    z = [[0]*n for _ in range(len(a)+len(b)-1)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i+j] = add(z[i+j], mul(x, y, m, n), m)
    return z


def lift_axis(c, m, order):
    d = len(c)
    one = [1]+[0]*(order-1)
    aux = points_poly(range(d), m)
    polynomial = [scalar(one, u, m) for u in aux]
    for i, u in enumerate(c):
        if d-i < order:
            polynomial[i][d-i] = u
    roots = []
    for i in range(d):
        t = scalar(one, i, m)
        deriv = prod(i-j for j in range(d) if j != i)
        inv = pow(deriv, -1, m)
        for l in range(1, order):
            t[l] = -series_eval(polynomial, t, m)[l]*inv % m
        assert series_eval(polynomial, t, m) == [0]*order
        roots.append(t)

    interp = []
    for i, r in enumerate(roots):
        z = [one]
        for j, s in enumerate(roots):
            if i != j:
                z = product_series(z, [scalar(s, -1, m), one], m)
        den = series_eval(z, r, m)
        inv = [pow(den[0], -1, m)] + [0]*(order-1)
        for k in range(1, order):
            inv[k] = -inv[0]*mul(inv, den, m, order)[k] % m
        assert mul(den, inv, m, order) == one
        interp.append([mul(row, inv, m, order) for row in z])
    # Interpolate every monomial that can occur in a product.
    tables = []
    for i in range(2*d-1):
        values = [series_eval([[0]*order]*i+[one], t, m) for t in roots]
        answer = [[0]*order for _ in range(d)]
        for v, lagrange in zip(values, interp, strict=True):
            for j in range(d):
                answer[j] = add(answer[j], mul(lagrange[j], v, m, order), m)
        tables.append(answer)
    return tables


def deformation():
    rng = Random(921324)
    count = failures = 0
    for p, h in [(3, 2), (3, 4), (5, 2), (5, 3), (7, 2)]:
        m = p**h
        for dims in [(2, 2), (2, 3), (3, 3), (2, 2, 3), (min(4, p), 2)]:
            order = max(dims)*(h-1)+1
            relations = [[p*rng.randrange(1, p**(h-1)) for _ in range(d)] for d in dims]
            lifted = [lift_axis(c, m, order) for c in relations]
            for exps in product(*(range(2*d-1) for d in dims)):
                exact = [rem([0]*r+[1], c+[1], m)
                         for r, c in zip(exps, relations, strict=True)]
                for output in product(*(range(d) for d in dims)):
                    drop = sum(exps)-sum(output)
                    v = [1]+[0]*(order-1)
                    for i, r in enumerate(exps):
                        v = mul(v, lifted[i][r][output[i]], m, order)
                    want = prod(row[j] for row, j in zip(exact, output, strict=True)) % m
                    assert (v[drop] if 0 <= drop < order else 0) == want
                    failures += int(v[0] != want)
                    count += 1
    assert failures > 0
    print(f"Lifted Vandermonde grids: {count} coefficients, {failures} errors at order zero alone")


def crt_split():
    rng = Random(3141592)
    total = zero_parts = several = 0
    for m in (4, 6, 8, 9, 12, 30, 72):
        E = factorial(m)
        for d in (2, 3, 4):
            pairs = list(combinations(range(d), 2))
            for roots in [list(range(d)), [1]*d, [0, 2, 3, 6][:d],
                          [rng.randrange(m) for _ in range(d)]]:
                q = points_poly(roots, m)
                tests = [pow(roots[i]-roots[j], E, m) for i, j in pairs]
                assert all(x*x % m == x for x in tests)
                branches = []
                for flags in product((0, 1), repeat=len(pairs)):
                    e = prod(x if bit else 1-x for x, bit in zip(tests, flags, strict=True)) % m
                    unit = dict(zip(pairs, flags, strict=True))
                    same = [frozenset(j for j in range(d) if i == j or
                            not unit[min(i, j), max(i, j)]) for i in range(d)]
                    if any(u != v and not u.isdisjoint(v) for u in same for v in same):
                        assert e == 0
                        continue
                    zero_parts += int(e == 0)
                    groups = set(same)
                    terms = []
                    for group in groups:
                        representative = roots[min(group)]
                        c = points_poly([roots[i]-representative for i in group], m)
                        assert all(e*pow(x, E, m) % m == 0 for x in c[:-1])
                        g = points_poly([roots[i] for i in group], m)
                        proj = [1]
                        for j, x in enumerate(roots):
                            if j in group:
                                continue
                            # (g(X)-g(x))/(X-x), by synthetic division.
                            div = [0]*(len(g)-1)
                            div[-1] = 1
                            for k in range(len(div)-2, -1, -1):
                                div[k] = (g[k+1]+x*div[k+1]) % m
                            unit_inverse = pow(eval_poly(g, x, m), E-1, m)
                            term = mul([-x, 1], scalar(div, -unit_inverse, m), m, d+1)
                            proj = rem(mul(proj, term, m, 2*d), q, m)
                        terms.append((g, proj))
                    branches.append((e, terms))
                assert sum(e for e, _ in branches) % m == 1
                several += int(sum(e != 0 for e, _ in branches) > 1)
                for degree in range(2*d-1):
                    monomial = [0]*degree+[1]
                    value = [0]*d
                    for e, terms in branches:
                        for g, projection in terms:
                            part = mul(projection, rem(monomial, g, m), m, 2*d)
                            value = add(value, scalar(rem(part, q, m), e, m), m)
                    assert value == rem(monomial, q, m)
                    total += d
    assert several > 0 and zero_parts > 0
    print(f"Idempotent CRT: {total} coefficients, {several} multi-component cases, "
          f"{zero_parts} zero branches processed")


if __name__ == "__main__":
    deformation()
    crt_split()
