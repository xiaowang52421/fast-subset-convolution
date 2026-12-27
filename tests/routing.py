"""Independent small checks of the two kinds of rectangles and Fourier phases."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random
from src.packets import dot

rng = Random(741249)


def rank(rows, p):
    basis = {}
    for row in rows:
        v = [x % p for x in row]
        for j in range(len(v)):
            x = v[j]
            if not x:
                continue
            if j not in basis:
                u = pow(x, -1, p)
                basis[j] = [a*u % p for a in v]
                break
            v = [(a-x*b) % p for a, b in zip(v, basis[j], strict=True)]
    return len(basis)


def localized(c, p):
    d = c.denominator
    while d % p == 0:
        d //= p
    return d == 1


def polynomial(p, L):
    t = L//p
    v = [prod((Fraction(h*p-i, h*p) for h in range(1, t+1)), start=Fraction(1))
         for i in range(L+1)]
    a = []
    for j in range(t+1):
        a.append(v[L-j] - sum(comb(j, k)*x for k, x in enumerate(a)))
    assert all(localized(x, p) for x in a+v)
    for i, c in enumerate(v):
        assert c == sum(x*comb(L-i, j) for j, x in enumerate(a))
        if i % p == 0:
            assert c == int(i == 0)
    return v, a


def tags(a, b, sender):
    # Equal letters, or a shared high prefix and the oriented first differing bit.
    yield 0, a, 0
    for j in range(b):
        yield j+1, a >> (j+1), ((a >> j) & 1) ^ int(not sender)


def rectangles(p, L, b):
    q = 1 << b
    labels = list(product(range(q), repeat=L))
    V = len(labels)
    gamma = [[(1-sum(x != y for x, y in zip(v, w, strict=True))**(p-1)) % p
              for w in labels] for v in labels]
    assert rank(gamma, p) <= (1+L*q)**(p-1)
    val, a = polynomial(p, L)
    total = [[Fraction(0)]*V for _ in labels]
    charged = 0
    for j, c in enumerate(a):
        for J in combinations(range(L), j):
            blocks = defaultdict(list)
            for i, word in enumerate(labels):
                blocks[tuple(word[h] for h in J)].append(i)
            charged += len(blocks)
            for block in blocks.values():
                for i, k in product(block, repeat=2):
                    total[i][k] += c
    assert charged <= (1 << L) * q**(L//p)
    rows = [defaultdict(list), defaultdict(list)]
    for r in range(2):
        for i, word in enumerate(labels):
            for desc in product(*(tags(x, b, r == 0) for x in word)):
                distance = sum(t != 0 for t, _, _ in desc)
                if distance % p:
                    rows[r][desc].append(i)
    assert rows[0].keys() == rows[1].keys()
    incidences = [[0]*V for _ in range(2)]
    for key, senders in rows[0].items():
        recipients = rows[1][key]
        distance = sum(t != 0 for t, _, _ in key)
        for r, side in enumerate((senders, recipients)):
            for i in side:
                incidences[r][i] += 1
        for i, j in product(senders, recipients):
            assert gamma[i][j] == 0
            total[i][j] -= val[distance]
    assert all(max(u) <= (1+b)**L for u in incidences)
    assert all(total[i][j] == int(i == j) for i, j in product(range(V), repeat=2))
    print(f"p={p}, {V} labels, {charged} charged, {len(rows[0])} free rectangles, I verified")


def span(basis, p):
    return [tuple(sum(a*x for a, x in zip(row, c, strict=True)) % p
                  for row in zip(*basis, strict=True))
            for c in product(range(p), repeat=len(basis))]


def complement(whole, e, fixed, p):
    other = [e]
    for x in whole:
        if dot(x, e) % p == 0 and rank(fixed+other+[x], p) > len(fixed)+len(other):
            other.append(x)
    assert len(fixed)+len(other) == len(e)
    return other


def vsum(x, y, p):
    return tuple((a+b) % p for a, b in zip(x, y, strict=True))


def restriction(z, basis, p):
    return tuple(dot(z, x) % p for x in basis)


def endpoints(p):
    # The radical is explicitly nonzero. Standard dot product, d=p+2.
    d = p+2
    whole = list(product(range(p), repeat=d))
    v = (1, 0) + (0,)*p
    w = (0, 1) + (0,)*p
    u = (0, 1) + (1,)*p
    H = [w, u]
    assert all(dot(x, x) % p == 1 for x in [v, w, u])
    assert rank([[dot(x, y) for x in H] for y in H], p) == 1
    K = []
    for x in whole:
        if not any(restriction(x, H, p)) and rank(K+[x], p) > len(K):
            K.append(x)
    assert len(K) == d-2 and rank(H+K, p) < d
    Cv = complement(whole, v, H, p)
    for dest in H:
        Aw = complement(whole, dest, K, p)
        P, A, U, V = [span(b, p) for b in [Cv, Aw, H, K]]
        assert len({restriction(x, K, p) for x in P}) == len(P) == len(V)
        assert len({restriction(x, H, p) for x in A}) == len(A) == len(U)
        for _ in range(5000):
            x0, y0, s0, t0, xh, yh, sk, tk = [rng.choice(b) for b in [P, P, A, A, U, U, V, V]]
            x, y = vsum(x0, xh, p), vsum(y0, yh, p)
            s, t = vsum(s0, sk, p), vsum(t0, tk, p)
            left = dot(xh, t0)+dot(yh, s0)
            middle = dot(x0, t0)+dot(y0, s0)
            right = dot(sk, y0)+dot(tk, x0)
            diagonal = -dot(x, y)-dot(s, t)
            for a in range(1, p):
                raw = sum((i-j)*(r-z) for i, j, r, z in zip(x, s, t, y, strict=True))
                assert (raw-left-middle-right-diagonal)*pow(a, -1, p) % p == 0
            # The divided diagonal is independent of the distinguished digit.
            for X, Y, shiftX, shiftY, e in [(x, y, xh, yh, v), (s, t, sk, tk, dest)]:
                assert dot(shiftX, e) % p == dot(shiftY, e) % p == 0
                i, j = dot(X, e) % p, dot(Y, e) % p
                auxX = [a-i*c for a, c in zip(X, e, strict=True)]
                auxY = [b-j*c for b, c in zip(Y, e, strict=True)]
                assert (dot(X, Y) - dot(auxX, auxY) - i*j) % p == 0
    print(f"p={p}: degenerate H in dimension {d}, two destinations, 10000 transfers passed")


def kernel(p):
    """Compare exponents in Z[Z]/Phi_p with the two-digit spectral sum."""
    for x, y, s, t in product(range(p), repeat=4):
        for a in range(1, p):
            counts = [0]*p
            for X, Y in product(range(p), repeat=2):
                counts[((x-s)*X+(y-t)*Y+a*X*Y) % p] += 1
            counts[((x-s)*(t-y)*pow(a, -1, p)) % p] -= p
            assert len(set(counts)) == 1
    print(f"p={p}: all digit pairs and powers, exact Fourier kernel verified")


def run():
    for p in [2, 3]:
        for L in range(p, 81):
            polynomial(p, L)
        rectangles(p, 4, 1)
        rectangles(p, 3, 2)
        kernel(p)
        endpoints(p)


if __name__ == "__main__":
    run()
