"""Exact checks for the one-sided route in Appendix A.

The sparse calculation acts on basis vectors including private tags and
auxiliary slots. It checks the middle map at one digit. The map acts
columnwise and the length threshold in the paper is a cost assumption.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, prod
from random import Random

import numpy as np

rng = Random(20261227)


def weight_checks():
    count = 0
    for p in (2, 3):
        for t in (2, 8, 32, 128):
            L = p * t
            roots = [h for h in range(1, L + 1) if h % p != 1]
            denominator = prod(roots)
            values = [Fraction(prod(r-i for r in roots), denominator) for i in range(L + 1)]
            coeff = []
            for k in range(len(roots) + 1):
                coeff.append(values[L-k] - sum(comb(k, j)*c for j, c in enumerate(coeff)))
            for c in coeff + values:
                if p == 2:
                    assert c.denominator.bit_count() == 1
                else:
                    assert c.denominator % 2 == 1
            for i, value in enumerate(values):
                assert not value or i == 0 or i % p == 1
                charged = sum(c*comb(L-i, j) for j, c in enumerate(coeff))
                assert charged - (value if i % p == 1 else 0) == int(i == 0)
                count += 1
    # t=4 would break the odd-denominator assertion.
    roots = [x for x in range(1, 13) if x % 3 != 1]
    assert any(Fraction(prod(j-i for j in roots), prod(roots)).denominator % 2 == 0
               for i in range(13))
    print(f"Distance weights and triangular expansion: {count} values; t=4 negative control detected")


def matrix(word, p):
    """Use the displayed G_i, with the lowest letter acting first."""
    d = 1 + 4 * len(word)
    eye = np.eye(d, dtype=np.int64)
    M, inv = eye.copy(), eye.copy()
    e, chi = eye[0].copy(), eye[0].copy()
    for i, a in enumerate(word):
        u = eye[1+4*i+a]
        row = u - eye[1+4*i:5+4*i].sum(axis=0)
        A, B = np.outer(u, eye[0]), np.outer(eye[0], row)
        M = (eye + A) @ (eye - B) @ M % p
        inv = inv @ (eye + B) @ (eye - A) % p
        e += u
        chi += row
    np.testing.assert_array_equal(M @ inv % p, eye)
    np.testing.assert_array_equal(M[:, 0], e % p)
    np.testing.assert_array_equal(inv[0], chi % p)
    return M, inv


def plus(x, y, multiplier=1):
    out = defaultdict(int, x)
    for key, value in y.items():
        out[key] += multiplier * value
    return {key: v for key, v in out.items() if v}


def replace(t, i, a):
    return t[:i] + (a,) + t[i+1:]


def tagged_word(roles, single):
    """Balanced three-state bracket, evaluated without a matching-index shortcut."""
    if len(roles) == 1:
        return lambda data, a, b: single(data, a, b, roles[0])
    h = len(roles) // 2
    left = tagged_word(roles[:h], single)
    right = tagged_word(roles[h:], single)

    def run(data, a, b):
        mid = 3 - a - b
        return plus(right(left(data, mid, b), a, mid),
                    left(right(data, a, mid), mid, b), -1)
    return run


def rectangle(p):
    # All p+1 positions differ. Each side has four words. The final word
    # of the query grid is intentionally unused by the three queries.
    L, H = p + 1, 3
    source = tuple(product(*[(0, 1) if i < 2 else (0,) for i in range(L)]))
    target = tuple(product(*[(2, 3) if i < 2 else (2,) for i in range(L)]))
    code = source[:H]
    mat = {word: matrix(word, p) for word in (*source, *target)}
    for v in mat:
        for w in mat:
            dist = sum(x != y for x, y in zip(v, w, strict=True))
            assert (mat[w][1] @ mat[v][0])[0, 0] % p == (1 - dist) % p

    def first(data, a, b, i):
        out = defaultdict(int)
        for (tags, w, x, c, U, V), value in data.items():
            h = 4*i + w[i]
            for j in range(H):
                if tags[j] == b:
                    new_x = (x[j] + sum(U[4*i:4*i+4]) - U[h]) % p
                    new_U = replace(U, h, (U[h] + new_x) % p)
                    out[replace(tags,j,a), replace(w,i,code[j][i]),
                        replace(x,j,new_x), c, new_U, V] += value
        return out

    def last(data, a, b, i):
        out = defaultdict(int)
        for (tags, w, x, c, U, V), value in data.items():
            for j in range(H):
                if tags[j] != b or w[i] != code[j][i]:
                    continue
                for letter in ((2,3) if i < 2 else (2,)):
                    h = 4*i + letter
                    new_x = (x[j] + V[h]) % p
                    new_V = list(V)
                    for r in range(4*i, 4*i+4):
                        if h != r:
                            new_V[r] = (V[r] + new_x) % p
                    out[replace(tags,j,a), replace(w,i,letter),
                        replace(x,j,new_x), c, U, tuple(new_V)] += value
        return out

    forward = tagged_word(tuple(range(L)), first)
    reverse = tagged_word(tuple(reversed(range(L))), last)
    count, bad = 0, 0
    for tags, v in product(product(range(3), repeat=H), source):
        x = tuple(rng.randrange(p) for _ in range(H))
        c = rng.randrange(p)
        U, V = (tuple(rng.randrange(p) for _ in range(4*L)) for _ in range(2))
        data = {(tags, v, x, c, U, V): 1}
        before = forward(data, 2, 1)
        cross = {}
        for (states, w, q, old, P, A), value in before.items():
            j = code.index(w)
            cross[states, w, replace(q, j, old), q[j], P, A] = value
        observed = reverse(cross, 0, 2)
        expected = defaultdict(int)
        for j in range(H):
            if tags[j] != 1:
                continue
            mv = mat[v][0] @ (x[j], *U) % p
            for w in target:
                nw = mat[w][0].T @ (c, *V) % p
                expected[replace(tags,j,0), w, replace(x,j,int(nw[0])),
                         int(mv[0]), tuple(mv[1:]), tuple(nw[1:])] += 1
        assert observed == dict(expected)
        count += 1
        bad += reverse(before, 0, 2) != observed
    assert bad > 0
    print(f"p={p} full bracket and exchange: {count} basis inputs; omitted exchange broke {bad}")


def long_letters():
    """Check the representative basis, inverse, and the zero-X special case."""
    count = 0
    for p, H in product((2, 3), range(1, 6)):
        f = 2*H+2
        for zero in (False, True):
            for _ in range(45):
                basis = np.eye(f, dtype=np.int64)
                for _ in range(5*f):
                    i, j = rng.sample(range(f), 2)
                    basis[:, i] = (basis[:, i] + basis[:, j]*rng.randrange(1,p)) % p
                X = np.zeros(f, dtype=np.int64) if zero else basis[:, H]
                C = [0 if zero else rng.randrange(p) for _ in range(H)]
                y = np.array([rng.randrange(p) for _ in range(f)])
                R = basis @ y % p
                for j in range(H):
                    x = (basis[:, j]+C[j]*X) % p
                    for gamma, lam in product(range(1,p), range(p)):
                        new_x, new_R = (x + X) % p, (R + gamma*x + lam*X) % p
                        z = y.copy()
                        z[j] += gamma
                        if not zero:
                            z[H] += gamma*C[j]+lam
                        assert np.array_equal(basis @ z % p, new_R)
                        assert np.array_equal((new_x-X) % p, x)
                        assert np.array_equal((new_R-gamma*new_x-(lam-gamma)*X) % p, R)
                        count += 1
    print(f"Long-symbol letters and inverses: {count} checks")


if __name__ == "__main__":
    weight_checks()
    long_letters()
    rectangle(2)
    rectangle(3)
