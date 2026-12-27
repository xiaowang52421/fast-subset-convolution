"""Exact clock and row-repair checks. Run from the package root as a module."""
from itertools import combinations, product
from math import comb, gcd
from random import Random
from src.clocks import Clocks
from src.packets import dot

rng = Random(2026122701)


def make_dag(d):
    a = Clocks()
    x, y, z = [a.leaf() for _ in range(3)]
    t = a.add(x, y)
    u, v = a.mul(t, x), a.mul(z, y)
    common = a.add(u, v)
    if d == 2:
        return a
    if d == 3:
        a.add(a.mul(common, t), a.mul(y, common))
    elif d == 4:
        a.add(a.mul(common, common), a.mul(common, v))
    elif d == 5:
        a.add(a.mul(common, a.mul(u, x)), a.mul(a.mul(y, common), v))
    else:
        raise ValueError(d)
    return a


def clocks():
    for d in [2, 3, 4, 5]:
        a = make_dag(d)
        assert a.gates[-1].degree == d
        x = [2, -3, 5]
        v = [rng.randrange(-7, 8) for _ in range(a.size)]
        for modulus in [None, d, d*d]:
            values = a.scalars(x)
            images = a.actions(x, v, modulus)

            def reduced(w):
                return w if modulus is None else [t % modulus for t in w]

            # All modules carry data. No special initial state of a clock.
            for j, gate in enumerate(a.gates):
                w = images[j]
                for _ in range(gate.degree-1):
                    w = a.actions(x, w, modulus)[j]
                assert w == reduced([values[j]*t for t in v])
            # Commutation with every earlier gate, including repeated children.
            j = len(a.gates)-1
            second = a.actions(x, images[j], modulus)
            for i in range(j):
                assert a.actions(x, images[i], modulus)[j] == second[i]
            # Coefficient by coefficient application is linear in the leaves.
            coeff = [a.actions([int(i == j) for j in range(3)], v, modulus)[-1] for i in range(3)]
            assert reduced([dot(t, x) for t in zip(*coeff, strict=True)]) == images[-1]
        print(f"clock degree {d}, {a.size} rows, Z and mod {d},{d*d} passed")


def transpose(a):
    return list(zip(*a, strict=True))


def solve(M, b, q):
    """Leading Vandermonde blocks and transposes have unit pivots."""
    mat = [list(r) + [y] for r, y in zip(M, b, strict=True)]
    for i, row in enumerate(mat):
        c = pow(row[i], -1, q)
        mat[i] = [(v*c) % q for v in row]
        for j, other in enumerate(mat):
            if i != j:
                alpha = other[i]
                mat[j] = [(v-alpha*w) % q for v, w in zip(other, mat[i], strict=True)]
    return [r[-1] for r in mat]


def hermite(p, z, y, q):
    inv = pow(p, -1, q)
    g = (y-inv*y*(pow(y, p, q)-1)) % q
    # Polynomial quotient evaluated without dividing by y-z.
    D = -inv*sum(z**(p-h) * sum(y**(h-1-a)*z**a for a in range(h)) for h in range(1, p+1))
    assert (g-z-(y-z)**2*D) % q == 0
    return g, D % q


def repair(p, q, power, qbase):
    eta = next(a for a in range(2, q) if pow(a, power, q) == 1
               and gcd(pow(a, power//p, q)-1, q) == 1)
    zeta = pow(eta, power//p, q)
    W, s = 7, 3
    nodes = [pow(eta, i, q) for i in range(W)]
    assert all(gcd(a-b, q) == 1 for a, b in combinations(nodes, 2))
    H = [[pow(u, j, q) for u in nodes] for j in range(s)]
    count = 0
    for i in range(p):
        z = pow(zeta, i, q)
        for y in range(q):
            hermite(p, z, y, q)
        for j in range(s+1):
            for J in combinations(range(W), j):
                P = [z]*W
                for r, h in enumerate(J):
                    P[h] = (z+[qbase, 0, rng.randrange(1, q)][r]) % q
                X = [rng.randrange(q) for _ in range(W)]
                PX = [a*x % q for a, x in zip(P, X, strict=True)]
                hE = [(dot(row, PX) - z*dot(row, X)) % q for row in H]
                M = [[row[i] for i in J] for row in H[:j]]
                E = solve(M, hE[:j], q)
                g, D = transpose([hermite(p, z, y, q) for y in P])
                A = solve(transpose(M), [D[i]*e % q for i, e in zip(J, E, strict=True)], q)
                Z = [dot(row, A+[0]*(s-j)) % q for row in transpose(H)]
                for i in range(W):
                    assert (g[i]*X[i]-P[i]*Z[i]+z*Z[i]-z*X[i]) % q == 0
                count += 1
    print(f"Hermite repair radix {p}, Z/{q}, {count} patterns incl. nilpotent errors passed")
    return zeta


def binom_z(u, h):
    return comb(u, h) if u >= 0 else (-1)**h*comb(h-1-u, h)


def predictor(p, zeta, q):
    m = 4
    u, v = (1, 2) if p == 2 else (3, 5)
    D = v-u
    total, inside, misses = 0, 0, 0
    for digits in product(range(p), repeat=m):
        target = pow(zeta, sum(digits), q)
        for beta in product(range(p), repeat=m):
            c = sum((b+r) % p for b, r in zip(beta, digits, strict=True))
            z = [binom_z(-u, h) for h in range(D+1)]
            for b, r in zip(beta, digits, strict=True):
                indicators = [sum(pow(zeta, (b-t+r)*a, q) for a in range(p)) * pow(p, -1, q) % q
                              for t in range(p)]
                assert indicators == [int(t == (b+r) % p) for t in range(p)]
                w = [sum(comb(t, h)*indicators[t] for t in range(p)) for h in range(p)]
                z = [sum(z[h-i]*w[i] for i in range(min(p-1, h)+1)) % q for h in range(D+1)]
            y = (pow(zeta, u-sum(beta), q)*sum(a*(zeta-1)**h for h, a in enumerate(z))) % q
            if u <= c <= v:
                assert y == target
                inside += 1
            misses += y != target
            total += 1
    assert misses > 0
    print(f"predictor radix {p}, {inside}/{total} in window, {misses} actual outside errors")


def run():
    clocks()
    for p, q, power, base in [(2, 17**2, 16, 17), (3, 19**2, 9, 19)]:
        predictor(p, repair(p, q, power, base), q)


if __name__ == "__main__":
    run()
