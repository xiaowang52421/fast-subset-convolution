"""Finite-field checks for axes_review.md and singular_axes.md. No dependencies."""

from itertools import combinations, product
from math import comb, prod
from random import Random


def rank(matrix, p):
    a = [row[:] for row in matrix]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j] % p), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        inv = pow(a[r][j], -1, p)
        for i in range(r + 1, len(a)):
            c = a[i][j] * inv % p
            if c:
                a[i] = [(v - c * w) % p for v, w in zip(a[i], a[r])]
        r += 1
    return r


def koszul_check(b, p):
    """Test the full exterior flattening and the contribution of a single term."""
    h = 2 * b - 1
    src = list(combinations(range(h), b - 1))
    dst = list(combinations(range(h), b))
    # At b=2 over F_2 use the extra point of the projective line.
    v = [[pow(i, j, p) for j in range(b)] for i in range(h)]
    if (b, p) == (2, 2):
        v[2] = [0, 1]
    assert all(rank([v[i] for i in s], p) == b for s in dst)
    n = b * len(src)
    a = [[0] * n for _ in range(n)]
    one = [[0] * len(src) for _ in dst]
    for row, subset in enumerate(dst):
        for j, i in enumerate(subset):
            col = src.index(subset[:j] + subset[j + 1 :])
            sign = (-1) ** j
            one[row][col] = sign * (i + 1)
            for x, y in product(range(b), repeat=2):
                a[b * row + x][b * col + y] = sign * v[i][x] * v[i][y]
    assert rank(a, p) == n
    assert rank(one, p) == comb(h - 1, b - 1)
    # All directions equal is a deliberately degenerate choice.
    assert rank([[1] * b for _ in range(b)], p) == 1 < b


def scratch_check(b, m, s, p):
    """Run the exact-width construction on a singular matrix and all basis inputs."""
    rng = Random(97 * b + m + s)
    a = [[rng.randrange(p) for _ in range(b)] for _ in range(b)]
    a[-1] = a[0][:]
    a[0][-1] = a[-1][-1] = 0  # Last diagonal multiplier can itself vanish.
    d = b * m
    g = s // (b - 1)
    for t in range(d):
        cells = [int(j == t) for j in range(d + s)]
        scratch = list(range(d, d + s))
        readout = []
        layers = 0
        for low in range(0, m, g):
            used = []
            for j in range(low, min(m, low + g)):
                base = b * j
                for k in range(b - 1):
                    dst = scratch.pop()
                    assert cells[dst] == 0
                    cells[dst] += sum(a[k][l] * cells[base + l] for l in range(b))
                    cells[dst] %= p
                    readout.append(dst)
                used.extend(range(base, base + b - 1))
            layers += 1
            for j in range(low, min(m, low + g)):
                base = b * j
                dst = base + b - 1
                cells[dst] = cells[dst] * a[-1][-1] % p
                cells[dst] += sum(a[-1][l] * cells[base + l] for l in range(b - 1))
                cells[dst] %= p
                out_pos = b * (j + 1) - 1
                readout.insert(out_pos, dst)
            if low + g < m:
                layers += 1
                for i in used:
                    cells[i] = 0
                scratch.extend(used)
        assert len(set(readout)) == d
        assert layers == 2 * ((m + g - 1) // g) - 1
        assert [cells[i] for i in readout] == [
            a[i % b][t % b] if i // b == t // b else 0 for i in range(d)
        ]


def ordinary_mul(f, g, p):
    h = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            h[i + j] = (h[i + j] + x * y) % p
    return h


def power_residue(k, relation, p):
    """Coefficients of X^k modulo an arbitrary monic polynomial."""
    b = len(relation) - 1
    v = [0] * max(k + 1, b)
    v[k] = 1
    for i in reversed(range(b, len(v))):
        for j in range(b):
            v[i - b + j] = (v[i - b + j] - v[i] * relation[j]) % p
    return v[:b]


def jets_check(relations, p):
    """Compare lifting and the differential recurrence with direct multiplication."""
    sizes = [len(poly) - 1 for poly in relations]
    D = sum(sizes) - len(sizes)
    coords = list(product(*(range(b) for b in sizes)))
    rng = Random(p + 1009 * D)
    zero = [0] * (D + 1)
    one = [1] + [0] * D

    def scale(x, a):
        return [v * a % p for v in x]

    def plus(x, y):
        return [(u + v) % p for u, v in zip(x, y)]

    def mul(x, y):
        return ordinary_mul(x, y, p)[: D + 1]

    def dot(x, y):
        z = zero
        for a, b in zip(x, y):
            z = plus(z, mul(a, b))
        return z

    def transpose(a):
        return [list(row) for row in zip(*a)]

    def mm(a, b):
        return [[dot(x, y) for y in transpose(b)] for x in a]

    def ddt(a):
        return [[[(k + 1) * u[k + 1] % p for k in range(D)] + [0] for u in row] for row in a]

    def axis(poly):
        b = len(poly) - 1
        q = [1]
        for x in range(b):
            q = ordinary_mul(q, [-x, 1], p)
        coeffs = [[u, (v - u) % p] + [0] * (D - 1) for u, v in zip(q, poly)]

        def evaluate(t):
            z = zero
            for a in reversed(coeffs):
                z = plus(mul(z, t), a)
            return z

        u = []
        for x in range(b):
            t = [x] + [0] * D
            derivative = prod(x - y for y in range(b) if x != y)
            for k in range(1, D + 1):
                t[k] = -evaluate(t)[k] * pow(derivative, -1, p) % p
            assert evaluate(t) == zero
            row = [one]
            for _ in range(1, b):
                row.append(mul(row[-1], t))
            u.append(row)

        # Invert the jet matrix using plain Gauss-Jordan elimination.
        a = [u[i] + [one if i == j else zero for j in range(b)] for i in range(b)]
        for j in range(b):
            x = a[j][j]
            y = [pow(x[0], -1, p)] + [0] * D
            for k in range(1, D + 1):
                y[k] = -mul(x, y)[k] * y[0] % p
            assert mul(x, y) == one
            a[j] = [mul(z, y) for z in a[j]]
            for i in range(b):
                if i != j:
                    c = scale(a[i][j], -1)
                    a[i] = [plus(z, mul(c, w)) for z, w in zip(a[i], a[j])]
        inv = [row[b:] for row in a]
        assert mm(u, inv) == [[one if i == j else zero for j in range(b)] for i in range(b)]
        return u, inv, mm(ddt(u), inv)

    def apply(v, i, a):
        return {x: dot(a[x[i]], [v[x[:i] + (j,) + x[i + 1 :]] for j in range(sizes[i])])
                for x in coords}

    def tensor(v, matrices):
        for i, a in enumerate(matrices):
            v = apply(v, i, a)
        return v

    def verify_ode(v, generators):
        acc = {x: zero for x in coords}
        for i, a in enumerate(generators):
            layer = apply(v, i, a)
            acc = {x: plus(acc[x], layer[x]) for x in coords}
        for x in coords:
            for k in range(1, D + 1):
                assert k * v[x][k] % p == acc[x][k - 1]
                if k % p:
                    assert v[x][k] == acc[x][k - 1] * pow(k, -1, p) % p

    u, inv, gen = zip(*(axis(poly) for poly in relations))
    f, g, h = [{x: scale(one, rng.randrange(p)) for x in coords} for _ in range(3)]
    F, G = tensor(f, u), tensor(g, u)
    H = tensor(h, [transpose(a) for a in inv])
    verify_ode(F, gen)
    verify_ode(G, gen)
    verify_ode(H, [[[scale(z, -1) for z in row] for row in transpose(a)] for a in gen])
    product_jet = {x: mul(F[x], G[x]) for x in coords}
    actual = {x: sum(series) % p for x, series in tensor(product_jet, inv).items()}
    expected = dict.fromkeys(coords, 0)
    for x, y in product(coords, repeat=2):
        terms = [power_residue(x[i] + y[i], poly, p) for i, poly in enumerate(relations)]
        for z in coords:
            value = prod(terms[i][j] for i, j in enumerate(z))
            expected[z] = (expected[z] + f[x][0] * g[y][0] * value) % p
    assert actual == expected
    assert sum(sum(mul(product_jet[x], H[x])) for x in coords) % p == (
        sum(expected[x] * h[x][0] for x in coords) % p)
    if p <= D:
        bad = zero[:]
        bad[p] = 1
        assert bad != zero and ddt([[bad]]) == [[zero]]


if __name__ == "__main__":
    for b, p in [(2, 2), (2, 5), (3, 5), (4, 7), (5, 11)]:
        koszul_check(b, p)
    for b in range(2, 7):
        for s in (b - 1, 2 * b - 2, 3 * b):
            scratch_check(b, 7, s, 11)
    repeated = [[1, -2, 1], [-1, 3, -3, 1], [1, 1, 0, 1]]
    for p in (3, 5, 97):
        jets_check(repeated, p)
    jets_check([[1, 0, 1], [0, 1, 1], [0, 0, 1]], 2)
    print("5 exterior rank, 15 scratch-width and 4 lifted product/transpose checks passed.")
