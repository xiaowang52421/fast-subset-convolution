"""Run one small integrated binary Fourier level with nonempty repair sets.

Run with Python 3.10+ and NumPy. The calculation uses Z/9 and its free
extension (Z/9)[eta]/(eta^4+1). Independent base rows fill every extension,
clock, shift and label coordinate. It computes a Walsh transform on eight
bits, including the Fourier conversions for the short checks.

This is a scaled algebraic test, not the parameter rule of the asymptotic
recursion. We choose m=3, one column, D_0=2, q=L=2, all eight shifts,
window [1,2] and two checks. The degree-one prediction is implemented
as a sum of two padded products of degree two. Every frequency has
exactly two bad shifts. The final reference is a single dense Walsh matrix.
"""
from itertools import product

import numpy as np


MOD = 9
HALF = pow(2, -1, MOD)
SIZE = 256
PAIRS = np.array(list(product((0, 1), repeat=2)), dtype=np.int64)
X, Y = PAIRS.T
CROSS = (-1) ** (np.outer(Y, X) + np.outer(X, Y))
DIAGONAL = (-1) ** (X * Y)
PAIR = HALF * CROSS * DIAGONAL[:, None] * DIAGONAL[None, :] % MOD
FORWARD = HALF * CROSS * DIAGONAL[None, :] % MOD
BACKWARD = HALF * CROSS * DIAGONAL[:, None] % MOD
WALSH_PAIR = (-1) ** (PAIRS @ PAIRS.T)
POSITIONS = np.array(list(product(range(4), repeat=4)), dtype=np.int64)
PHASES = DIAGONAL[POSITIONS]
PARITY = PHASES.prod(axis=1)
RIGHT_LEFT = np.array([0, 2, 1, 3])[POSITIONS] @ np.array([64, 16, 4, 1])
BITS = PAIRS[POSITIONS].reshape(SIZE, 8)
QUADRATIC = PAIRS[POSITIONS].prod(axis=2)
TYPES = (QUADRATIC[:, :3] ^ QUADRATIC[:, [3]]) @ np.array([4, 2, 1])
SHIFTS = np.array(list(product((0, 1), repeat=3)), dtype=np.int64)
LABEL_DIRECTION = [0, 1, 1, 0]


def on_pair(x, matrix, j):
    cells = x.reshape(*x.shape[:-1], 4, 4, 4, 4)
    transformed = np.moveaxis(cells, j - 4, -1) @ matrix.T % MOD
    return np.moveaxis(transformed, -1, j - 4).reshape(x.shape)


def swap_auxiliary(x, j):
    cells = x.reshape(*x.shape[:-1], 4, 4, 4, 4)
    return cells.swapaxes(j - 4, -1).reshape(x.shape)


def change(x, label, j):
    return swap_auxiliary(x, j) if LABEL_DIRECTION[label] else x


def coefficients():
    """Matrices of L=S tensor U+Z tensor V, with U^2+V^2=P_beta I."""
    i = np.eye(2, dtype=np.int64)
    e = np.array([[0, 0], [1, 0]])
    s, z = e + e.T, np.diag([1, -1])
    constant = np.kron(s, np.kron(e, i)) + np.kron(z, np.kron(i, e.T))
    first = np.kron(s, np.kron(e.T, i))
    last = np.kron(z, np.kron(i, e))
    signs = (-1) ** (1 + SHIFTS.sum(axis=1, keepdims=True) + SHIFTS)
    weights = [signs[:, j, None, None] * matrix for j, matrix in enumerate((first, first, last))]
    return constant, weights


CONSTANT, COEFFICIENTS = coefficients()


def mix(x, matrix):
    # One label, indexed by shift, clock, extension coordinate and address.
    return (matrix @ x.reshape(8, 8, -1)).reshape(x.shape) % MOD


def stage(x):
    """Charged rectangles use matched bits. Free ones have distance one."""
    out = np.stack([mix(block, CONSTANT) for block in x])
    for j, matrix in enumerate(COEFFICIENTS):
        for bit in (1, 2):
            for value in (0, bit):
                labels = [v for v in range(4) if v & bit == value]
                common = sum(change(x[v], v, j) for v in labels)
                query = on_pair(on_pair(common, PAIR, j), PAIR, 3)
                routed = mix(query, matrix)
                for w in labels:
                    out[w] += HALF * change(routed, w, j)
    for v in range(4):
        source = on_pair(x[v], FORWARD, 3)
        middle = np.zeros_like(source)
        for j, matrix in enumerate(COEFFICIENTS):
            moved = swap_auxiliary(source, j) * PHASES[:, j] * PHASES[:, 3]
            middle += mix(moved, matrix)
        destination = on_pair(middle, BACKWARD, 3)
        for w in (v ^ 1, v ^ 2):
            out[w] -= HALF * destination
    return out % MOD


def predict(x):
    return stage(stage(x))


def spectral(rows, inverse=False):
    for j in range(4):
        rows = on_pair(rows, WALSH_PAIR, j)
    return rows * pow(SIZE, -1, MOD) % MOD if inverse else rows


def eta(x, power):
    """Multiply by eta^power in the four-coordinate extension."""
    indices = np.arange(4) - power
    signs = 1 - 2 * ((indices // 4) % 2)
    return np.take(x, indices % 4, axis=-2) * signs[:, None] % MOD


def divide_difference(x, i, j):
    # r=eta^(j-i) has r^4=-1 since j-i is odd.
    assert (j - i) % 2 == 1
    return HALF * sum(eta(x, h * (j - i) - i) for h in range(4)) % MOD


def checks(x):
    return np.stack((x.sum(axis=1), sum(eta(x[:, i], i) for i in range(8))), axis=1) % MOD


def lift(x):
    return np.stack([x[:, 0] + eta(x[:, 1], i) for i in range(8)], axis=1) % MOD


def corrections(x, px):
    syndrome = (spectral(checks(px)) - PARITY * spectral(checks(x))) % MOD
    a = np.zeros_like(syndrome)
    for i in range(8):
        positions = np.flatnonzero(TYPES == i)
        j = 7 - i
        z = (-1) ** int(SHIFTS[i].sum())
        assert len(positions) > 0 and np.all(PARITY[positions] == z)
        h0 = syndrome[:, 0][..., positions]
        h1 = syndrome[:, 1][..., positions]
        ei = divide_difference(h1 - eta(h0, j), i, j)
        ej = (h0 - ei) % MOD
        # At either bad shift the predicted value is -3z, so D_z(-3z)=z/2.
        a1 = divide_difference(z * HALF * (ei - ej), i, j)
        a[:, 0][..., positions] = (z * HALF * ei - eta(a1, i)) % MOD
        a[:, 1][..., positions] = a1
    return lift(spectral(a, inverse=True)), lift(spectral(a * PARITY, inverse=True))


def check():
    rng = np.random.default_rng(713)
    raw = rng.integers(0, MOD, size=(4, 8, 8, 4, SIZE), dtype=np.int64)
    x = raw * PARITY % MOD
    px = predict(x)
    z, fz = corrections(x, px)
    hermite = HALF * (3 * px - predict(predict(px))) % MOD
    repaired = (hermite - predict(z) + fz) % MOD
    result = (16 * PARITY * repaired)[..., RIGHT_LEFT] % MOD
    # The extra full-width conversions below serve only as diagnostics.
    indices = np.arange(8)[:, None]
    bad = (indices == TYPES[None, :]) | (indices == 7 - TYPES[None, :])
    assert np.all(bad.sum(axis=0) == 2)
    expected_p = PARITY * (1 - 4 * bad)
    np.testing.assert_array_equal(spectral(px), spectral(x) * expected_p[:, None, None, :] % MOD)
    np.testing.assert_array_equal(spectral(fz), spectral(z) * PARITY % MOD)
    reference = raw @ ((-1) ** (BITS @ BITS.T)) % MOD
    np.testing.assert_array_equal(result, reference)
    errors = int(np.count_nonzero((16 * PARITY * hermite)[..., RIGHT_LEFT] % MOD != reference))
    assert errors > 0
    print(f"mod={MOD}, {raw.size // SIZE} rows, {SIZE} addresses: {raw.size} agree; skipping repair breaks {errors}")


if __name__ == "__main__":
    check()
