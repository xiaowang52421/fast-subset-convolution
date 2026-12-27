"""Check the bounded-box corollary over two-by-two matrices modulo 72.

This standalone NumPy test computes the localized transforms as small
dense matrices. For each Vandermonde factor it constructs p^(b-1) times
its inverse in an integral cyclotomic basis, with p=2 and p=3 separately.
Both final scales are zero divisors modulo 72. A single Bezout combination
must restore the ordered truncated product. Each test also transposes
regular action blocks on the first input as an intentional negative control.
"""
from itertools import product
from math import gcd, prod
import numpy as np


MOD = 72


class Cyclotomic:
    def __init__(self, p, q):
        self.p = p
        self.q = q
        width = q // p
        self.dim = d = q - width
        self.powers = np.zeros((q, d), dtype=np.int64)
        self.powers[:d] = np.eye(d, dtype=np.int64)
        for i in range(width):
            self.powers[d + i, i::width] = -1
        self.table = self.powers[np.add.outer(np.arange(d), np.arange(d)) % q]

    def multiply(self, a, b):
        return np.einsum('...i,...j,ijk->...k', a, b, self.table, optimize=True)

    def scaled_inverse(self, b):
        """Column i is the scaled Lagrange basis polynomial at node i."""
        out = np.zeros((b, b, self.dim), dtype=np.int64)
        for i in range(b):
            coefficients = np.zeros((b, self.dim), dtype=np.int64)
            coefficients[0, 0] = 1
            for j in range(b):
                if j == i:
                    continue
                gap = self.powers[i] - self.powers[j]
                order = self.q // gcd(i - j, self.q)
                # p/(t^i - t^j) equals t^-i times the remaining conjugate factors.
                reciprocal = self.powers[-i]
                for k in range(2, order):
                    if gcd(k, order) == 1:
                        other = self.powers[0] - self.powers[((j - i) * k) % self.q]
                        reciprocal = self.multiply(reciprocal, other)
                np.testing.assert_array_equal(self.multiply(gap, reciprocal), self.p * self.powers[0])
                # Multiply by X - t^j and the scaled reciprocal.
                updated = -self.multiply(coefficients, self.powers[j])
                updated[1:] += coefficients[:-1]
                coefficients = self.multiply(updated, reciprocal)
            out[:, i] = coefficients
        return out

    def matrices(self, shape, indices):
        v = len(indices)
        forward = self.powers[indices @ indices.T % self.q]
        inverse = np.broadcast_to(self.powers[0], forward.shape)
        for b, col in zip(shape, indices.T):
            local = self.scaled_inverse(b)
            inverse = self.multiply(inverse, local[col[:, None], col[None, :]])
        scaled = np.einsum('abi,bcj,ijk->ack', inverse, forward, self.table, optimize=True)
        scale = self.p ** sum(b - 1 for b in shape)
        target = np.zeros((v, v, self.dim), dtype=np.int64)
        target[:, :, 0] = scale * np.eye(v, dtype=np.int64)
        np.testing.assert_array_equal(scaled, target)
        return forward, inverse, scale


def localized(shape, indices, f, g, target, p, q):
    algebra = Cyclotomic(p, q)
    forward, inverse, scale = algebra.matrices(shape, indices)
    rank = indices.sum(axis=1)
    assert 1 < gcd(scale, MOD) < MOD
    selectors = np.eye(int(max(rank)) + 1, dtype=np.int64)[rank]

    def evaluate(data, matrix):
        return np.einsum('nai,ar,abc->nribc', matrix, selectors, data, optimize=True) % MOD

    def interpolate(left, right):
        # Multiply the matrix coefficients in their input order.
        spectrum = np.zeros_like(left)
        for h in range(spectrum.shape[1]):
            spectrum[:, h] = np.einsum('nliab,nljbc,ijk->nkac',
                                       left[:, :h + 1], right[:, h::-1],
                                       algebra.table, optimize=True) % MOD
        restored = np.einsum('ani,nrjbc,ijk,ar->akbc', inverse, spectrum,
                             algebra.table, selectors, optimize=True)
        return restored % MOD

    right = evaluate(g, forward)
    good = interpolate(evaluate(f, forward), right)
    assert not good[:, 1:].any()
    np.testing.assert_array_equal(good[:, 0], scale * target % MOD)
    # The transpose of a multiplication block applied to the constant
    # coordinate generally differs from multiplication by the same scalar.
    wrong = forward @ algebra.table[:, :, 0]
    bad = interpolate(evaluate(f, wrong), right)
    return good[:, 0], bad[:, 0], scale


def check(shape):
    v = prod(shape)
    indices = np.array(list(product(*(range(b) for b in shape))), dtype=np.int64)
    lookup = {tuple(idx): i for i, idx in enumerate(indices)}
    rng = np.random.default_rng(1703 * v)
    f, g = rng.integers(0, MOD, size=(2, v, 2, 2), dtype=np.int64)
    target, reversed_order = np.zeros_like(f), np.zeros_like(g)
    for i, u in enumerate(indices):
        for j, w in enumerate(indices):
            if np.all(u + w < shape):
                index = lookup[tuple(u + w)]
                target[index] += f[i] @ g[j]
                reversed_order[index] += g[j] @ f[i]
    target %= MOD
    assert np.any(target != reversed_order % MOD)
    left, wrong_left, scale2 = localized(shape, indices, f, g, target, 2, 8)
    right, wrong_right, scale3 = localized(shape, indices, f, g, target, 3, 9)
    u = pow(scale2, -1, scale3)
    w = (1 - u * scale2) // scale3
    assert u * scale2 + w * scale3 == 1
    combined = (u * left + w * right) % MOD
    np.testing.assert_array_equal(combined, target)
    errors = int(np.count_nonzero((u * wrong_left + w * wrong_right) % MOD != target))
    assert errors > 0
    print(f"shape={shape} mod={MOD}: {target.size} entries agree; transposing basis blocks breaks {errors}")


if __name__ == "__main__":
    for sizes in ((2, 3, 4), (3, 5), (2, 4, 5)):
        check(sizes)
