"""Small exact checks for tree_reduction.md, using only Python's standard library.

For each prime-power cover, reduce the cyclotomic algebra to three split
components. The two spectator products are packed by linear interpolation at
0 and 1. This tests the order of Laurent weighting and unpacking, without
relying on a precomputed rank decomposition. A separate negative control
prematurely unpacks the product before weighting.
"""

from itertools import combinations_with_replacement
from math import comb, gcd, isqrt
from random import Random


def next_power(p, lower):
    value = 1
    while value < lower:
        value *= p
    return value


def component_prime(order):
    modulus = 1 + order
    while any(modulus % d == 0 for d in range(2, isqrt(modulus) + 1)):
        modulus += order
    return modulus


def primitive_power_root(p, order, modulus):
    for base in range(2, modulus):
        x = pow(base, (modulus - 1) // order, modulus)
        if pow(x, order // p, modulus) != 1:
            return x
    raise AssertionError("Prime-power root was not found")


def multiply_truncated(a, b, h, modulus):
    c = [0] * (h + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j > h:
                break
            c[i + j] = (c[i + j] + x * y) % modulus
    return c


def weights_and_streams(n, p, length, sizes, modulus, root):
    center = n // 2
    bands = {a: next_power(2, abs(a - center))
             for a in range(n + 1) if a != center}
    height = n - 3 * center + 3 * sum(sizes)
    assert height >= 0
    assert 6 * sum(d * (length // k) for d, k in sizes.items()) < length

    # Q divided by the exact power of z at zero.
    q_unit = [1]
    for d, k in sizes.items():
        e = length // k
        factor = [comb(e, i) * pow(e, -1, modulus) % modulus
                  for i in range(1, e + 1)]
        for _ in range(3 * d):
            q_unit = multiply_truncated(q_unit, factor, height, modulus)
    assert q_unit[0] == 1
    inverse = [1]
    for i in range(1, height + 1):
        inverse.append(-sum(q_unit[j] * inverse[i - j]
                            for j in range(1, i + 1)) % modulus)

    # mu_j is the requested coefficient of (1+z)^j / Q_unit.
    mu = []
    for _ in range(length):
        mu.append(inverse[height])
        for i in range(height, 0, -1):
            inverse[i] = (inverse[i] + inverse[i - 1]) % modulus

    omega, streams = [], {a: [] for a in bands}
    for s in range(length):
        t = pow(root, 1 + p * s, modulus)
        inv_t = pow(t, -1, modulus)
        weight = 0
        for x in reversed(mu):
            weight = (weight * inv_t + x) % modulus
        weight = weight * pow(length, -1, modulus) % modulus
        nodes = {}
        for d, k in sizes.items():
            e = length // k
            node = (pow(t, e, modulus) - 1) * pow(e, -1, modulus) % modulus
            assert node
            nodes[d] = node
            weight = weight * pow(node, 3 * d, modulus) % modulus
        omega.append(weight)
        for a, d in bands.items():
            streams[a].append(pow(nodes[d], a - center, modulus))
            assert streams[a][s] == streams[a][s % sizes[d]]
    return omega, streams


def unpack_weights(points, at, modulus):
    weights = []
    for i, p in enumerate(points):
        w = 1
        for j, q in enumerate(points):
            if j != i:
                w = w * (at - q) * pow(p - q, -1, modulus) % modulus
        weights.append(w)
    return weights


def check_case(n, p):
    # Use smaller constants than the asymptotic allocation and verify the
    # exact degree budget directly. Exclude only the middle rank in this test.
    center = n // 2
    bands = {next_power(2, abs(a - center))
             for a in range(n + 1) if a != center}
    sizes = {d: next_power(p, 32 * d) for d in sorted(bands)}
    length = p * max(sizes.values())
    modulus = component_prime(p * length)
    primitive = primitive_power_root(p, p * length, modulus)
    exponents = [i for i in range(1, 8) if gcd(i, p) == 1][:3]
    points = [pow(primitive, i, modulus) for i in exponents]
    data = [weights_and_streams(n, p, length, sizes, modulus, x)
            for x in points]
    omega, streams = data[0]
    triples = 0
    for a, b, d in combinations_with_replacement(streams, 3):
        if a + b + d < n:
            continue
        observed = sum(w * u * v * t for w, u, v, t in
                       zip(omega, streams[a], streams[b], streams[d])) % modulus
        assert observed == int(a + b + d == n), (n, p, a, b, d, observed)
        triples += 1

    # independent random spectator vectors on all ranks
    rng = Random(20261227 + 17 * n + p)
    values = [{a: (rng.randrange(modulus), rng.randrange(modulus))
               for a in streams} for _ in range(3)]
    # Include all trilinear coefficients, including true degree below n.
    def direct_at(q):
        def eval_stream(which, s):
            return sum(values[which][a][q] * streams[a][s]
                       for a in streams) % modulus
        return sum(w * eval_stream(0, s) * eval_stream(1, s) * eval_stream(2, s)
                   for s, w in enumerate(omega)) % modulus

    negative_controls = 0
    for address in (0, 1):
        target = direct_at(address)
        actual, wrong = 0, 0
        for root, (weights, basis), unpack in zip(
                points, data, unpack_weights(points, address, modulus)):
            for s, weight in enumerate(weights):
                def packed(which):
                    return sum(((1 - root) * pair[0] + root * pair[1])
                               * basis[a][s]
                               for a, pair in values[which].items()) % modulus
                product = packed(0) * packed(1) % modulus
                third = sum(pair[address] * basis[a][s]
                            for a, pair in values[2].items()) % modulus
                actual += unpack * product * weight * third
                wrong_third = sum(pair[address] * streams[a][s]
                                  for a, pair in values[2].items()) % modulus
                wrong += unpack * product * omega[s] * wrong_third
        assert actual % modulus == target, (n, p, address, actual, target)
        negative_controls += int(wrong % modulus != target)
    assert negative_controls, "Negative control failed to detect the wrong order"
    return triples, negative_controls


if __name__ == "__main__":
    for n in (6, 7, 9):
        for p in (2, 3):
            tested, rejected = check_case(n, p)
            print(f"n={n} p={p}: {tested} Laurent triples, "
                  f"2 packed products, {rejected} wrong-order rejections")
