"""Check the free-rectangle calculation in 'Sharing the Fourier calls'.

Run this file with Python 3.9+ and NumPy. There are no input files.

Two sources, two destinations and two queries share endpoint transforms.
For one digit column, each half-address comprises two distinguished and
three auxiliary digits. Two independent data rows are mixed by matrices
which do not commute. The direct calculation fixes all spectators and
applies the dense kernel separately for every source/destination pair.
The routed calculation factors the kernel into a shared source transform,
two query-specific changes of representatives and a shared destination
transform. A negative control omits the two changes of phase.

This test isolates one free rectangle using specially chosen directions.
It does not generate a whole label family or run the growing recursion.
The form has matrix diag(1,1,1,-1), with H and H^perp intersecting in
<e_3+e_4>. All arithmetic is exact. For these small sizes the intermediate
absolute values are below 10**12, within the signed 64-bit range.
"""
from itertools import product
import numpy as np


def digits(p, length):
    return np.array(list(product(range(p), repeat=length)), dtype=np.int64)


def inverse_mod(a, p):
    n = len(a)
    m = np.column_stack((a % p, np.eye(n, dtype=np.int64)))
    for j in range(n):
        pivot = next(i for i in range(j, n) if m[i, j] % p)
        m[[j, pivot]] = m[[pivot, j]]
        m[j] = m[j] * pow(int(m[j, j]), -1, p) % p
        for i in range(n):
            if i != j:
                m[i] = (m[i] - m[i, j] * m[j]) % p
    assert np.array_equal(m[:, :n], np.eye(n))
    return m[:, n:]


def check(p, a, modulus, root, weighted=False):
    """Directions are over F_p. Data use Z/modulus with a primitive p-th root."""
    rng = np.random.default_rng(173 * p + a)
    rows, order, active = 2, p**5, p**4
    vectors, letters = digits(p, 5), digits(p, 4)
    gram = np.diag([1, 1, 1, -1])
    e1, e2, e3, e4 = np.eye(4, dtype=np.int64)
    u = e3 + e4
    H = np.stack((e1, u))
    K = np.stack((e2, u))
    P = np.stack((e2 + e1, e3 + e1))
    A = np.stack((e1 - e2 - e3, e4))
    assert not np.any(H @ gram @ K.T % p)
    assert not np.any(P @ gram @ A.T % p)
    powers = np.array([pow(root, j * pow(a, -1, p), modulus) for j in range(p)])
    assert pow(root, p, modulus) == 1 and powers.sum() % modulus == 0
    scale = pow(active, -1, modulus)
    row_maps = [np.array([[1, 2], [0, 1]]), np.array([[0, 1], [1, 3]])]
    assert np.any((row_maps[0] @ row_maps[1] - row_maps[1] @ row_maps[0]) % modulus)
    data = rng.integers(0, modulus, size=(2, rows, order, order), dtype=np.int64)

    def char(exponent):
        return powers[exponent % p]

    def inner(x, y):
        return ((x @ gram) * y).sum(axis=1) % p

    def layout(i, source):
        """Return a label direction, local complement and paired input bases."""
        distinguished, perpendicular = (e2, H) if source else (e1, K)
        direction = (distinguished + i * u) % p
        extra = (e3 - i * distinguished + (1 + i) * perpendicular[0]) % p
        base = np.vstack((perpendicular, extra))
        # Mix the auxiliary basis before forming its paired dual.
        mix = np.array([[1, 0, 0], [1, 1, 0], [0, 1, 1]])
        mix = mix @ np.array([[1, i, 1], [0, 1, 1], [0, 0, 1]])
        first = mix @ base % p
        second = inverse_mod(first @ gram @ first.T, p) @ first % p
        bases = [np.vstack((direction, coords)) for coords in (first, second)]
        assert np.array_equal(bases[0] @ gram @ bases[1].T % p, np.eye(4))
        return direction, extra, base, bases

    sources, destinations = [[layout(i, flag) for i in range(2)] for flag in (True, False)]
    assert not any(int(s[0] @ gram @ t[0]) % p for s in sources for t in destinations)
    weights = np.array([[2, 0], [-1, 1]], dtype=np.int64) if weighted else np.ones((2,2), dtype=np.int64)
    direct = np.zeros_like(data)
    active_phase = char(-letters @ letters.T)
    for j, action in enumerate(row_maps):
        # For the direct reference, spectators are fixed before the two dense transforms.
        index = np.arange(order).reshape((p,) * 5).swapaxes(0, 1 - j).reshape(p, active)
        for src, source in enumerate(sources):
            x, y = [letters @ base % p for base in source[3]]
            for dst, dest in enumerate(destinations):
                s, t = [letters @ base % p for base in dest[3]]
                sy = char(s @ gram @ y.T)
                xt = char(x @ gram @ t.T)
                for left in index:
                    for right in index:
                        cell = np.ix_(left, right)
                        block = data[src][:, cell[0], cell[1]] * active_phase % modulus
                        value = sy @ block.swapaxes(1, 2) @ xt % modulus
                        value = value * active_phase * scale % modulus
                        direct[dst][:, cell[0], cell[1]] += weights[dst, src] * (action @ value.reshape(rows, -1)).reshape(value.shape)
    direct %= modulus

    aux_phase = char(-vectors[:, 2:] @ vectors[:, 2:].T)
    keep_digits = (vectors[:, None, :2] == vectors[None, :, :2]).all(axis=2)

    def endpoint(label, source):
        """Compute the two partial Fourier transforms without a query index."""
        direction, _, base, bases = label
        space, dual = (H, A) if source else (K, P)
        decompose = inverse_mod(np.vstack((base, direction)), p)
        matrices = []
        for coords in bases:
            aux = vectors[:, 2:] @ coords[1:] % p
            x = aux @ decompose % p
            assert not np.any(x[:, 3])
            h = x[:, :2] @ space
            frequencies = vectors[:, 3:] @ dual
            valid = keep_digits & (x[:, None, 2] == vectors[None, :, 2])
            matrix = valid * char(h @ gram @ frequencies.T)
            matrices.append(matrix.T if source else matrix)
        return matrices

    def middle(label, j, source):
        """Index a common (b,c) pair in P x P^perp and compute the phase."""
        direction, extra = label[:2]
        space, local, frequencies = (H, P, A) if source else (K, A, P)
        representative = (vectors[:, [j]] * direction + vectors[:, [2]] * extra) % p
        coefficients = representative @ inverse_mod(np.vstack((local, space)), p) % p
        common = coefficients[:, :2]
        displacement = representative - common @ local
        other = vectors[:, 3:]
        phase = inner(displacement, other @ frequencies)
        coordinates = (common, other) if source else (other, common)
        mapping = np.column_stack((vectors[:, 1 - j], *coordinates)) @ (p ** np.arange(4, -1, -1))
        assert len(np.unique(mapping)) == order
        diag = np.outer(vectors[:, j], vectors[:, j])
        return mapping, char(phase[:, None] + phase[None, :] - diag), char(-diag)

    # Endpoint operations are applied once per incidence, outside the query loop.
    forward = [endpoint(label, True) for label in sources]
    backward = [endpoint(label, False) for label in destinations]
    source_blocks = [f @ (block * aux_phase % modulus) @ g.T % modulus
                     for (f, g), block in zip(forward, data)]

    def routed(use_coset_phases):
        accumulators = np.zeros_like(data)
        for j, action in enumerate(row_maps):
            combined = np.zeros((rows, order, order), dtype=np.int64)
            for label, block in zip(sources, source_blocks):
                mapping, full, bare = middle(label, j, True)
                combined[:, mapping[:, None], mapping[None, :]] += block * (full if use_coset_phases else bare)
            # Only the active pieces switch halves. Spectator digits retain their original half.
            changed = (action @ combined.reshape(rows, -1) % modulus).reshape(rows, p, active, p, active)
            changed = changed.transpose(0, 1, 4, 3, 2).reshape(rows, order, order)
            for dst, label in enumerate(destinations):
                mapping, full, bare = middle(label, j, False)
                accumulators[dst] += changed[:, mapping[:, None], mapping[None, :]] * (full if use_coset_phases else bare)
        return np.stack([(f @ (block % modulus) @ g.T) * scale * aux_phase % modulus
                         for (f, g), block in zip(backward, accumulators)])

    if weighted:
        def masked(c):
            # Reuse the same source and destination Fourier matrices.
            # Accumulate the weighted, query-dependent movements pairwise.
            out = np.zeros_like(data)
            for j, action in enumerate(row_maps):
                for src, (label, block) in enumerate(zip(sources, source_blocks, strict=True)):
                    mapping, phase, _ = middle(label, j, True)
                    at = np.zeros_like(block)
                    at[:, mapping[:, None], mapping[None, :]] = block * phase
                    across = (action @ at.reshape(rows, -1) % modulus).reshape(rows, p, active, p, active)
                    across = across.transpose(0, 1, 4, 3, 2).reshape(rows, order, order)
                    for dst, end in enumerate(destinations):
                        loc, mult, _ = middle(end, j, False)
                        out[dst] += c[dst,src] * across[:, loc[:, None], loc[None, :]] * mult
            return np.stack([(f @ (block % modulus) @ g.T) * scale * aux_phase % modulus
                             for (f, g), block in zip(backward, out, strict=True)])

        np.testing.assert_array_equal(masked(weights), direct)
        wrong = np.count_nonzero(masked(np.ones_like(weights)) != direct)
        assert wrong
        print(f"p={p} a={a} mod={modulus}: {direct.size} weighted entries; ignoring mask broke {wrong}")
        return

    shared = routed(True)
    np.testing.assert_array_equal(shared, direct)
    mismatches = int(np.count_nonzero(routed(False) != direct))
    assert mismatches > 0
    print(f"p={p} a={a} mod={modulus}: {direct.size} outputs agree; omitting coset phases breaks {mismatches}")


if __name__ == "__main__":
    check(2, 1, 27, 26)
    check(3, 1, 49, 30)
    check(3, 2, 49, 30)
    check(2, 1, 27, 26, weighted=True)
    check(3, 1, 49, 30, weighted=True)
    check(3, 2, 49, 30, weighted=True)
