"""Evaluate a shared matrix root through the three-state tag commutators.

Run with Python 3.10+ and NumPy. The two groups contain two bits each.
The requested upward step is 2 or 3. All clock coordinates, including
the two cyclotomic coordinates at degree 3, and all nine tag choices
hold independent data. The comparison uses the subset relation itself.

We directly supply the two local raising operators. This isolates the
interaction of the coefficient pass, tag joins, tag removal and matrix
powers. The fast implementation of a local Fourier word is not needed.
"""
import numpy as np


def step(order, mask):
    """The order-th upward step on a specified group of bits."""
    return np.array([[int((s | t) == s and ((s ^ t) | mask) == mask
                          and (s ^ t).bit_count() == order)
                      for t in range(16)] for s in range(16)], dtype=np.int64)


def tag(x, group, row, column):
    """Apply one matrix unit to a single private three-state register."""
    y = np.zeros_like(x)
    dest = [slice(None)] * 4
    src = dest.copy()
    dest[1 + group], src[1 + group] = row, column
    y[tuple(dest)] = x[tuple(src)]
    return y


def make_graph(h):
    # An integer leaf is one. The other leaves are (group, order, sign).
    nodes = [1, (0, 1, 1), (1, 1, 1), (0, 2, 1), (1, 2, 1), (0, 1, -1)]
    degrees = [1] * len(nodes)
    widths = [1] * len(nodes)

    def join(kind, u, v):
        if kind == "add":
            assert degrees[u] == degrees[v]
            d = degrees[u]
            width = d * (d - 1)  # phi(d) = d-1 for d = 2 or 3.
        else:
            d = degrees[u] + degrees[v]
            width = d
        nodes.append((kind, u, v))
        degrees.append(d)
        widths.append(width)
        return len(nodes) - 1

    left, right = join("mul", 3, 0), join("mul", 4, 0)
    if h == 2:
        # P + P - P = P. The two incoming edges to the first sum
        # deliberately reuse a degree-two product node.
        positive = join("mul", 1, 2)
        negative = join("mul", 5, 2)
        twice = join("add", positive, positive)
        cross = join("add", twice, negative)
        join("add", join("add", left, right), cross)
    else:
        # The order-three step inside either single two-bit group is zero.
        join("add", join("mul", 1, right), join("mul", left, 2))
    assert degrees[-1] == h
    return nodes, degrees, widths


def check(h, modulus):
    nodes, degrees, widths = make_graph(h)
    clocks = int(np.prod(widths))
    masks = [3, 12]
    local = {(j, a): step(a, mask) for j, mask in enumerate(masks) for a in (1, 2)}
    ranks = np.array([[(s & mask).bit_count() for s in range(16)] for mask in masks])
    rho = np.array([[0, -1], [1, -1]], dtype=np.int64)
    powers = {2: np.array([[[1]], [[-1]]]), 3: np.stack((np.eye(2, dtype=np.int64), rho, rho @ rho))}
    rng = np.random.default_rng(2711 * h + modulus)
    data = rng.integers(0, modulus, size=(clocks, 3, 3, 16), dtype=np.int64)

    def coefficient(x, order, row=None, column=None):
        """One bottom-up linear pass on the full clock product."""
        cache, prefix = [], 1
        zero = np.zeros_like(x)
        for node, d, width in zip(nodes, degrees, widths):
            if node == 1:
                value = x if order == 0 else zero
            elif node[0] in (0, 1):
                group, a, sign = node
                value = sign * tag(x, group, row, column) if order == a else zero
            else:
                kind, u, v = node
                left, right = cache[u], cache[v]
                if kind == "mul":
                    first = left.reshape(prefix, d, -1)[:, :degrees[u]]
                    last = right.reshape(prefix, d, -1)[:, degrees[u]:]
                    value = np.roll(np.concatenate((first, last), axis=1), 1, axis=1)
                else:
                    first = np.roll(left.reshape(prefix, d, d - 1, -1), 1, axis=1)
                    last = powers[d] @ right.reshape(prefix, d, d - 1, -1)
                    value = first + last
                value = value.reshape(x.shape) % modulus
            cache.append(value)
            prefix *= width
        return cache[-1]

    def joined(x, a, r, t):
        """Join a tagged coefficient matrix to a tagged physical operation."""
        middle = 3 - r - t

        def physical(y):
            return sum(tag(y @ local[j, a].T, j, middle, t) for j in (0, 1)) % modulus

        return (coefficient(physical(x), a, r, middle)
                - physical(coefficient(x, a, r, middle))) % modulus

    def stage(x, quotient):
        total = coefficient(x, 0)
        for a in (1, 2):
            diagonal = ranks // a if quotient else ranks
            for r in range(3):
                s = (r + 1) % 3

                def tagged_diagonal(y):
                    return sum(tag(y * diagonal[j], j, r, s) for j in (0, 1)) % modulus

                total = (total + tagged_diagonal(joined(x, a, s, r))
                         - joined(tagged_diagonal(x), a, s, r)) % modulus
        return total

    observed = wrong = data
    for _ in range(h):
        observed = stage(observed, True)
        wrong = stage(wrong, False)
    reference = data @ step(h, 15).T % modulus
    np.testing.assert_array_equal(observed, reference)
    errors = int(np.count_nonzero(reference != wrong))
    assert errors > 0
    print(f"h={h} mod={modulus} clocks={clocks}: {observed.size} agree; replacing floor(rank/a) by rank breaks {errors}")


if __name__ == "__main__":
    for degree in (2, 3):
        for base in (2, 3, 12):
            check(degree, base)
