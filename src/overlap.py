"""Right-weighted covering products. Small cases use the finite scan circuit."""
from src.polynomial import multiply
from src.scan import ranked_zeta, recover


def weighted_union(f, g, weights):
    """At S sum f[A]*g[B]*weights[|A & B|] over A | B == S."""
    size = len(f)
    if size < 1 or size & (size-1) or size != len(g) or len(weights) != size.bit_length():
        raise ValueError("supply two tables of length 2^n and n+1 weights")
    n = size.bit_length() - 1
    F, G = ranked_zeta(f, n), ranked_zeta(g, n)
    reverse = list(reversed(weights))
    rows = [[0]*size for _ in range(n+1)]
    for X in range(size):
        c = multiply([u[X] for u in F], [v[X] for v in G])
        folded = multiply(c, reverse)
        for j in range(n+1):
            rows[j][X] = folded[n+j]
    return recover(rows, n)


def shift(data, a):
    """Express sum f_S x^S using x_i = y_i + a, for a central."""
    result = list(data)
    for i in range(len(data).bit_length() - 1):
        bit = 1 << i
        for L in range(0, len(data), 2*bit):
            for j in range(L, L+bit):
                result[j] += result[j + bit]*a
    return result


def xor_convolution(f, g):
    """No inverse of 2 is used. Translate by one, multiply and translate back."""
    w = [(-2)**j for j in range(len(f).bit_length())]
    return shift(weighted_union(shift(f, 1), shift(g, 1), w), -1)
