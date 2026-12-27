"""Exact integer comparisons in the dyadic cover of the proof."""
from math import isqrt


def next_power(n):
    return 1 << (n-1).bit_length()


def scales(n, B, K=8):
    """From largest to smallest; an empty list means use the full transform."""
    G = next_power(n)
    L = G.bit_length()
    d = next_power(((4*K*G)**2 * L + B*B-1)//(B*B))
    out = []
    if d > G:
        return out
    while d:
        s = G//d
        # Smallest positive k with k^2 * (8K)^2 L^3 d >= B^2.
        k = 1 + isqrt((B*B - 1)//((8*K)**2 * L**3 * d))
        if k <= s:
            out.append((d, s, k, isqrt(K*K*d*L)))
        d //= 2
    return out


def assignment(n, B, score, K=8):
    """score(left,right) is the signed sum on the half-open interval [left,right)."""
    assert B <= n and score(0, n) >= B
    steps = scales(n, B, K)
    if not steps:
        return None
    for d, s, k, threshold in steps:
        hits = []
        for a in range(0, n, d):
            if score(a, min(a+d, n)) > threshold:
                hits.append(a//d)
                if len(hits) == k:
                    assert len(hits) <= s
                    return d, tuple(hits)
    raise AssertionError("uncovered promised row")
