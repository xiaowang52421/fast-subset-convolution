"""Exact small cases of the span argument for orthogonal rectangle covers.

All ranks use arithmetic modulo a prime. The projected-list inequalities
are tested after clearing rational exponents, without floating point.
"""

from collections import Counter
from itertools import product
from math import factorial, prod

import numpy as np


def mixed_differences():
    count = 0
    for p in (2, 3, 5, 7):
        s = p - 1
        choices = list(product((-1, 1), repeat=s))
        for rest in range(4):
            # A digit matches the selected letter (+1), the anchor (-1),
            # or neither (0). The remaining positions contribute 'rest'.
            for digits in product((-1, 0, 1), repeat=s):
                mixed = 0
                for choice in choices:
                    distance = rest + sum(a != b for a, b in zip(choice, digits, strict=True))
                    mixed += prod(choice) * (1 - pow(distance, s, p))
                expected = (-1)**(s + 1) * factorial(s) * prod(digits)
                assert (mixed - expected) % p == 0
                count += 1
    assert count == 3288
    print(f"Mixed differences over four prime fields: {count}")


def rank(matrix, p):
    a = matrix.copy() % p
    r = 0
    for k in range(a.shape[1]):
        matches = np.flatnonzero(a[r:, k])
        if not matches.size:
            continue
        i = r + int(matches[0])
        a[[r, i]] = a[[i, r]]
        first = a[r] * pow(int(a[r, k]), -1, p) % p
        a[r+1:] = (a[r+1:] - a[r+1:, k:k+1] * first) % p
        r += 1
    return r


def standard_basis(words, length, degree, p):
    # Source is the all-zero word, anchor is 3. Each coordinate uses the
    # variables indicating 1 and 2. All other positive-degree factors
    # reduce to zero or to earlier monomials on this slice.
    masks = [sum(1 << (2*i + a - 1) for i, a in enumerate(w) if a) for w in words]
    basis = set()
    pivots = {}
    for monomial in sorted(range(1 << (2*length)), key=lambda x: (x.bit_count(), x)):
        if monomial.bit_count() > degree:
            break
        row = np.array([(w & monomial) == monomial for w in masks], dtype=np.int64)
        while (indices := np.flatnonzero(row)).size:
            j = int(indices[0])
            if j in pivots:
                row = (row - row[j] * pivots[j]) % p
            else:
                pivots[j] = row * pow(int(row[j]), -1, p) % p
                basis.add(monomial)
                break
    assert len(basis) == len(words)
    for monomial in basis:
        for i in range(2*length):
            if monomial >> i & 1:
                assert (monomial ^ (1 << i)) in basis
    return Counter(x.bit_count() for x in basis)


def projections():
    cases = high = 0
    for p, length in ((2, 4), (3, 4), (5, 5)):
        s = p - 1
        rows = np.array(list(product(range(4), repeat=length)), dtype=np.int64)
        for u in range(s, length + 1):
            layer = [x for x in product(range(3), repeat=length)
                     if sum(a != 0 for a in x) == u]
            for g in range(12):
                # Include the entire slice and deterministic subsets of it.
                words = [x for i, x in enumerate(layer)
                         if g == 0 or ((g+7)*i + i*i + 3) % 13 < g+1]
                if not words:
                    continue
                distances = (rows[:, None, :] != np.array(words)[None, :, :]).sum(axis=2)
                h = rank((1 - distances**s) % p, p)
                counts = standard_basis(words, length, u, p)
                assert sum(counts[r] for r in range(s + 1)) <= h
                for r in range(s + 1, u + 1):
                    high += int(counts[r] > 0)
                    assert (factorial(r)*counts[r])**s <= (factorial(s)*counts[s])**r
                cases += 1
    assert (cases, high) == (107, 59)
    print(f"Standard monomial bases: {cases} slices, {high} nonempty higher degrees")


if __name__ == "__main__":
    mixed_differences()
    projections()
