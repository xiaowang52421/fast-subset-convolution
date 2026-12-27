"""Deterministic overlapping cover for the dense Fourier recursion.

A label is a word of length L over q=2**b letters. A rectangle can
overlap earlier rectangles, but each correcting ordered pair has one
owner. This module constructs the small combinatorial routing table,
not the large array on which a growing Fourier level acts.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class FreeBlock:
    source: tuple[int, ...]
    target: tuple[int, ...]
    distance: int
    assigned: tuple[tuple[int, int], ...]


def color(labels, pairs, positions, q):
    """Maximize a lower bound on newly separated pairs without randomness."""
    # At step k the k-th table bit is given a value. In the list for the
    # larger position-letter id the smaller one has already been fixed.
    later = [[] for _ in range(len(positions)*q)]
    for r, (i, j) in enumerate(pairs):
        for a, k in enumerate(positions):
            x, y = sorted((labels[i][k], labels[j][k]))
            later[a*q+y].append((r, a*q+x))
    bits = []
    weights = [1]*len(pairs)
    for tests in later:
        # All expectations are scaled by 2**len(positions). Complete tests
        # have either zeroed or doubled their pair's contribution.
        zero = sum(weights[r] for r, first in tests if bits[first])
        one = sum(weights[r] for r, first in tests if not bits[first])
        bit = int(one > zero)
        bits.append(bit)
        for r, first in tests:
            weights[r] *= 2 * (bit != bits[first])
    assert sum(weights) >= len(pairs)
    colors = [tuple(bits[a*q+label[k]] for a, k in enumerate(positions))
              for label in labels]
    return colors


def free_cover(p, length, b):
    """Generate one block at a time. Assumes a prime p and positive length,b."""
    q = 1 << b
    labels = list(product(range(q), repeat=length))
    groups = defaultdict(list)
    for i, v in enumerate(labels):
        for j, w in enumerate(labels):
            positions = tuple(k for k in range(length) if v[k] != w[k])
            if len(positions) % p:
                groups[positions].append((i, j))
    for positions, pairs in groups.items():
        d = len(positions)
        outside = [i for i in range(length) if i not in positions]
        rounds = 0
        while pairs:
            colors = color(labels, pairs, positions, q)
            classes = defaultdict(list)
            for i, word in enumerate(labels):
                classes[tuple(word[k] for k in outside), colors[i]].append(i)
            assigned = defaultdict(list)
            rest = []
            for i, j in pairs:
                if all(x != y for x, y in zip(colors[i], colors[j], strict=True)):
                    key = tuple(labels[i][k] for k in outside), colors[i]
                    assigned[key].append((i, j))
                else:
                    rest.append((i, j))
            assert (len(pairs) - len(rest)) * (1 << d) >= len(pairs)
            rounds += 1
            assert rounds <= (1 << d) * (2*b*length+1)
            for (common, sign), values in assigned.items():
                opposite = tuple(1-x for x in sign)
                yield FreeBlock(tuple(classes[common, sign]),
                                tuple(classes[common, opposite]), d, tuple(values))
            pairs = rest
