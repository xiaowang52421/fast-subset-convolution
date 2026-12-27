"""Check simultaneous vector and covector changes of frame in Appendix A.

Use all free rectangles at alphabet size four and length p+1. For every
rectangle compare relations and pairings, then construct an ambient linear
isomorphism. No inversion of the restricted pairing is assumed.
"""

from itertools import product

import numpy as np


def reduce_rows(matrix, p):
    """Exact reduced row echelon form and pivot columns over F_p."""
    a = matrix.copy() % p
    pivots = []
    for i in range(a.shape[1]):
        r = len(pivots)
        choices = np.flatnonzero(a[r:, i])
        if not choices.size:
            continue
        j = r + int(choices[0])
        if j != r:
            a[[r, j]] = a[[j, r]]
        a[r] = a[r] * pow(int(a[r, i]), -1, p) % p
        factors = a[:, i].copy()
        factors[r] = 0
        a = (a - factors[:, None] * a[r]) % p
        pivots.append(i)
        if len(pivots) == len(a):
            break
    return a, pivots


def check_relations(old, new, p):
    # The pivot set of the columns of the transposed list gives row indices.
    _, rows = reduce_rows(old.T, p)
    _, extra = reduce_rows(new.T, p)
    _, both = reduce_rows(np.hstack((old, new)).T, p)
    assert rows == extra == both
    return rows


def complete(vectors, forms, supplement, p):
    """Extend the given columns using quotient lifts, then kernel vectors."""
    r, d = forms.shape
    reduced, pivots = reduce_rows(np.hstack((forms, np.eye(r, dtype=np.int64))), p)
    assert len(pivots) == r and max(pivots) < d
    right = np.zeros((d, r), dtype=np.int64)
    right[pivots] = reduced[:, d:]
    kernel = (np.eye(d, dtype=np.int64) - right @ forms) % p
    prefix = np.hstack((vectors.T, right @ supplement % p))
    extended = np.hstack((prefix, kernel))
    _, columns = reduce_rows(extended, p)
    assert len(columns) == d and columns[:prefix.shape[1]] == list(range(prefix.shape[1]))
    return extended[:, columns]


def transport(vectors, forms, new_vectors, new_forms, p):
    """Verify T d = d' and chi' T = chi, and report pairing degeneracy."""
    u = check_relations(vectors, new_vectors, p)
    v = check_relations(forms, new_forms, p)
    gram = forms @ vectors.T % p
    assert np.array_equal(gram, new_forms @ new_vectors.T % p)
    pairing = gram[np.ix_(v, u)]
    eye = np.eye(len(v), dtype=np.int64)
    _, cols = reduce_rows(np.hstack((pairing, eye)), p)
    # Supply exactly the pairing values not already obtained on the span.
    supplement = eye[:, [i - len(u) for i in cols if i >= len(u)]]
    old = complete(vectors[u], forms[v], supplement, p)
    new = complete(new_vectors[u], new_forms[v], supplement, p)
    d = len(old)
    reduced, pivots = reduce_rows(np.hstack((old, np.eye(d, dtype=np.int64))), p)
    assert pivots == list(range(d))
    transform = new @ reduced[:, d:] % p
    assert np.array_equal(transform @ vectors.T % p, new_vectors.T)
    assert np.array_equal(new_forms @ transform % p, forms)
    assert len(u) == len(v)
    return supplement.shape[1] > 0


def check_radix(p):
    length = p + 1
    half = 1 + 4 * length
    # Equal letters, first bit different, or only the second bit different.
    options = [((a,), (a,), 0) for a in range(4)]
    options += [((0, 1), (2, 3), 1), ((2, 3), (0, 1), 1)]
    options += [((a,), (a ^ 1,), 1) for a in range(4)]
    total = singular = 0
    for spec in product(options, repeat=length):
        if sum(d for _, _, d in spec) % p != 1:
            continue
        source = list(product(*(a for a, _, _ in spec)))
        target = list(product(*(b for _, b, _ in spec)))
        labels = np.array(source + target, dtype=np.int64)
        vectors = np.zeros((len(labels), 2 * half), dtype=np.int64)
        vectors[:, 0] = 1
        vectors[np.arange(len(labels))[:, None], 1 + 4 * np.arange(length) + labels] = 1
        forms = vectors.copy()
        forms[:, 1:half] -= 1
        forms %= p
        moved, dual = vectors.copy(), forms.copy()
        for a in (moved, dual):
            a[len(source):, half:] = a[len(source):, :half]
            a[len(source):, :half] = 0
        singular += transport(vectors, forms, moved, dual, p)
        total += 1
    assert (total, singular) == {2: (504, 56), 3: (2832, 384)}[p]
    print(f"p={p}: {total} simultaneous frame changes, {singular} singular restrictions")


if __name__ == "__main__":
    check_radix(2)
    check_radix(3)
