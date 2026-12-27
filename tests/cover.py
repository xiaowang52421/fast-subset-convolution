"""Check a first-witness cover and the masked correction on every ordered pair."""
from itertools import product
import numpy as np

from src.cover import free_cover
from tests.routing import kernel, polynomial


def check(p, length, b):
    q = 1 << b
    labels = np.array(list(product(range(q), repeat=length)), dtype=np.int64)
    V = len(labels)
    dist = (labels[:, None, :] != labels[None, :, :]).sum(axis=2)
    val, _ = polynomial(p, length)
    eligible = (dist % p) != 0
    count = np.zeros((V, V), dtype=np.int64)
    owner = np.zeros_like(count)
    incidence = np.zeros((2, V), dtype=np.int64)
    blocks = masked = 0
    for block in free_cover(p, length, b):
        rect = np.ix_(block.source, block.target)
        assert (dist[rect] == block.distance).all() and block.distance % p != 0
        count[rect] += 1
        incidence[0, list(block.source)] += 1
        incidence[1, list(block.target)] += 1
        chosen = set(block.assigned)
        assert len(chosen) == len(block.assigned) > 0
        assert chosen.issubset(product(block.source, block.target))
        mask = np.array([[int((i,j) in chosen) for j in block.target]
                         for i in block.source], dtype=np.int64)
        # A non-Cartesian mask has a 2 by 2 subdeterminant equal to +1 or -1.
        masked += int(mask.sum() != mask.any(axis=0).sum()*mask.any(axis=1).sum())
        owner[rect] += mask
        blocks += 1
    assert incidence.max() <= 3**length * (2*b*length+1)
    np.testing.assert_array_equal(owner, eligible)
    assert blocks <= V*V
    errors = 0
    for d in range(length+1):
        ids = dist == d
        assert val[d] * (1 - int(bool(d % p))) == int(d == 0)
        if val[d] != 0:
            errors += np.count_nonzero(count[ids] != int(bool(d % p)))
    print(f"p={p}, L={length}, q={q}: {blocks} rectangles, {masked} non-Cartesian masks, "
          f"{int(eligible.sum())} unique pairs, {incidence.max()} maximum incidence, "
          f"counting every cover hit broke {errors} entries")
    return masked, errors


def hermite(p):
    # Collect y powers and z powers modulo z**p-1 directly over Z.
    a = [[0]*p for _ in range(p+2)]
    for r in range(p):
        for i, w in enumerate((1, -2, 1)):
            a[p-1-r+i][(r+2-i) % p] -= w*(r+1)
    a[1][0] -= p+1
    a[p+1][0] += 1
    a[0][1] += p
    assert not any(map(any, a))


if __name__ == "__main__":
    stats = [check(p,L,b) for p,L,b in [(2,3,2), (3,3,2), (2,2,3),
                                         (2,2,4), (3,2,3), (5,5,1), (7,7,1)]]
    assert min(map(sum, zip(*stats, strict=True))) > 0
    for p in (2, 3, 5, 7, 11, 17, 31):
        hermite(p)
    print("Hermite quotient for seven prime radices")
    for p in (5, 7):
        kernel(p)
