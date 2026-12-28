"""Stand-alone verifier. It does not import the generator or any external library."""
from collections import Counter
from itertools import product
from math import lcm
from pathlib import Path
import json

EXPECTED = {3:16, 4:36, 5:80}


def verify(document):
    n = document['n']
    terms = document['terms']
    assert n in EXPECTED and len(terms) == EXPECTED[n]
    size = 1 << n
    for entry in terms:
        assert len(entry) == 5
        p, q, *vs = entry
        assert type(p) is type(q) is int and p and q > 0
        for v in vs:
            assert len(v) == size and any(v) and all(type(x) is int for x in v)
    d = lcm(*(entry[1] for entry in terms))
    weights = [p*(d//q) for p, q, *_ in terms]
    hist = Counter()
    for x, y, z in product(range(size), repeat=3):
        # In each position exactly one of x, y, z must have a one.
        target = d if (x | y | z) == size-1 and not ((x & y) | (x & z) | (y & z)) else 0
        actual = sum(w * a[x] * b[y] * c[z]
                     for w, (_,_,a,b,c) in zip(weights, terms))
        assert target == actual, (n,x,y,z,target,actual)
        hist[actual] += 1
    assert hist[d] == 3**n
    return n, len(terms), d, hist[d], hist[0]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    folder = Path(__file__).resolve().parents[1] / 'certificates'
    print('n, terms, denominator, exact ones, exact zeros')
    for n, r in EXPECTED.items():
        file = folder / f'W{n}-rank{r}.json'
        result = verify(json.loads(file.read_text(encoding='utf-8')))
        assert result[0] == n
        print(result)
