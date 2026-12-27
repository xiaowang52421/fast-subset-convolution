"""Integer checks for the linear-color cover and a division-free XOR middle.

The test fixes one nonempty set of differing positions. Coordinates that
agree play no role and can be held fixed. Uses the Python 3.10+ standard
library only. The data test takes place over Z before reduction.
"""

from itertools import product
from random import Random


def zeta(values, upper, inverse):
    out = values.copy()
    sign = -1 if inverse else 1
    bit = 1
    while bit < len(out):
        for start in range(0, len(out), 2 * bit):
            for i in range(start, start + bit):
                if upper:
                    out[i] += sign * out[i + bit]
                else:
                    out[i + bit] += sign * out[i]
        bit *= 2
    return out


def xor_convolution(left, right):
    """Multiply in Z[x_i]/(x_i^2-1), in the basis y_i=x_i-1."""
    dim = len(left).bit_length() - 1
    assert len(right) == len(left) == 1 << dim
    ranks = [i.bit_count() for i in range(len(left))]

    def convert(data):
        y = zeta(data, upper=True, inverse=False)
        return [zeta([v if size == r else 0 for v, size in zip(y, ranks, strict=True)],
                     upper=False, inverse=False) for r in range(dim + 1)]

    a, b = convert(left), convert(right)
    result = [0] * len(left)
    for degree in range(2 * dim + 1):
        pointwise = [0] * len(left)
        for i in range(max(0, degree - dim), min(dim, degree) + 1):
            for j in range(len(left)):
                pointwise[j] += a[i][j] * b[degree - i][j]
        exact_union = zeta(pointwise, upper=False, inverse=True)
        for j, value in enumerate(exact_union):
            if degree < ranks[j]:
                assert value == 0
            else:
                result[j] += (-2)**(degree - ranks[j]) * value
    return zeta(result, upper=True, inverse=True)


def parity(a, b):
    return (a & b).bit_count() & 1


def difference_cover(bits, positions):
    nonzero = range(1, 1 << bits)
    tuples = list(product(nonzero, repeat=positions))
    unassigned = set(tuples)
    witnesses = {}
    while unassigned:
        best = set()
        for key in tuples:
            hits = {d for d in unassigned
                    if all(parity(a, x) for a, x in zip(key, d, strict=True))}
            if len(hits) > len(best):
                owner = key
                best = hits
        assert len(best) * (1 << positions) >= len(unassigned)
        witnesses[owner] = best
        unassigned -= best
    assert len(witnesses) <= (1 << positions) * (2*bits*positions + 1)
    assert sum(map(len, witnesses.values())) == len(tuples)
    return witnesses


def cosets(a, bits):
    pivot = a & -a
    zero = [x ^ (parity(a, x) * pivot) for x in range(1 << bits) if not x & pivot]
    return zero, [x ^ pivot for x in zero]


def difference(v, w):
    return tuple(a ^ b for a, b in zip(v, w, strict=True))


def check_cover(bits, positions, rng):
    words = list(product(range(1 << bits), repeat=positions))
    data = {v: rng.randrange(-40, 41) for v in words}
    expected = {w: sum(data[v] for v in words if all(difference(v, w))) for w in words}
    actual = dict.fromkeys(words, 0)
    unmasked = dict.fromkeys(words, 0)
    tests = 0
    nonconstant = 0
    for key, owned in difference_cover(bits, positions).items():
        axes = [cosets(a, bits) for a in key]
        for colors in product((0, 1), repeat=positions):
            source = list(product(*(axis[c] for axis, c in zip(axes, colors, strict=True))))
            target = list(product(*(axis[c ^ 1] for axis, c in zip(axes, colors, strict=True))))
            mask = [int(difference(source[0], w) in owned) for w in target]
            nonconstant += int(min(mask) != max(mask))
            values = [data[v] for v in source]
            results = xor_convolution(values, mask)
            full = sum(values)
            for j, w in enumerate(target):
                for i, v in enumerate(source):
                    assert mask[i ^ j] == int(difference(v, w) in owned)
                    tests += 1
                actual[w] += results[j]
                unmasked[w] += full
    assert actual == expected
    errors = sum(unmasked[w] != expected[w] for w in words)
    return tests, nonconstant, errors


def main():
    rng = Random(27122026)
    pairs = masks = errors = 0
    for bits, positions in ((1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2)):
        a, b, c = check_cover(bits, positions, rng)
        pairs += a
        masks += b
        errors += c
    assert masks > 0 and errors > 0
    print(f"Linear color covers: {pairs} pair incidences, {masks} nonconstant masks, "
          f"{errors} wrong outputs if masks are ignored")
    count = 0
    for dim in range(9):
        for _ in range(4):
            left, right = ([rng.randrange(-500, 501) for _ in range(1 << dim)] for _ in range(2))
            want = [sum(x * right[j ^ i] for i, x in enumerate(left)) for j in range(len(left))]
            got = xor_convolution(left, right)
            assert want == got
            count += len(want)
    print(f"Division-free XOR convolution: {count} integer entries")


if __name__ == "__main__":
    main()
