"""Exact Bareiss determinants for the translated-ball argument (Appendix C)."""
from collections import Counter


def determinant(matrix):
    n, sign, divisor = len(matrix), 1, 1
    for k in range(n - 1):
        pivot = next(i for i in range(k, n) if matrix[i][k])
        if pivot != k:
            matrix[pivot], matrix[k] = matrix[k], matrix[pivot]
            sign = -sign
        row = matrix[k]
        for target in matrix[k + 1:]:
            for j in range(k + 1, n):
                num = row[k] * target[j] - target[k] * row[j]
                quotient, remainder = divmod(num, divisor)
                assert remainder == 0
                target[j] = quotient
        divisor = row[k]
    return sign * matrix[-1][-1]


def ball(d, h):
    return [x for x in range(1 << d) if x.bit_count() <= h]


counts = Counter()
for d in range(1, 8):
    for h in range((d - 1) // 2 + 1):
        low = ball(d, h)
        for c in range(1 << d):
            counts[determinant([[int(not ((x ^ c) & z)) for x in low]
                                for z in low])] += 1
assert counts == Counter({1: 650, -1: 204})

low = ball(5, 2)
cols = [(j, x ^ ((17 * j + 7 * t) % 32), t)
        for j in (7, 8) for t in range(4) for x in low]
rows = []
for j in (7, 8):
    for s in range(4):
        for v in low:
            y = 31 ^ v
            size = j - y.bit_count() - s.bit_count()
            assert 0 <= size <= 6
            rows.append((y, s, (1 << size) - 1))
matrix = [[int(j == y.bit_count() + s.bit_count() + z.bit_count()
               and x & y == x and t & s == t)
           for j, x, t in cols] for y, s, z in rows]
assert len(matrix) == len(cols) == 128 and determinant(matrix) == 1
assert 4 * len(ball(5, 3)) == 104
print("854 translated minors (+650, -204); rank witness 128 with capacity 104")


def signed_minors():
    def check(family, c):
        value = determinant([[int(not ((x ^ c) & z)) for x in family] for z in family])
        assert value == (-1)**sum((z & ~c).bit_count() for z in family)
        return value

    signs = Counter()
    for mask in range(1, 1 << 16, 2):
        family = [x for x in range(16) if mask >> x & 1]
        if all(mask >> (x ^ (1 << j)) & 1 for x in family
               for j in range(4) if x >> j & 1):
            for c in range(16):
                signs[check(family, c)] += 1
    assert signs == Counter({1: 1544, -1: 1128})
    extra = 0
    for n in (2, 4, 6):
        for c in range(1 << n):
            check(ball(n, n//2), c)
            extra += 1
    print(f"Translated minor signs: {sum(signs.values())//16} nonempty lower ideals, "
          f"{signs[1]} positive and {signs[-1]} negative; {extra} half-radius cases")


signed_minors()
