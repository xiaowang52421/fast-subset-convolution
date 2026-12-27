"""All entries of the signed generalized-binomial inverse in the secondary audit."""
from math import comb


def choose(a, k):
    return comb(a, k) if a >= 0 else (-1)**k * comb(k-a-1, k)


def check():
    cases = errors = 0
    for b in range(1, 18):
        for delta in range(-2*b, 2*b+1):
            for t in range(b):
                def row(d):
                    return [sum((-1)**(i-t) * comb(i, t) * choose(d, i-h)
                                for i in range(max(t, h), b)) for h in range(b)]
                exact = row(delta)
                vanish = row(max(0, delta))
                for j in range(b):
                    vals = [choose(j-delta, h) for h in range(b)]
                    assert sum(x*y for x, y in zip(exact, vals, strict=True)) == int(t == j)
                    bad = sum(x*y for x, y in zip(vanish, vals, strict=True))
                    errors += int(bad != int(t == j))
                    cases += 1
    assert cases == 95421
    assert errors
    print(f"Generalized binomial selector: {cases} entries; "
          f"clamping a negative exponent to zero broke {errors}")


if __name__ == "__main__":
    check()
