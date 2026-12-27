"""Exact integral correction and block-packed bilinear calculations."""
from itertools import combinations
from random import Random
from sys import argv
from src.correction import Correction
from src.packed import multiply_counted, shape
from src.packets import Packets, convolve

rng = Random(131219)


def verify_correction():
    tested = 0
    for s in range(1, 10):
        code = Correction(s)
        for k in range(1, s+1):
            poly = [tuple(rng.randrange(-5, 6) for _ in range(code.A.r)) for _ in range(k)]
            first, second = code.encode(poly)
            for I in combinations(range(s), k):
                y = code.recover(I, [first[i] for i in I], [second[i] for i in I])
                assert y == poly
                tested += 1
        if code.D > 1 and s in (4, 6, 8, 9):
            baseline = Packets(s)
            print(f"s={s}, original determinant bits={abs(baseline.lanes[1].D).bit_length()}, "
                  f"correction modulus bits={code.D.bit_length()}, "
                  f"largest |H| bits={max(abs(x).bit_length() for row in code.H for x in row)}")
    print(f"small-weight correction recovers all coordinates on {tested} subsets")


def predicted(n):
    if n <= 8:
        return n*n
    _, s, r = shape(n)
    return 2*s*predicted(r)


def verify_packed(long=False):
    lengths = [8, 9, 10, 16, 18, 31]+([53, 86, 128, 129] if long else [])
    for n in lengths:
        f, g = [[rng.randint(-3, 4) for _ in range(n)] for _ in range(2)]
        z, r = multiply_counted(f, g)
        assert z == convolve(f, g)
        assert r == predicted(n)
        print(f"packed n={n}, ordered products={r}")


def run(long=False):
    verify_correction()
    verify_packed(long)


if __name__ == "__main__":
    run("--long" in argv[1:])
