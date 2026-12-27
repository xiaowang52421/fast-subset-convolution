"""Black-box comparisons over integers, residue rings and nonreduced algebras."""
from dataclasses import dataclass
from itertools import combinations
from math import gcd, prod
from random import Random
from src.packets import Packets, dot, det, sub, convolve
from src.polynomial import multiply, scaled_product
from src.scan import direct, subset_convolution, ranked_zeta, test_groups, batch_circuit
from src.bands import assignment, scales

rng = Random(20261227)
MODULI = (2, 3, 4, 5, 6, 8, 9, 12, 30, 72, 998244353)


def packet_tests():
    count = tree = 0
    for s in range(1, 10):
        code = Packets(s)
        assert gcd(*(lane.D for lane in code.lanes)) == 1
        for lane in code.lanes:
            A = lane.A
            for i, x in enumerate(lane.nodes):
                for y in lane.nodes[:i]:
                    assert A.norm(sub(x, y)) != 0
            # Check by a full block determinant, independently of pair norms.
            full = []
            for x in lane.nodes:
                rr = [[] for _ in range(A.r)]
                t = A.one
                for _ in range(s):
                    for row, part in zip(rr, A.regular(t), strict=True):
                        row.extend(part)
                    t = A.mul(t, x)
                full.extend(rr)
            assert det(full) == lane.D
        for k in range(1, s+1):
            E = code.encode(k)
            for I in combinations(range(s), k):
                I = tuple(reversed(I)) if count % 2 else I
                D = code.decode(I)
                C = [row for i in I for row in E[i]]
                for i, row in enumerate(D):
                    assert [dot(row, w) for w in zip(*C, strict=True)] == [int(i == j) for j in range(k)]
                count += 1
                if s <= 7 or (count % 19 == 0):
                    x = [rng.randrange(-20, 21) for _ in range(k)]
                    assert code.roundtrip_tree(I, x) == tuple(x)
                    tree += 1
    for s in (11, 16, 17):
        c = Packets(s)
        for k in (1, 2, s//2, s-1, s):
            I = tuple(rng.sample(range(s), k))
            x = [rng.randrange(-100, 101) for _ in range(k)]
            assert c.roundtrip_tree(I, x) == tuple(x)
            tree += 1
    print(f"packet DE=I over Z for {count} subsets, {tree} tree roundtrips through s=17")


@dataclass(frozen=True, eq=False)
class Element:
    q: int
    algebra: str
    a: int
    b: int
    c: int

    def reduced(self, a, b, c):
        return Element(self.q, self.algebra, a % self.q, b % self.q, c % self.q)

    def lift(self, v):
        if isinstance(v, int):
            return self.reduced(v, 0, v if self.algebra == "UT" else 0)
        assert self.q == v.q and self.algebra == v.algebra
        return v

    def __eq__(self, v):
        u = self.lift(v)
        return (self.a, self.b, self.c) == (u.a, u.b, u.c)

    def __add__(self, v):
        u = self.lift(v)
        return self.reduced(self.a+u.a, self.b+u.b, self.c+u.c)

    __radd__ = __add__

    def __neg__(self):
        return self.reduced(-self.a, -self.b, -self.c)

    def __sub__(self, v):
        return self+(-v)

    def __rsub__(self, v):
        return (-self)+v

    def __mul__(self, v):
        u = self.lift(v)
        if self.algebra == "UT":
            # Upper triangular 2 x 2 matrices with coordinates (11,12,22).
            return self.reduced(self.a*u.a, self.a*u.b+self.b*u.c, self.c*u.c)
        assert self.algebra == "Jet"
        # R[t]/(t^3)
        return self.reduced(self.a*u.a, self.a*u.b+self.b*u.a,
                            self.a*u.c+self.b*u.b+self.c*u.a)

    def __rmul__(self, v):
        return self.lift(v)*self


def random_vector(n, q, kind):
    return [Element(q, kind, *(rng.randrange(q) for _ in range(3))) for _ in range(n)]


def products():
    for n in [1, 2, 7, 15, 16, 17, 18, 25, 33, 64, 89, 129, 193, 255, 257]:
        a, b = [[rng.randrange(-100, 101) for _ in range(n)] for _ in range(2)]
        z = convolve(a, b)
        for p in (2, 3):
            c, r = scaled_product(a, b, p)
            assert r == [c*t for t in z]
        assert multiply(a, b) == z
        assert multiply(a, b[:n//3+1]) == convolve(a, b[:n//3+1])
    for q, kind in [(4, "Jet"), (6, "UT"), (9, "Jet"), (30, "UT")]:
        a, b = [random_vector(21, q, kind) for _ in range(2)]
        assert multiply(a, b) == convolve(a, b)
        if kind == "UT":
            assert convolve(a, b) != convolve(b, a)
    print("scaled products, unequal lengths, truncated rings, ordered matrix products passed")


def rank_test():
    adjoints = pairs = 0
    for n in range(10):
        N = 1 << n
        if n:
            for spec in test_groups(n):
                for transposed, inverse in [(True, False), (False, True)]:
                    plan, masks = batch_circuit(n, spec, transposed, inverse)
                    x = [rng.randrange(-9, 10) for _ in range(plan.inputs)]
                    y = [rng.randrange(-9, 10) for _ in masks]
                    assert dot(plan.run(x), y) == dot(x, plan.transpose(y))
                    adjoints += 1
        for _ in range(4):
            f, g = [[rng.randrange(-50, 51) for _ in range(N)] for _ in range(2)]
            F = ranked_zeta(f, n)
            for x in range(N):
                expected = [0]*(n+1)
                y = x
                while True:
                    expected[y.bit_count()] += f[y]
                    if y == 0:
                        break
                    y = (y-1) & x
                assert expected == [row[x] for row in F]
            assert subset_convolution(f, g) == direct(f, g)
            pairs += 1
    print(f"ranked zeta, subset convolution n=0..9 over Z for {pairs} pairs, {adjoints} adjoints")


def algebra_test():
    count = 0
    for q in MODULI:
        for kind in ["Jet", "UT"]:
            nil = Element(q, kind, 0, 1, 0)
            assert nil != 0 and nil*nil*nil == 0
            if kind == "UT":
                e = Element(q, kind, 1, 0, 0)
                assert e*nil != nil*e
            for n in [0, 1, 3, 5, 6]:
                f, g = [random_vector(1 << n, q, kind) for _ in range(2)]
                assert subset_convolution(f, g) == direct(f, g)
                count += 1
    print(f"Jet and UT rings tested for {list(MODULI)}: {count} random pairs")


def multiscale():
    # Dense signed prefixes and long balanced tails, represented without a 2^n array.
    cases = 0
    deeper = 0
    for e in [10, 15, 18, 21, 26, 30, 36, 40]:
        for n in [1 << e, (1 << e)-19]:
            for i in range(e, e-9, -1):
                B = 1 << i
                if B > n:
                    continue
                for shift in [0, (n-B)//3, n-B]:
                    def prefix(u):
                        plain = min(B, max(0, u-shift))
                        return plain + ((u-plain) & 1)
                    r = assignment(n, B, lambda a, b: prefix(b)-prefix(a))
                    cases += 1
                    if r:
                        d, ids = r
                        table = scales(n, B)
                        if d < table[0][0]:
                            deeper += 1
                        t = next(row for row in table if row[0] == d)
                        assert len(ids) == t[2]
                        assert all(prefix(min((j+1)*d, n))-prefix(j*d) > t[3] for j in ids)
    assert deeper > 0
    print(f"true K=8 cover on {cases} succinct addresses through n=2^40, {deeper} descents")


def deep_example():
    # A biased prefix followed by 10,10,... . The coarsest scale lacks enough hits.
    n, B = 1 << 44, 1 << 34
    def prefix(x):
        return x if x <= B else B + ((x - B) & 1)
    steps = scales(n, B)
    d, ids = assignment(n, B, lambda l, r: prefix(r) - prefix(l))
    assert (d, ids) == (1 << 28, tuple(range(55)))
    assert steps[0][0] == 1 << 36 and steps[0][2] == 4
    for width, blocks, needed, threshold in steps[:9]:
        observed = sum(prefix((i+1)*width)-prefix(i*width) > threshold
                       for i in range(blocks))
        assert (observed >= needed) == (width == d)
        if width == 1 << 29:
            assert (observed, needed) == (32, 39)
        if width == d:
            assert (observed, needed) == (64, 55)
    print("n=2^44, B=2^34: eight descents, d=2^28, 64 hits for k=55")


def run():
    packet_tests()
    deep_example()
    multiscale()
    products()
    rank_test()
    algebra_test()


if __name__ == "__main__":
    run()
