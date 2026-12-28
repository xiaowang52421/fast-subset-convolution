"""Small forced insertions and end-to-end rank convolution, no external libraries."""
import unittest
from itertools import product
from math import comb
from random import Random
from src.insertion import selected, subset
from src.integral_nodes import two_lanes
from src.cube_arc import product_table

MODS = (2, 3, 4, 6, 8, 9, 12, 30, 72, 998244353)


def direct(f, g, mod):
    out = [0]*len(f)
    for i, u in enumerate(f):
        for j, v in enumerate(g):
            if not i & j:
                out[i | j] = (out[i | j] + u*v) % mod
    return out


def sum_products(f, g, plan, method):
    return [[sum(p[x] for p in partial) for x in range(len(partial[0]))]
            for partial in ([method(f[i], g[j]) for i, j in row] for row in plan)]


class Pipeline(unittest.TestCase):
    def test_lanes_allow_zero_divisors(self):
        # On a composite modulus both scale factors can be nonunits.
        from math import gcd
        a, b = (lane.D for lane in two_lanes(5))
        self.assertEqual(gcd(a,b), 1)
        self.assertGreater(abs(b), 1)
        q = abs(a*b)
        f = [1,2,4,5,22,1,0,9,7,0,33,21,0,11,9,8]*2
        self.assertEqual(subset(f,f,5,q), direct(f,f,q))

    def test_selected_and_transpose_basis(self):
        for n in range(6):
            N = 1 << n
            for j in range(n+1):
                net = selected(n,j)
                self.assertEqual(len(net.indices), comb(n,j))
                for i in range(N):
                    x = [int(s == i) for s in range(N)]
                    self.assertEqual(net.run(x,72), [int(i & s == i) for s in net.indices])
                for s in net.indices:
                    y = [int(i == s) for i in net.indices]
                    self.assertEqual(net.run(y,30,True), [int(i & s == i) for i in range(N)])

    def test_exhaustive(self):
        counts = []
        for mod in MODS:
            alphabet = range(3 if mod == 3 else 2)
            tables = tuple(product(alphabet, repeat=4))
            for f,g in product(tables, repeat=2):
                self.assertEqual(subset(f,g,2,mod), direct(f,g,mod))
            counts.append(len(tables)**2)
        self.assertEqual(sum(counts), 8865)

    def test_random(self):
        rng = Random(261227)
        for n in range(8):
            for mod in MODS:
                f,g = [[rng.randrange(mod) for _ in range(1 << n)] for _ in range(2)]
                self.assertEqual(subset(f,g,n,mod), direct(f,g,mod))

    def test_truncated_and_matrices(self):
        rng = Random(73646)
        # u^3 = 0 in Z/m[u]/(u^3), and ordered 2x2 matrices.
        jet = [[(0,0)], [(0,1),(1,0)], [(0,2),(1,1),(2,0)]]
        mat = [[(2*i, j),(2*i+1, j+2)] for i,j in product(range(2), repeat=2)]
        for mod in (2,4,6,9,12,30,72,998244353):
            for plan in (jet, mat):
                n = 4
                f,g = [[[rng.randrange(mod) for _ in range(1 << n)] for _ in plan] for _ in range(2)]
                def go(method):
                    rows = sum_products(f,g,plan,method)
                    return [[a % mod for a in row] for row in rows]
                self.assertEqual(go(lambda a,b: subset(a,b,n,mod)), go(lambda a,b: direct(a,b,mod)))

    def test_four_slot_warning(self):
        # S_k R(c) = R(x_k) S_k, in general different from R(c) S_k.
        def R(row, source):
            c,x,y,v = row
            return c,x,y,v+row[source]
        def S(row):
            c,x,y,v = row
            return y,x,c,v
        row = (2,3,5,7)
        self.assertEqual(S(R(row,0)), R(S(row),2))
        self.assertNotEqual(S(R(row,0)), R(S(row),0))

    def test_rational_formula_before_reduction(self):
        # This checks rational identities over the integers. It does not
        # evaluate a fractional weight as an element of a composite ring.
        rng = Random(130678)
        for n in range(1,9):
            f,g = [[rng.randrange(-12,13) for _ in range(1 << n)] for _ in range(2)]
            for binary in (False,True):
                ans = product_table(n,f,g,binary)
                for mod in MODS:
                    self.assertEqual([x % mod for x in ans],direct(f,g,mod))


if __name__ == '__main__':
    unittest.main()
