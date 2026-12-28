import unittest
from random import Random
from src.path_code import check_minors,check_stages


class Network(unittest.TestCase):
    def test_minor_cancellation(self):
        for m in (2, 4, 6, 9, 30, 72, 998244353):
            for shared in (False, True):
                self.assertEqual(check_minors(3,m,shared),20)

    def test_full_polynomial_recovery(self):
        rng = Random(1205)
        M = 1024
        for m in (2, 4, 6, 9, 30, 72, 998244353):
            for upper in (False, True):
                tables = [[{k:a for k in range(M) if (a := rng.randrange(m))}
                           for _ in range(2)] for _ in range(5)]
                self.assertEqual(check_stages(tables,1,2,1,m,upper,M),5)

if __name__ == '__main__':
    unittest.main()
