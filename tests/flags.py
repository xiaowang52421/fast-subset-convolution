"""Checks for the three-state auxiliary registers and the moment inversion."""
from math import comb
from random import Random
from src.scan import ranked_zeta
from tests.spectral import binom_z

rng = Random(39148)


def diff(x, y):
    return [a-b for a, b in zip(x, y, strict=True)]


def bracket(a, b):
    return lambda v: diff(a(b(v)), b(a(v)))


def compose(a, b):
    return lambda v: a(b(v))


def accumulate(rows, q):
    return [sum(x) % q for x in zip(*rows, strict=True)]


def local_rise(mask, h):
    def act(row):
        out = [0] * len(row)
        for i, z in enumerate(row):
            avail = mask & ~i
            a = avail
            while a:
                if a.bit_count() == h:
                    out[i | a] += z
                a = (a-1) & avail
        return out
    return act


def flag_checks():
    for n, masks in [(4, (1, 6, 8)), (6, (7, 56))]:
        N = 1 << n
        m = len(masks)
        flags = 3**m
        for q in [2, 3, 4, 6, 9, 12, 30, 72, 998244353]:
            # The shared coefficient space is two-dimensional.
            data = [rng.randrange(q) for _ in range(flags*2*N)]
            weights = [((0, 1), (0, 0)), ((0, 0), (1, 0)), ((1, 1), (1, -1))]
            unit = [((1, 0), (0, 1))]*m

            def transfer(a, b, ops, ws):
                def run(v):
                    out = [0]*len(v)
                    for j in range(m):
                        step = 3**j
                        for flag in range(flags):
                            if a != -1 and flag//step % 3 != b:
                                continue
                            lo = 2*N*flag
                            to = 2*N*(flag+(a-b)*step)
                            x = ops[j](v[lo:lo+N])
                            y = ops[j](v[lo+N:lo+2*N])
                            for i in range(N):
                                for h, (p, r) in enumerate(ws[j]):
                                    dest = to+h*N+i
                                    out[dest] = (out[dest] + p*x[i] + r*y[i]) % q
                    return out
                return run

            for h in range(1, 4):
                Y = [local_rise(mask, h) for mask in masks]
                D = [lambda v, mask=mask: [((i & mask).bit_count()//h)*x for i, x in enumerate(v)]
                     for mask in masks]
                DY = [compose(d, y) for d, y in zip(D, Y, strict=True)]
                v = bracket(transfer(0, 1, D, unit), transfer(1, 2, Y, weights))(data)
                assert [x % q for x in v] == transfer(0, 2, DY, weights)(data)
                sums = []
                for a in range(3):
                    b = (a+1) % 3
                    sums.append(bracket(transfer(a, b, D, unit), transfer(b, a, Y, weights))(data))
                assert accumulate(sums, q) == transfer(-1, -1, Y, weights)(data)
    print("three-state flags: ordered products and diagonal removal passed, 54 tests")


def moments():
    count = 0
    for n in range(9):
        N = 1 << n
        v = [rng.randrange(-32, 33) for _ in range(N)]
        z = ranked_zeta(v, n)
        for a in range(n+1):
            for end in range(a+1, n+2):
                b = end-a
                combined = [sum(z[j][y] for j in range(a, end)) for y in range(N)]
                E = [combined]+[local_rise(N-1, h)(combined) for h in range(1, b)]
                for y in range(N):
                    c = end-1-y.bit_count()
                    t = [sum(binom_z(c, h-r)*E[r][y] for r in range(h+1)) for h in range(b)]
                    for i in range(b):
                        got = sum((-1)**(r-i)*comb(r, i)*t[r] for r in range(i, b))
                        assert got == z[end-1-i][y]
                    count += 1
    print(f"integral moment inversion: {count} rank intervals and addresses passed")


def run():
    flag_checks()
    moments()


if __name__ == "__main__":
    run()
