"""Executable small-size integer circuit for the insertion lemma.

This evaluator deliberately uses dense coefficient matrices at tiny lengths.
It forces insertions where the asymptotic algorithm would take a small case,
and can transpose the resulting integer network without choosing a pairing
on an extension algebra. Gates are scalar signed sums with integral weights.
"""
from functools import lru_cache
from .integral_nodes import bezout, two_lanes


class Circuit:
    def __init__(self, size):
        self.size = size
        self.rows = []
        self.zero = self.linear(())

    def linear(self, terms):
        dest = self.size + len(self.rows)
        self.rows.append(tuple((j, w) for j, w in terms if w))
        return dest

    def run(self, inputs, mod, transpose=False):
        count = self.size + len(self.rows)
        if transpose:
            assert len(inputs) == len(self.outputs)
            v = [0] * count
            for j, value in zip(self.outputs, inputs, strict=True):
                v[j] = (v[j] + value) % mod
            for i in range(count-1, self.size-1, -1):
                for j, w in self.rows[i-self.size]:
                    v[j] = (v[j] + w*v[i]) % mod
            return v[:self.size]
        assert len(inputs) == self.size
        v = list(inputs)
        for row in self.rows:
            v.append(sum(v[j]*w for j, w in row) % mod)
        return [v[j] for j in self.outputs]


def drop(x, i):
    return (x & ((1 << i)-1)) | ((x >> (i+1)) << i)


def axes(net, table, n, upper):
    work = list(table)
    for bit in range(n):
        for x in range(1 << n):
            if bool(x & (1 << bit)) != upper:
                work[x] = tuple(net.linear(((j, 1), (k, 1))) for j, k in zip(
                    work[x], work[x ^ (1 << bit)], strict=True))
    return work


def combine(net, A, terms):
    regs = [[] for _ in range(A.r)]
    for coeff, vec, sign in terms:
        if sign == 0:
            continue
        for row, dest in zip(A.regular(coeff), regs, strict=True):
            dest.extend((gate, sign*w) for gate, w in zip(vec, row, strict=True) if w)
    return tuple(net.linear(r) for r in regs)


def lane_run(net, tables, h, r, stages, upper, lane):
    """Each decoded entry has a common factor lane.D ** stages."""
    A = lane.A
    tables = [[(x,) + (net.zero,)*(A.r-1) for x in t] for t in tables]
    counts = []
    for l in range(h, h+stages):
        counts.append(len(tables))
        L = l+1
        m = L-r
        nxt = []
        for pos in range(0, len(tables), L):
            block = tables[pos:pos+L]
            rows = [[] for _ in range(m)]
            for x in range(1 << L):
                for a, dest in enumerate(rows):
                    dest.append(combine(net, A, (
                        (lane.power(i, a), f[drop(x, i)], (0 if upper else -1) if x >> i & 1 else 1)
                        for i, f in enumerate(block))))
            nxt.extend(rows)
        tables = nxt
    tables = [axes(net, t, h+stages, upper) for t in tables]
    for l, total in reversed(list(enumerate(counts, start=h))):
        L = l+1
        m = L-r
        old = [[None] * (1 << l) for _ in range(total)]
        for x in range(1 << L):
            if x.bit_count() < r:
                continue
            active = tuple(i for i in range(L) if not (x >> i & 1))
            for batch in range(0, total, L):
                start = batch // L * m
                for i, row in zip(active, lane.decoder(active), strict=True):
                    if batch+i < total:
                        y = drop(x, i)
                        assert old[batch+i][y] is None
                        old[batch+i][y] = combine(net, A, (
                            (c, tables[start+a][x], 1) for a, c in enumerate(row)))
        for t in old:
            assert all((p is not None) == (i.bit_count() >= r) for i, p in enumerate(t))
        tables = old
    return tables


@lru_cache(None)
def selected(n, j):
    """Outputs indexed in increasing order of their original addresses."""
    assert 0 <= j <= n
    N = 1 << n
    net = Circuit(N)
    upper = 2*j < n
    mask = N-1 if upper else 0
    high = n-j if upper else j
    ext = min(n, 3 if n >= 6 else 2)
    h = n-ext
    r = max(high-ext, 0)
    stages = 2
    lanes = two_lanes(h+stages)
    tables = [[((u << h) + x) ^ mask for x in range(1 << h)] for u in range(1 << ext)]
    a, b = [lane_run(net, tables, h, r, stages, upper, lane) for lane in lanes]
    c, d = bezout(*(lane.D ** stages for lane in lanes))
    picked = {}
    for y in range(1 << h):
        if y.bit_count() < r:
            continue
        t = [(net.linear(((a[u][y][0], c), (b[u][y][0], d))),) for u in range(1 << ext)]
        for u, entry in enumerate(axes(net, t, ext, upper)):
            addr = ((u << h) + y) ^ mask
            if addr.bit_count() == j:
                picked[addr] = entry[0]
    net.indices = sorted(picked)
    net.outputs = [picked[i] for i in net.indices]
    return net


def ranked(values, n, mod):
    N = 1 << n
    out = []
    for j in range(n+1):
        net = selected(n, n-j)
        v = [values[N-1-x] for x in net.indices]
        out.append(net.run(v, mod, transpose=True)[::-1])
    return out


def subset(f, g, n, mod):
    """Two transposes, ordered rank products, sign-conjugated selected rows."""
    F, G = ranked(f, n, mod), ranked(g, n, mod)
    N = 1 << n
    out = [None] * N
    for j in range(n+1):
        net = selected(n, j)
        v = [(-1)**x.bit_count() * sum(F[k][x]*G[j-k][x] for k in range(j+1))
             for x in range(N)]
        for x, val in zip(net.indices, net.run(v, mod), strict=True):
            out[x] = ((-1)**j * val) % mod
    assert all(x is not None for x in out)
    return out
