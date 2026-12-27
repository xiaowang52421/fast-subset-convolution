"""Executable finite linear circuits for the signed, batched scan and its transpose.

Small n cannot realize the asymptotic tail thresholds.  We therefore also
supply certified test groups using one- and two-bit segments. A local dense
block uses the ordinary bit transform (the finite base case in the proof).
"""
from dataclasses import dataclass
from functools import lru_cache
from .packets import Packets, dot
from .polynomial import multiply


class Circuit:
    def __init__(self, inputs):
        self.inputs = inputs
        self.gates = []
        self.outputs = []

    def form(self, coeffs, indices):
        edges = tuple((a, i) for a, i in zip(coeffs, indices, strict=True) if a)
        if len(edges) == 1 and edges[0][0] == 1:
            return edges[0][1]
        self.gates.append(edges)
        return self.inputs + len(self.gates) - 1

    def run(self, x):
        assert len(x) == self.inputs
        values = list(x)
        for edges in self.gates:
            values.append(sum(a * values[i] for a, i in edges))
        return [values[j] for j in self.outputs]

    def transpose(self, x):
        assert len(x) == len(self.outputs)
        adj = [0] * (self.inputs + len(self.gates))
        for i, a in zip(self.outputs, x, strict=True):
            adj[i] += a
        for j in reversed(range(len(self.gates))):
            a = adj[self.inputs + j]
            for coefficient, i in self.gates[j]:
                adj[i] += coefficient * a
        return adj[:self.inputs]

    def axis(self, row, bit, active, *, transpose, inverse):
        mask = 1 << bit
        for i in active:
            if not i & mask:
                u, v = (i, i | mask) if transpose else (i | mask, i)
                row[u] = self.form((1, -1 if inverse else 1), (row[u], row[v]))


@dataclass(frozen=True)
class Batch:
    ranks: tuple
    width: int
    sign: int
    threshold: int


def hits(x, n, width, sign, threshold):
    out = []
    for a in range(0, n, width):
        length = min(width, n-a)
        bits = (x >> a) & ((1 << length) - 1)
        if sign * (2*bits.bit_count() - length) > threshold:
            out.append(a // width)
    return tuple(out)


def test_groups(n):
    """A finite cover with multi-point and multi-scale recovery for n >= 6."""
    assert n > 0
    if n >= 6 and n % 2 == 0:
        yield Batch((0, 1), 2, -1, 0)
        yield Batch((n-1, n), 2, 1, 0)
        ranks = list(range(2, n-1))
    else:
        ranks = list(range(n+1))
    for sign in (-1, 1):
        group = [j for j in ranks if (2*j < n) == (sign < 0)]
        k = max(1, n // 2)
        for t in range(0, len(group), k):
            yield Batch(tuple(group[t:t+k]), 1, sign, 0)


@lru_cache(None)
def packets(s):
    return Packets(s)


@lru_cache(None)
def batch_circuit(n, spec, transposed, inverse):
    N, k = 1 << n, len(spec.ranks)
    s = (n + spec.width - 1) // spec.width
    code = packets(s)
    plan = Circuit(N*k)
    in_slots = [[i*N+x for i in range(k)] for x in range(N)]
    membership = [hits(x, n, spec.width, spec.sign, spec.threshold) for x in range(N)]
    encoded = []
    for j, block in enumerate(code.encode(k)):
        start = j * spec.width
        local = range(start, min(start + spec.width, n))
        keep = [x for x in range(N) if j in membership[x]]
        arr = []
        for coeffs in block:
            row = [plan.form(coeffs, slots) for slots in in_slots]
            for i in local:
                plan.axis(row, i, range(N), transpose=transposed, inverse=inverse)
            for i in range(n):
                if i not in local:
                    plan.axis(row, i, keep, transpose=transposed, inverse=inverse)
            arr.append(row)
        encoded.append(arr)
    masks = []
    for x in range(N):
        r = x.bit_count()
        if r not in spec.ranks:
            continue
        chosen = membership[x][:k]
        assert len(chosen) == k, (n, spec, x, chosen)
        weights = code.decode(chosen)[spec.ranks.index(r)]
        wires = [row[x] for j in chosen for row in encoded[j]]
        plan.outputs.append(plan.form(weights, wires))
        masks.append(x)
    return plan, tuple(masks)


def ranked_zeta(f, n):
    if n == 0:
        return [list(f)]
    out = [None] * (n+1)
    for spec in test_groups(n):
        plan, masks = batch_circuit(n, spec, True, False)
        v = plan.transpose([f[x] for x in masks])
        for i, rank in enumerate(spec.ranks):
            assert out[rank] is None
            out[rank] = v[i << n:(i+1) << n]
    assert all(row is not None for row in out)
    return out


def recover(channels, n):
    if n == 0:
        return list(channels[0])
    out = [None] * (1 << n)
    for spec in test_groups(n):
        plan, masks = batch_circuit(n, spec, False, True)
        v = plan.run([a for r in spec.ranks for a in channels[r]])
        for x, y in zip(masks, v, strict=True):
            assert out[x] is None
            out[x] = y
    assert all(y is not None for y in out)
    return out


def subset_convolution(f, g):
    N = len(f)
    if N < 1 or N & (N-1) or N != len(g):
        raise ValueError("inputs must have the same positive power-of-two length")
    n = N.bit_length() - 1
    F, G = ranked_zeta(f, n), ranked_zeta(g, n)
    channels = [[0]*N for _ in range(n+1)]
    for x in range(N):
        z = multiply([row[x] for row in F], [row[x] for row in G])
        for j in range(n+1):
            channels[j][x] = z[j]
    return recover(channels, n)


def direct(f, g):
    out = []
    for mask in range(len(f)):
        a, z = mask, 0
        while True:
            z += f[a] * g[mask ^ a]
            if a == 0:
                break
            a = (a - 1) & mask
        out.append(z)
    return out


def adjoint_check(n, spec, x, y):
    p, _ = batch_circuit(n, spec, True, False)
    assert dot(p.run(x), y) == dot(x, p.transpose(y))
