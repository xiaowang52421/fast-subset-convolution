"""Matrix roots of a shared, formally graded arithmetic DAG.

Rows are indexed by mixed radix digits, one register per internal gate.
All entries and all cyclotomic regular actions are ordinary integers.
This executable model explicitly allocates the row space of small DAGs.
"""
from dataclasses import dataclass
from functools import lru_cache
from .packets import Algebra, rem_monic


@lru_cache(None)
def cyclotomic(d):
    f = [-1] + [0]*(d-1) + [1]
    for j in range(1, d):
        if d % j:
            continue
        g = cyclotomic(j)
        h = [0]*(len(f) - len(g) + 1)
        for i in reversed(range(len(h))):
            h[i] = f[i+len(g)-1]
            for a, c in enumerate(g):
                f[i+a] -= h[i]*c
        assert not any(f)
        f = h
    return tuple(f)


@lru_cache(None)
def phases(d):
    A = Algebra(cyclotomic(d))
    z = [A.one]
    for _ in range(1, d+1):
        z.append(tuple(rem_monic([0] + list(z[-1]), A.f)))
    assert z[-1] == A.one
    return tuple(A.regular(x) for x in z[:-1])


@dataclass(frozen=True)
class Gate:
    op: str
    left: int
    right: int
    degree: int
    stride: int


class Clocks:
    def __init__(self):
        self.size = 1
        self.gates = []
        self.leaves = 0

    def leaf(self):
        j = self.leaves
        self.leaves += 1
        self.gates.append(Gate("x", j, j, 1, self.size))
        return len(self.gates)-1

    def add(self, a, b):
        d = self.gates[a].degree
        assert d == self.gates[b].degree
        self.gates.append(Gate("+", a, b, d, self.size))
        if d > 1:
            self.size *= d * (len(cyclotomic(d))-1)
        return len(self.gates)-1

    def mul(self, a, b):
        d = self.gates[a].degree + self.gates[b].degree
        self.gates.append(Gate("*", a, b, d, self.size))
        self.size *= d
        return len(self.gates)-1

    def scalars(self, inputs):
        v = []
        for g in self.gates:
            if g.op == "x":
                v.append(inputs[g.left])
            elif g.op == "+":
                v.append(v[g.left] + v[g.right])
            else:
                v.append(v[g.left] * v[g.right])
        return v

    def actions(self, inputs, vector, modulus=None):
        """Return all M_v(inputs) vector, reusing each child's action once."""
        assert len(vector) == self.size and len(inputs) == self.leaves
        vals = []
        for g in self.gates:
            d, stride = g.degree, g.stride
            if g.op == "x":
                z = [inputs[g.left] * x for x in vector]
            elif g.op == "*":
                lo = vals[g.left]
                hi = vals[g.right]
                cutoff = self.gates[g.left].degree
                z = [0]*self.size
                for i in range(self.size):
                    t = (i // stride) % d
                    j = i + stride if t+1 < d else i-(d-1)*stride
                    z[j] = (lo if t < cutoff else hi)[i]
            elif d == 1:
                z = [x+y for x, y in zip(vals[g.left], vals[g.right], strict=True)]
            else:
                table = phases(d)
                width = len(table[0])
                step = d*stride
                x, y = vals[g.left], vals[g.right]
                z = [0]*self.size
                for i in range(self.size):
                    t = (i // stride) % d
                    u = (i // step) % width
                    prev = i - stride if t else i + (d-1)*stride
                    z[i] = x[prev] + sum(a*y[i+(v-u)*step]
                                        for v, a in enumerate(table[t][u]))
            if modulus is not None:
                z = [x % modulus for x in z]
            vals.append(z)
        return vals
