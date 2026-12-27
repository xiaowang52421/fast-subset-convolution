"""Universal erasure packets with one correction polynomial and small weights."""
from math import factorial, prod
from .packets import Algebra, sub, scale, det, exact_quotient, crt_nodes


def modulo(x, d):
    return tuple(a % d for a in x)


def inverse_mod(A, a, d):
    """First column of an integer regular-matrix adjugate, reduced modulo d."""
    M = A.regular(a)
    u = pow(det(M), -1, d)
    v = tuple((u * (-1)**j * det([row[:j]+row[j+1:] for row in M[1:]])) % d
              for j in range(A.r))
    assert modulo(A.mul(a, v), d) == A.one
    return v


class Correction:
    def __init__(self, s, rank=None):
        if s < 1:
            raise ValueError("positive length required")
        self.s = s
        F, self.nodes = crt_nodes(s, rank=rank)
        self.A = A = Algebra(F)
        self.integers = tuple(scale(i, A.one) for i in range(s))
        self.D = d = factorial(s-1)
        self.real_weights = tuple(exact_quotient(d, (-1)**(s-1-i)*factorial(i)*factorial(s-1-i))
                                  for i in range(s))
        if d > 1:
            self.weights = []
            for i, x in enumerate(self.nodes):
                value = A.one
                for j, y in enumerate(self.nodes):
                    if i != j:
                        value = modulo(A.mul(value, sub(x, y)), d)
                self.weights.append(inverse_mod(A, value, d))
            _, numerator = A.reconstruct(self.nodes, self.weights)
            numerator[0] = sub(numerator[0], A.one)
            self.H = [tuple(exact_quotient(x, d) for x in a) for a in numerator]

    def encode(self, poly):
        return self.A.evaluate(poly, self.integers), self.A.evaluate(poly, self.nodes)

    def recover(self, indices, first, second):
        """The ordinary list stores each base coordinate when packing blocks."""
        if not indices or len(set(indices)) != len(indices) or not all(0 <= i < self.s for i in indices):
            raise ValueError("choose distinct indices in range")
        A = self.A
        erased = tuple(sorted(set(range(self.s))-set(indices)))
        ordinary = [scale(self.real_weights[i]*prod(i-j for j in erased), y)
                    for i, y in zip(indices, first, strict=True)]
        _, dy = A.reconstruct([self.integers[i] for i in indices], ordinary)
        if self.D == 1:
            return dy
        selected = [self.nodes[i] for i in indices]
        C = A.factors([self.nodes[i] for i in erased])
        values = [A.mul(A.mul(self.weights[i], factor), y)
                  for i, factor, y in zip(indices, A.evaluate(C, selected), second, strict=True)]
        Q, approx = A.reconstruct(selected, values)
        residue = A.poly_rem(A.poly_mul(dy, self.H), Q)
        return [sub(y, z) for y, z in zip(approx, residue, strict=True)]
