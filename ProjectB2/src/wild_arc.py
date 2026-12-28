"""Full-rank arcs when the characteristic divides the side length.

Use small finite fields with a checked arithmetic table. Indices are base-p
expansion coefficients, low degree first. Arrays hold field element indices,
never real or floating point field approximations. This is a verification
implementation, not a fast subset-convolution implementation.
"""
from itertools import product
import numpy as np


class Field:
    def __init__(self, p, lower):
        # The modulus is X^len(lower) + sum_i lower[i] X^i.
        m = len(lower)
        Q = p**m
        self.p, self.order = p, Q
        self.add = np.empty((Q, Q), np.int64)
        self.mul = np.empty_like(self.add)
        digits = [[(a // p**i) % p for i in range(m)] for a in range(Q)]
        def index(d):
            return sum((v % p) * p**i for i, v in enumerate(d))
        for a, x in enumerate(digits):
            for b, y in enumerate(digits):
                self.add[a,b] = index([i+j for i,j in zip(x,y)])
                z = [0] * (2*m-1)
                for i,u in enumerate(x):
                    for j,v in enumerate(y):
                        z[i+j] += u*v
                for i in reversed(range(m, 2*m-1)):
                    for j,c in enumerate(lower):
                        z[i-m+j] -= z[i]*c
                self.mul[a,b] = index(z[:m])
        self.neg = np.array([index([-x for x in a]) for a in digits])
        self.inv = np.full(Q, -1, np.int64)
        for a in range(1,Q):
            (idx,) = np.flatnonzero(self.mul[a] == 1)
            self.inv[a] = idx

    def power(self, x, k):
        if k < 0:
            assert np.all(np.asarray(x) != 0)
            return self.power(self.inv[x], -k)
        v = np.ones_like(x)
        for _ in range(k):
            v = self.mul[v,x]
        return v

    def matmul(self, x, y):
        n,k = x.shape
        assert k == y.shape[0]
        w = np.zeros((n,y.shape[1]), np.int64)
        for j in range(k):
            w = self.add[w, self.mul[x[:,j,None], y[j]]]
        return w

    def solve(self, a, y):
        n = len(a)
        assert a.shape == (n,n) and y.shape[0] == n
        w = np.column_stack((a, y))
        for i in range(n):
            k = i + np.flatnonzero(w[i:,i])[0]
            if i != k:
                w[[i,k]] = w[[k,i]]
            w[i] = self.mul[self.inv[w[i,i]], w[i]]
            c = self.neg[w[:,i]]
            c[i] = 0
            w = self.add[w, self.mul[c[:,None], w[i]]]
        assert np.array_equal(w[:,:n], np.eye(n, dtype=int))
        return w[:,n:]


def tail_cost(b, digits, h):
    B, a = b-1, b//2
    value = 0
    for i,j in zip(digits[0::2], digits[1::2]):
        k = (i+j) % b
        value += (i+j, B-i+k, 2*B-j-k)[h]
    if len(digits) % 2:
        j = digits[-1]
        k = (j+a) % b
        last = 3*a-j-k if b%2 else 2*a-2-2*(j%a)+j//a
        value += (j,k,last)[h]
    return value


def geometry(b, n, h):
    # Grid index 0 is zero, index 1 is the multiplicative unit.
    B = b-1
    prefix = 0
    for i in range(n):
        u = 1 + ((n-i-1) % 2)
        for tail in product(range(b), repeat=n-i-1):
            ray = (0,)*i + (1,) + tail
            yield ray, prefix + B - int(h<u) + tail_cost(b,tail,h)
        prefix += B*int(h<u)
    yield (0,)*n, prefix


def representatives(F, b, indices, rays, weights, evaluations, caps, roots, losses):
    """Reconstruct one side by increasing weighted degree. Last row = origin."""
    B = b-1
    stop = max(int(max(weights)), int(max(caps + losses)))
    shape = (stop+1, len(rays), len(indices))
    table = np.zeros(shape, np.int64)
    prescribed = np.zeros_like(table)
    for r in range(stop+1):
        base = evaluations * (weights == r)
        if r >= B:
            use = caps < r
            if r%B:
                use[-1] = False
            mon = (weights <= r-B) & (weights % B == r % B)
            A = evaluations[np.ix_(use,mon)]
            rhs = F.add[prescribed[r,use], F.neg[base[use]]]
            coeff = F.solve(A, rhs)
            base = F.add[base, F.matmul(evaluations[:,mon], coeff)]
        table[r] = base
        assert np.array_equal(base[caps < r], prescribed[r,caps < r])
        for j in np.flatnonzero((caps == r) & (losses > 0)):
            if j == len(rays)-1:
                value = np.zeros(len(indices), np.int64)
                for row in table[:r+1,j]:
                    value = F.add[value, row]
                prescribed[r+B,j] = F.neg[value]
            else:
                count = int(losses[j])
                nodes = roots[:count]
                matrix = np.stack([F.power(nodes,k) for k in range(r+count+1)],axis=1)
                values = F.matmul(matrix[:,:r+1], table[:r+1,j])
                prescribed[r+1:r+count+1,j] = F.solve(matrix[:,r+1:], F.neg[values])
    assert not table[np.arange(stop+1)[:,None] > caps+losses].any()
    return table


def formula(F, b, n):
    """Return the ordered monomials, full samples and their interpolation weights."""
    B = b-1
    d = n//2+1
    if not (n>=1 and b>=3 and b%F.p == 0 and (F.order-1) % B == 0
            and (F.order-1)//B >= d+1):
        raise ValueError('requires p | b, all (b-1)st roots and at least d+1 distinct powers')
    powers = {}
    roots = []
    for z in range(1,F.order):
        t = int(F.power(z,B))
        powers.setdefault(t,z)
        if t == 1:
            roots.append(z)
    roots = np.array(roots)
    assert len(roots) == B and roots[0] == 1
    grid = np.r_[0,roots]
    geom = [list(geometry(b,n,h)) for h in range(3)]
    rays = np.array([v for v,_ in geom[0]])
    caps = np.array([[w for _,w in side] for side in geom])
    indices = np.array(list(product(range(b), repeat=n)))
    weights = indices.sum(axis=1)
    for cap in caps:
        costs = [int(cap[-1])] + [i-j for i in cap[:-1] for j in range(B)]
        assert sorted(costs) == sorted(weights.tolist())
    losses = (n+d+1)*B-1-caps.sum(axis=0)
    losses[-1] = (n+d)*B - caps[:,-1].sum()
    assert losses[-1] == B and np.all((losses >= 0) & (losses <= B))
    evaluations = np.ones((len(rays),len(indices)), np.int64)
    for j in range(n):
        pows = np.stack([F.power(grid[rays[:,j]],k) for k in range(b)],axis=1)
        evaluations = F.mul[evaluations,pows[:,indices[:,j]]]
    tables = [representatives(F,b,indices,rays,weights,evaluations,cap,roots,
                              losses if h == 0 else np.zeros_like(losses))
              for h,cap in enumerate(caps)]
    ts = list(powers)[:d+1]
    samples = []
    for t in ts:
        zvals = np.r_[np.tile(F.mul[roots,powers[t]],len(rays)-1),powers[t]]
        rows = np.r_[np.repeat(np.arange(len(rays)-1),B),len(rays)-1]
        forms = []
        for table in tables:
            block = np.zeros((len(indices),len(indices)), np.int64)
            for r in reversed(range(len(table))):
                block = F.add[F.mul[block,zvals[:,None]],table[r,rows]]
            forms.append(block)
        active = np.logical_and.reduce([mat.any(axis=1) for mat in forms])
        if t == 1:
            expected = [j>=m for m in losses[:-1] for j in range(B)] + [False]
            assert np.array_equal(active,expected)
        else:
            assert active.all()
        coeff = int(F.power(F.neg[t],-n))
        for u in ts:
            if u != t:
                coeff = F.mul[coeff,F.mul[u,F.inv[F.add[u,F.neg[t]]]]]
        samples.append((t,coeff,tuple(mat[active] for mat in forms)))
    N = b**n
    length = sum(len(abc[0]) for _,_,abc in samples)
    assert 2*B*length == (n+2)*N*B+(N-1)*(B-1)
    return indices, samples
