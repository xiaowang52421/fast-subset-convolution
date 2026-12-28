"""Exact polynomial transfer checks. First stage of the paper's network for H<16.

Lists are sparse coefficient maps, and all arithmetic is in (Z/mZ)[T].
The unit series is inverted by Newton iteration on coefficient lists.
"""
from functools import lru_cache
from itertools import combinations, permutations
from .insertion import drop


def add_into(out, p, m, shift=0, sign=1):
    for k, x in p.items():
        j = k + shift
        z = (out.get(j,0) + sign*x) % m
        if z:
            out[j] = z
        else:
            out.pop(j, None)


def mul(p, q, m, length=None):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            if length is None or i+j < length:
                out[i+j] = (out.get(i+j,0) + a*b) % m
    return {i:t for i,t in out.items() if t}


def reciprocal(u, length, m):
    assert u[0] == 1
    g = {0:1}
    k = 1
    while k < length:
        k = min(length, 2*k)
        residual = {0:2 % m}
        add_into(residual, mul(u, g, m, k), m, sign=-1)
        g = mul(g, residual, m, k)
    assert mul(g, u, m, length) == {0:1}
    return g


def permutations_sign(order):
    return (-1)**sum(j < i for a, i in enumerate(order) for j in order[a+1:])


def transfer(size, m, shared=False):
    # Sources [0,size), optionally a common internal vertex, then sinks.
    start = size+int(shared)
    edges = [(i,start+j) for i in range(size) for j in range(size)]
    if shared:
        edges += [(i,size) for i in range(size)]
        edges += [(size,start+j) for j in range(size)]
    mat = [[{} for _ in range(size)] for _ in range(start+size)]
    for i in range(size):
        mat[i][i] = {0:1}
    for e,(i,j) in enumerate(edges):
        for col in range(size):
            add_into(mat[j][col], mat[i][col], m, 1 << e)
    return mat[start:], (1 << len(edges))-1


def det(A, m):
    answer = {}
    for perm in permutations(range(len(A))):
        term = {0:1}
        for row, col in enumerate(perm):
            term = mul(term, A[row][col], m)
        add_into(answer, term, m, sign=permutations_sign(perm))
    return answer


def check_minors(H, m, shared):
    P,D = transfer(H,m,shared)
    count = 0
    for k in range(H+1):
        for rows in combinations(range(H), k):
            for cols in combinations(range(H), k):
                d = det([[P[i][j] for j in cols] for i in rows], m)
                assert d and max(d) <= D and set(d.values()) <= {1,m-1}
                count += 1
    return count


def pol_zeta(t, h, upper, m):
    y = [dict(p) for p in t]
    for i in range(h):
        for x in range(1 << h):
            if bool(x >> i & 1) != upper:
                add_into(y[x], y[x ^ (1 << i)], m)
    return y


@lru_cache(None)
def inverse_data(H, active, m, limit):
    P,D = transfer(H,m)
    k = len(active)
    A = [[P[i][j] for j in active] for i in range(k)]
    d = det(A,m)
    b = min(d)
    sign = d[b]
    assert sign in (1,m-1) and max(d) <= D
    u = {j-b:x*sign%m for j,x in d.items()}
    inverse = reciprocal(u,limit,m)
    adj = []
    for col in range(k):
        row = []
        for i in range(k):
            B = [r[:col]+r[col+1:] for j,r in enumerate(A) if j != i]
            row.append({a:z*sign*(-1)**(col+i)%m for a,z in det(B,m).items()})
        adj.append(row)
    return adj,b,inverse


def solve(H, active, rhs, m, limit):
    if not active:
        assert not any(rhs)
        return []
    adj,b,inverse = inverse_data(H,active,m,limit)
    out = []
    for row in adj:
        y = {}
        for coeff,p in zip(row, rhs[:len(row)], strict=True):
            add_into(y,mul(coeff,p,m),m)
        assert all(b <= j < 2*limit for j in y)
        shifted = {j-b:x for j,x in y.items()}
        out.append(mul(inverse,shifted,m,limit))
    return out


def check_stages(tables, h, stages, r, m, upper, M):
    H = h+stages
    A,D = transfer(H,m)
    assert H <= 3 and M > D*stages
    expected = [pol_zeta(t,h,upper,m) for t in tables]
    counts = []
    for l in range(h,H):
        counts.append(len(tables))
        L = l+1
        nxt = []
        for pos in range(0,len(tables),L):
            block = tables[pos:pos+L]
            for a in range(L-r):
                dest = []
                for x in range(1 << L):
                    p = {}
                    for i,f in enumerate(block):
                        if upper and (x >> i & 1):
                            continue
                        assert len(A[a][i]) == 1
                        e, = A[a][i]
                        add_into(p, f[drop(x,i)], m, shift=e, sign=(-1)**(x >> i & 1))
                    assert max(p,default=0) < 2*M
                    dest.append(p)
                nxt.append(dest)
        tables = nxt
    tables = [pol_zeta(t,H,upper,m) for t in tables]
    for l,total in reversed(list(enumerate(counts,start=h))):
        L = l+1
        nxt = [[None]*(1 << l) for _ in range(total)]
        for x in range(1 << L):
            if x.bit_count() < r:
                continue
            active = tuple(i for i in range(L) if not (x >> i & 1))
            for pos in range(0,total,L):
                start = pos // L*(L-r)
                rhs = [tables[start+a][x] for a in range(L-r)]
                for i,p in zip(active,solve(H,active,rhs,m,2*M),strict=True):
                    if pos+i < total:
                        old = drop(x,i)
                        assert nxt[pos+i][old] is None
                        nxt[pos+i][old] = p
                    else:
                        assert not p
        tables = nxt
    count = 0
    for actual, ref in zip(tables,expected,strict=True):
        for x,p in enumerate(ref):
            if x.bit_count() >= r:
                assert actual[x] == p
                count += 1
    return count
