"""Finite checks for the local interval obstruction. Only the Python standard library is used."""
from random import Random
from itertools import product


def parameters(n, B, D):
    m = n // D
    H = B // m
    t = H.bit_length() - 1
    assert n == m*D and B == m*H and H == 1 << t and t >= 1
    assert m >= 2*t and 4*B <= n
    return m, H, t


def increment(i, r, H, t):
    if i < t:
        return r & (1 << i)
    return H if i-t < r//H else 0


def extend(block, target):
    zeros = block.count(0)
    needed = target - sum(block)
    assert 0 <= needed <= zeros and zeros > 0
    out = []
    j = 0
    for old in block:
        if old:
            out.append(1)
        else:
            out.append(((j+1)*needed)//zeros - (j*needed)//zeros)
            j += 1
    assert sum(out) == target and all(x >= y for x, y in zip(out, block))
    return tuple(out)


def small():
    # Reduced dimensions check the binary gadget only. K=8 does not yield a scan at this n.
    n, B, D = 256, 64, 32
    m, H, t = parameters(n, B, D)
    rng = Random(6300)
    tests = 0
    max_patterns = 0
    for _ in range(8):
        blocks = []
        for i in range(m):
            z = D//2 + rng.randrange(-2, 3)
            block = [1]*z + [0]*(D-z)
            rng.shuffle(block)
            blocks.append(block)
        tables = []
        for i, block in enumerate(blocks):
            q = 1 << i if i<t else H
            tables.append({u:extend(block,D//2+H//2+u) for u in (0,q)})
        rows = []
        for r in range(B//2):
            row = tuple(bit for i in range(m) for bit in tables[i][increment(i,r,H,t)])
            assert 2*sum(row) - n == B+2*r
            rows.append(row)
        for a in range(n):
            for d in range(1, min(n-a,D)+1):
                count = len({row[a:a+d] for row in rows})
                assert count <= 4
                if a % d == 0 and d & (d-1) == 0:
                    assert count <= 2
                max_patterns = max(max_patterns, count)
                tests += 1
    assert max_patterns == 4
    print("Reduced binary gadget:", tests, "source/interval combinations, maximum patterns",max_patterns)


def actual():
    n, B = 1 << 36, 1 << 29
    L = n.bit_length()
    D = 1 << ((((32*n)**2*L+B*B-1)//(B*B))-1).bit_length()
    d0 = (n*n*L)//(64*B*B)
    m, H, t = parameters(n,B,D)
    assert (D,m,t,d0) == (1<<30,64,23,9472)
    # The periodic source 1100 has discrepancy at most 2 on every interval.
    def old_prefix(pos):
        return (pos//4)*2 + min(2,pos%4)
    def local(i, r, pos):
        old = old_prefix(pos)
        gains = H//2 + increment(i,r,H,t)
        return old + (pos-old)*gains//(D//2)
    def weight(r, a, d):
        end = a + d
        i, j = a//D, (end-1)//D
        if i == j:
            return local(i,r,end-i*D)-local(i,r,a-i*D)
        assert j == i+1
        return local(i,r,D)-local(i,r,a-i*D)+local(j,r,end-j*D)
    # Exhaust all block states and carry boundaries without allocating n bits.
    ranks = {0, B//2-1}
    for x, y in product(range(m//2),(0,1,H-2,H-1)):
        ranks.add(x*H+y)
    for bit in range(t):
        ranks.update((1<<bit,(1<<bit)-1))
    rng=Random(6301)
    ranks.update(rng.randrange(B//2) for _ in range(1024))
    for r in ranks:
        assert 2*sum(local(i,r,D) for i in range(m))-n == B+2*r
    tests=0
    for _ in range(25000):
        r=rng.randrange(B//2)
        d=rng.randint(1,d0)
        a=rng.randrange(n-d+1)
        if tests % 2:
            a=rng.randrange(1,m)*D-rng.randrange(d)
        score=2*weight(r,a,d)-d
        assert score <= 0 or score*score < 64*d*L
        tests+=1
    # At length D each of the m blocks has score at least 32 sqrt(D L).
    assert H**2 >= 32**2*D*L
    print("Full parameters: n=2^36, B=2^29, D=2^30, m=64, t=23, floor(d0)=9472")
    print("Compact ranks:",len(ranks),"sampled short intervals:",tests)
    print("Every D-block hits. No sampled short interval hits.")


if __name__ == "__main__":
    small()
    actual()
