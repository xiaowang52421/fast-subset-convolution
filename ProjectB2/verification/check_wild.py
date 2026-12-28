"""Check all coefficients over the finite fields used in the wild box tests."""
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from wild_arc import Field, formula


def verify(F, b, n):
    index, samples = formula(F,b,n)
    N = len(index)
    total = 0
    value = np.zeros((N,N,N), np.int64)
    counts = []
    for t,c,(x,y,z) in samples:
        counts.append(len(x))
        total += len(x)
        for u,v,w in zip(x,y,z):
            uv = F.mul[F.mul[c,u[:,None]],v]
            value = F.add[value,F.mul[uv[:,:,None],w]]
    expected = np.all(index[:,None,None,:]+index[None,:,None,:]+index[None,None,:,:] == b-1,
                      axis=-1)
    assert np.array_equal(value, expected)
    assert 2*(b-1)*total == (n+2)*N*(b-1)+(N-1)*(b-2)
    print(f'F{F.order} b={b} n={n} per_sample={counts} length={total} coefficients={N**3}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    fields = [Field(3,(1,0)), Field(2,(1,1,0,0)), Field(5,(2,0)), Field(3,(2,1,0,0))]
    for i,b,sizes in [(0,3,[1,2,3,4]), (1,4,[1,2,3]), (2,5,[1,2]),
                      (1,6,[1,2]), (3,6,[1,2]), (3,9,[1,2])]:
        for n in sizes:
            verify(fields[i],b,n)
