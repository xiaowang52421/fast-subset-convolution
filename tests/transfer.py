"""Independent checks for the path formula and private order restoration.

The h=2 examples act on all 512 clocks of three internal nodes. We
compare the path product to a bottom-up circuit and then square the
result on every physical and clock coordinate. The restoration and
ancestor identities are also exercised at larger orders without forming
the unmanageably large clock product of a full tree.
"""
from itertools import product
from math import comb
import numpy as np

rng = np.random.default_rng(2026122701)


def apply_unit(data, axis, x, y):
    out = np.zeros_like(data)
    a, b = np.moveaxis(out, axis, 0), np.moveaxis(data, axis, 0)
    a[x] = b[y]
    return out


def ancestor_sum():
    d, h, a, b = 4, 3, 1, 0
    ancestors = (0, 1, 1)
    v = rng.integers(-3, 4, size=(3, 3, 3, d, d))
    count = 0
    for x, y in product(range(d), repeat=2):
        if x == y:
            continue

        def diagonal(data):
            return sum(apply_unit(apply_unit(data, j, a, b), h+k, y, y)
                       for j, k in enumerate(ancestors))

        def off(data):
            return sum(apply_unit(data, h+k, x, y) for k in range(2))

        want = sum(apply_unit(apply_unit(v, j, a, b), h+k, x, y)
                   for j, k in enumerate(ancestors))
        np.testing.assert_array_equal(off(diagonal(v))-diagonal(off(v)), want)
        count += want.size
    print(f"Shared-ancestor clock selectors: {count} entries")


def private_state():
    count, wrong = 0, 0
    for h, layers in product(range(2, 8), range(1, 6)):
        # Noncommuting clock blocks check order and the selected row and column.
        k = 4
        levels = rng.integers(-2, 3, size=(layers, h, h, k, k), dtype=np.int64)
        prod_matrix = np.eye(h*k, dtype=np.int64)
        states = np.zeros((h, k, k), dtype=np.int64)
        states[0] = np.eye(k, dtype=np.int64)
        for level in levels:
            prod_matrix = level.transpose(0, 2, 1, 3).reshape(h*k, h*k) @ prod_matrix
            states = np.einsum('stab,tbc->sac', level, states)
        restored = np.zeros_like(prod_matrix)
        for a in range(h):
            first, last = np.zeros((h,h), dtype=np.int64), np.zeros((h,h), dtype=np.int64)
            first[0,a], last[a,h-1] = 1, 1
            eye = np.eye(k, dtype=np.int64)
            term = np.kron(last, eye) @ prod_matrix @ np.kron(first, eye)
            restored += term
        want = np.kron(np.eye(h, dtype=np.int64), states[h-1])
        np.testing.assert_array_equal(want, restored)
        count += want.size
        wrong += np.count_nonzero(want - term)
    assert wrong > 0
    print(f"Private order registers: {count} entries; keeping one initial state broke {wrong}")


def transfer_two():
    # P_2(v) = (P_2(L) + P_1(L)P_1(R)) + P_2(R).
    # Each of three internal nodes has a 2-state product, then two 2-state sums.
    shape = (2,)*9 + (16,)
    signs = []
    for node in range(3):
        mask = np.indices((2,)*3, dtype=np.int64)
        local_shape = (1,)*(3*node) + (2,)*3 + (1,)*(7-3*node)
        signs.append(tuple((1-2*bit).reshape(local_shape) for bit in mask))

    def gate(data, node, side, parent, child):
        if parent == 1:
            assert child == 1
            return data
        prod_bit, sum_one, sum_two = signs[node]
        if child == 1:
            block = np.where(prod_bit == (1 if side == 0 else -1), data, 0)
            return np.roll(sum_one*np.roll(block, 1, axis=3*node), 1, axis=3*node+2)
        if side == 0:
            return np.roll(np.roll(data, 1, axis=3*node+1), 1, axis=3*node+2)
        return sum_two*data

    def via_path(data):
        out = np.zeros_like(data)
        for j in range(4):
            y = apply_unit(data.reshape(shape[:-1]+(2,)*4), 12-j, 1, 0).reshape(shape)
            node = j//2
            for a in (1, 2):
                lower = gate(y, node, j%2, a, 1)
                out += gate(lower, 2, node, 2, a)
        return out

    def bottom_up(data):
        # Independent row selection, reading from a completed cyclic shift.
        leaves = [(apply_unit(data.reshape(shape[:-1]+(2,)*4), 12-j, 1, 0).reshape(shape),
                   np.zeros_like(data)) for j in range(4)]
        for node in range(3):
            left, right = leaves[2*node:2*node+2]
            prod_bit, sum_one, sum_two = signs[node]
            xy = np.where(prod_bit < 0, np.roll(left[0], 1, axis=3*node),
                          np.roll(right[0], 1, axis=3*node))
            part = np.roll(left[1], 1, axis=3*node+1) + sum_one*xy
            total = np.roll(part, 1, axis=3*node+2) + sum_two*right[1]
            leaves.append((left[0]+right[0], total))
        return leaves[-1][1]

    up = np.array([[int(t & s == t and (t ^ s).bit_count() == 2)
                    for t in range(16)] for s in range(16)])
    count = 0
    for mod in (2, 3, 4, 6, 8, 9, 12, 30, 72, 998244353):
        data = rng.integers(0, mod, size=shape)
        stage = via_path(data)
        np.testing.assert_array_equal(stage, bottom_up(data))
        np.testing.assert_array_equal(via_path(stage) % mod, data @ up.T % mod)
        count += data.size
    print(f"Two-level elementary symmetric tree: {count} entries on 512 independent clocks")


def choose(a, k):
    return comb(a, k) if a >= 0 else (-1)**k * comb(k-a-1, k)


def zeta(v):
    out = v.copy()
    d = 1
    while d < len(out):
        rows = out.reshape(-1, 2*d)
        rows[:, d:] += rows[:, :d]
        d *= 2
    return out


def packed_selector():
    count, sign_checks = 0, 0
    for n in range(1, 10):
        N = 1 << n
        ranks = np.array([i.bit_count() for i in range(N)])
        sign = 1 - 2*(ranks % 2)
        v = rng.integers(-20, 21, size=(n+1, N))
        for b in range(1, min(n+1, 6)+1):
            for a in range(n+1):
                table = np.array([[[sum((-1)**(i-t)*comb(i,t)*choose(r-a,i-h)
                                       for i in range(max(h,t), b))
                                  for h in range(b)] for t in range(b)] for r in range(n+1)])
                rows = np.zeros((b, N), dtype=np.int64)
                span = min(b, n+1-a)
                rows[:span] = v[a:a+span]
                for which in (False, True):
                    labels = sign if which else np.ones(N, dtype=np.int64)
                    uh = np.einsum('nth,tn->hn', table[ranks], rows*labels)
                    # Move a vector polynomial in the reverse order of the
                    # requested degrees, retaining just the aligned final term.
                    work = uh.copy()
                    for i in range(n):
                        arr = work.reshape(b, -1, 2, 1 << i)
                        arr[:-1, :, 1] += arr[1:, :, 0]
                    out = labels*zeta(work[0])
                    for t in range(span):
                        wanted = labels*zeta(labels*rows[t])
                        mask = ranks == a+t
                        np.testing.assert_array_equal(out[mask], wanted[mask])
                        if which:
                            sign_checks += int(mask.sum())
                        else:
                            count += int(mask.sum())
    print(f"Global consecutive-rank combination: {count} zeta, {sign_checks} inverse entries")


if __name__ == "__main__":
    ancestor_sum()
    private_state()
    transfer_two()
    packed_selector()
