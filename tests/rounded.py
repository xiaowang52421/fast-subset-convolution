"""Independent finite tests of rounded formal degrees and identity padding.

True degrees live in a truncated polynomial ring. The last experiment
executes a lifted pencil on every clock row; no interpolation over a
residue field is used.
"""
from bisect import bisect_left
from math import prod

import numpy as np
from sympy import factorint

from src.clocks import phases

rng = np.random.default_rng(2026122704)


def check_buckets():
    mismatches, collisions, overshoots, omissions, cases = 0, 0, 0, 0, 0
    for n in (1, 3, 7, 16, 33, 65, 127, 512, 1025):
        K = max(1, (n-1).bit_length())
        grid = [1]
        while grid[-1] <= 8*n:
            d = grid[-1]
            grid.append(d+d//K+1)
        for x in range(1, 8*n+1):
            tau = grid[bisect_left(grid, x)]
            assert (tau-1)*K < (K+1)*x and x <= tau <= x+x//K
        for u in sorted({1, min(n, 7), min(n, 19), min(n, 39)}):
            # Keep true degrees above u here so even actual omissions are tested.
            # Use very small integers mod 72 to allow a direct convolution oracle.
            for _ in range(4):
                a = rng.integers(1, 72, size=n, dtype=np.int64)
                wanted = np.zeros(u+1, dtype=np.int64)
                wanted[0] = 1
                for x in a:
                    wanted[1:] = (wanted[1:]+wanted[:-1]*x) % 72
                leaves = 1 << (n-1).bit_length()
                one = np.array([1], dtype=np.int64)
                nodes = [{0: one, 1: np.array([0, x], dtype=np.int64)}
                         for x in np.pad(a, (0, leaves-n))]
                level = 0
                while len(nodes) > 1:
                    level += 1
                    next_level = []
                    for left, right in zip(nodes[::2], nodes[1::2], strict=True):
                        out = {}
                        for s, p in left.items():
                            for t, q in right.items():
                                z = s+t
                                d = grid[bisect_left(grid, z)] if s and t else z
                                r = np.convolve(p, q) % 72
                                if d > 4*u:
                                    omissions += 1
                                    assert not r[:u+1].any()
                                    continue
                                nz = np.flatnonzero(r)
                                if nz.size:
                                    assert d * K**level <= int(nz[0]) * (K+1)**level
                                    assert nz[-1] <= d
                                if d in out:
                                    collisions += 1
                                    if len(out[d]) < len(r):
                                        out[d] = np.pad(out[d], (0, len(r)-len(out[d])))
                                    out[d][:len(r)] += r
                                    out[d] %= 72
                                else:
                                    out[d] = r
                                overshoots += int(d > z)
                        next_level.append(out)
                    nodes = next_level
                exact, wrong = np.zeros_like(wanted), np.zeros_like(wanted)
                for d, p in nodes[0].items():
                    exact[:min(len(p), u+1)] += p[:u+1]
                    if d <= u:  # deliberately wrong cut
                        wrong[:min(len(p), u+1)] += p[:u+1]
                np.testing.assert_array_equal(exact % 72, wanted)
                mismatches += np.count_nonzero((wrong-wanted) % 72)
                cases += 1
    assert min(overshoots, collisions, omissions, mismatches) > 0
    print(f"Rounded degrees: {cases} trees, {overshoots} strict roundings, "
          f"{omissions} omitted terms; cutoff u broke {mismatches} entries")


def column_star(source, targets, size):
    # All states in the given block(s) are available. Split as in Appendix D.
    out = np.zeros((size, size), dtype=np.int64)
    targets = list(targets)
    if source in targets:
        targets.remove(source)
        out[source, source] = 1
    sizes = [1 << k for k in range(len(targets).bit_length()) if len(targets) >> k & 1]
    if sizes and 2*sizes[-1] > size:
        half = sizes.pop()//2
        sizes += [half, half]
    for length in sizes:
        part, targets = targets[:length], targets[length:]
        unused = sorted(set(range(size)) - {source} - set(part))[:length-1]
        subset = [source, *unused, *part]
        assert len(subset) == 2*length
        lift = np.array([[0, 0], [1, 0]], dtype=np.int64)
        spread = np.array([[1, 0], [1, 0]], dtype=np.int64)
        for _ in range(length.bit_length()-1):
            lift = np.kron(lift, spread)
        out[np.ix_(subset, subset)] += lift
    return out


def check_phases():
    total, folded, mixed = 0, 0, 0
    for s in range(2, 49):
        factors = [(int(p), int(p)**int(a)) for p, a in factorint(s).items()]
        dims = [q-q//p for p, q in factors]
        generator = np.eye(1, dtype=np.int64)
        for _, q in factors:
            generator = np.kron(generator, np.array(phases(q)[1], dtype=np.int64))
        power = np.eye(prod(dims), dtype=np.int64)
        for a in range(s):
            combined = np.eye(1, dtype=np.int64)
            for (p, q), dim in zip(factors, dims, strict=True):
                b = q//p
                local = np.zeros((dim, dim), dtype=np.int64)
                inputs, outputs = set(), set()
                for source in range(dim):
                    target = (source+a) % q
                    if target < dim:
                        local[target, source] = 1
                    else:
                        original, residue = source % b, target % b
                        assert original not in inputs and residue not in outputs
                        inputs.add(original)
                        outputs.add(residue)
                        states = sorted({i for i in range(dim) if i % b in (original, residue)})
                        support = [i for i, x in enumerate(states) if x % b == residue]
                        local[np.ix_(states, states)] -= column_star(
                            states.index(source), support, len(states))
                        folded += 1
                np.testing.assert_array_equal(local, phases(q)[a % q])
                combined = np.kron(combined, local)
            np.testing.assert_array_equal(combined, power)
            if a and len(factors) > 1:
                mixed += 1
            power = power @ generator
            total += 1
        np.testing.assert_array_equal(power, np.eye(len(power), dtype=np.int64))
    print(f"Cyclotomic actions: {total} phases, {folded} stars, {mixed} mixed nonzero exponents")


def check_pencil():
    # D=8, u=2, two physical bits. Four registers for product, lift 1,
    # lift 2 and final addition (the last includes the cyclotomic digit).
    D = 8
    shape = (2, D, D, D, 4, 3, 2, 2)
    phase = np.array(phases(D), dtype=np.int64)
    total = omitted = 0

    def raise_bit(v, j):
        r = np.zeros_like(v)
        np.moveaxis(r, j, -1)[..., 1:, 0, 1] = np.moveaxis(v, j, -1)[..., :-1, 0, 0]
        np.moveaxis(r, j, -1)[..., 1:, 1, 1] = np.moveaxis(v, j, -1)[..., :-1, 1, 0]
        return r

    def padded(v, child, d, axis, include):
        def tail(w):
            r = np.zeros_like(w)
            np.moveaxis(r, axis, 0)[d:] = np.moveaxis(w, axis, 0)[d:]
            return np.roll(r, 1, axis)

        r = child.copy()
        np.moveaxis(r, axis, 0)[d:] = 0
        r = np.roll(r, 1, axis)
        if not include:
            return r
        diag = np.zeros(D, dtype=np.int64)
        diag[d:] = np.arange(D-d)
        diag[0] = D-d
        diag = diag.reshape((1,)*axis+(D,)+(1,)*(v.ndim-axis-1))
        constant = diag*tail(v)-tail(diag*v)
        np.testing.assert_array_equal(constant, tail(v))
        return r+constant

    def stage(v, keep):
        x, y = raise_bit(v, 6), raise_bit(v, 7)
        multiply = np.stack([y[1], x[0]])
        left = padded(v, x+y, 1, 1, keep)
        right = padded(v, multiply, 2, 2, keep)
        return np.roll(left, 1, axis=3)+np.einsum("tab,ijktbrxy->ijktarxy", phase, right)

    for mod in (2, 3, 4, 6, 8, 9, 12, 30, 72, 998244353):
        v = rng.integers(0, mod, size=shape, dtype=np.int64)
        ans = v
        for j in (6, 7):
            ans = (ans + raise_bit(ans, j)) % mod
        a, b = v, v
        for _ in range(D):
            a, b = stage(a, True) % mod, stage(b, False) % mod
        np.testing.assert_array_equal((v+a) % mod, ans)
        omitted += np.count_nonzero((v+b-ans) % mod)
        total += ans.size
    assert omitted
    print(f"Lifted order-8 pencil: {total} entries over {prod(shape[:5])} independent rows; "
          f"omitting constants broke {omitted}")


if __name__ == "__main__":
    check_buckets()
    check_phases()
    check_pencil()
