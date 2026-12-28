"""Check both critical-width schedules on bases, retaining every parameter coefficient."""
from sympy import Poly, expand, symbols, ZZ


def execute(A, data, paired):
    b = len(A)
    m = len(data)
    slots = [x for block in data for x in block] + [0] * (b - 1)
    scratch = list(range(b * m, len(slots)))
    readout = []
    layers = 0
    k = 0
    while k < m:
        assert all(slots[j] == 0 for j in scratch)
        x = list(range(b * k, b * (k + 1)))
        for i, dst in enumerate(scratch):
            slots[dst] += sum(A[i][j] * slots[x[j]] for j in range(b))
        readout.extend(scratch)
        if paired and k + 1 < m:
            for j in range(b):
                slots[x[j]] *= A[-1][j]
            layers += 1
            slots[x[-1]] += sum(slots[j] for j in x[:-1])
            readout.append(x[-1])
            v = list(range(b * (k + 1), b * (k + 2)))
            for dst in x[:-1]:
                slots[dst] += slots[v[-1]]
            dest = x[:-1] + [v[-1]]
            for i, dst in enumerate(dest):
                slots[dst] *= A[i][-1]
            layers += 1
            for i, dst in enumerate(dest):
                slots[dst] += sum(A[i][j] * slots[v[j]] for j in range(b - 1))
            readout.extend(dest)
            scratch = v[:-1]
            k += 2
        else:
            slots[x[-1]] *= A[-1][-1]
            layers += 1
            slots[x[-1]] += sum(A[-1][j] * slots[x[j]] for j in range(b - 1))
            readout.append(x[-1])
            scratch = x[:-1]
            k += 1
        if k < m:
            for j in scratch:
                slots[j] = 0
            layers += 1
        assert sorted(readout + scratch + list(range(b * k, b * m))) == list(range(len(slots)))
    expected = m + (m + 1) // 2 - 1 if paired else 2 * m - 1
    assert layers == expected
    return [slots[j] for j in readout]


def main():
    schedules = bases = nonzero = compared = 0
    for b in range(2, 6):
        params = symbols(f"a0:{b*b}")
        A = [params[j*b:(j+1)*b] for j in range(b)]
        for m in range(1, 7):
            for paired in (False, True):
                schedules += 1
                for col in range(b * m):
                    bases += 1
                    data = [[int(i * b + j == col) for j in range(b)] for i in range(m)]
                    values = execute(A, data, paired)
                    for f, value in enumerate(values):
                        compared += 1
                        k, i = divmod(f, b)
                        direct = sum(A[i][j] * data[k][j] for j in range(b))
                        error = expand(value - direct)
                        residual = 0
                        if paired and k % 2 and i != b - 1:
                            residual = A[i][-1] * A[-1][i] * data[k-1][i]
                        assert expand(error - residual) == 0
                        if error != 0:
                            poly = Poly(error, *params, domain=ZZ)
                            assert poly.total_degree() == 2 and poly.coeffs() == [1]
                            assert not poly.set_modulus(2).is_zero
                            nonzero += 1
    assert nonzero == sum((b-1)*(m//2) for b in range(2,6) for m in range(1,7))
    print(f"critical width: {schedules} schedules, {bases} basis runs, {compared} entries, "
          f"{nonzero} quadratic residuals nonzero also in characteristic two")


if __name__ == "__main__":
    main()
