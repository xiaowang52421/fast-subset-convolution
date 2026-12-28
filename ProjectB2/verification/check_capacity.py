"""Finite checks of the capacity formula in Section 6 of the scratch-space note."""


def optimum(b, s, layers):
    best = {0: 0}
    for i in range(layers + 1):
        nxt = {}
        for last, score in best.items():
            free = s - (b - 1) * last
            bound = free // (b - 1) if i < layers else 0
            for k in range(bound + 1):
                c = (free - k * (b - 1)) // b
                nxt[k] = max(nxt.get(k, -1), score + c + k)
        best = nxt
    return best[0]


def schedule(b, s, layers):
    g, r = divmod(s, b)
    side = (layers + 1) // 2 if r == b - 1 else 0
    m = (layers + 1) * g + side
    if m == 0:
        return 0
    # All standard basis vectors are columns of one integer matrix.
    import numpy as np
    d = b * m
    a = np.arange(1, b*b+1, dtype=np.int64).reshape(b, b)
    a[-1] = a[0]
    slots = np.eye(d+s, d, dtype=np.int64)
    free = [slice(d+i*b, d+(i+1)*b) for i in range(g)]
    extra = slice(d+g*b, d+s)
    result = []
    first = []
    second = []
    for stage in range(layers + 1):
        erase = []
        for i in range(g):
            start = (stage*g+i)*b
            x = slice(start, start+b)
            assert not np.any(slots[free[i]])
            slots[free[i]] += a @ slots[x]
            result.append(free[i])
            free[i] = x
            erase.append(x)
        j = stage // 2
        add_last = False
        if j < side:
            z = (g*(layers+1)+j)*b
            old = slice(z, z+b-1)
            if stage % 2 == 0:
                assert not np.any(slots[extra])
                slots[extra] += a[:-1] @ slots[z:z+b]
                first.append(extra)
                second.append(z+b-1)
                add_last = True
            else:
                erase.append(old)
                extra = old
        if stage < layers:
            for loc in erase:
                slots[loc] = 0
            if add_last:
                slots[z+b-1] *= a[-1,-1]
                slots[z+b-1] += a[-1,:-1] @ slots[old]
    rows = [slots[x] for x in result]
    for x, y in zip(first, second, strict=True):
        rows.extend((slots[x], slots[y:y+1]))
    assert np.array_equal(np.vstack(rows), np.kron(np.eye(m, dtype=np.int64), a))
    return d


def main():
    count = bases = 0
    for b in range(2, 13):
        for s in range(0, 41):
            for layers in range(13):
                g, r = divmod(s, b)
                expected = (layers + 1)*g + (r == b-1)*((layers+1)//2)
                assert optimum(b, s, layers) == expected
                count += 1
                if b <= 5 and s <= 12 and layers <= 6:
                    bases += schedule(b, s, layers)
    print(f"capacity: {count} dynamic optima and {bases} basis vectors passed")


if __name__ == "__main__":
    main()
