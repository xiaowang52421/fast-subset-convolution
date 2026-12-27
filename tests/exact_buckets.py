"""Count all rounded-degree paths over the integers, using no moduli or RNG.

Run with Python 3.10 or newer. Each coefficient counts distinct selected
leaf sets. The oracle for true degree t is simply binomial(n, t).
"""

from bisect import bisect_left
from math import comb


def check_tree(n, u):
    k = max(1, (n - 1).bit_length())
    grid = [1]
    # A merge sees two surviving buckets of formal degree at most 4u.
    while grid[-1] < 8 * u:
        x = grid[-1]
        grid.append(x + x // k + 1)

    # Keys are (formal degree, true degree). Padding leaves are constant.
    live = [
        {(0, 0): 1, (1, 1): 1} if i < n else {(0, 0): 1}
        for i in range(1 << (n - 1).bit_length())
    ]
    depth = discarded = 0
    while len(live) > 1:
        new = []
        depth += 1
        lower_scale, upper_scale = k**depth, (k + 1)**depth
        for left, right in zip(live[::2], live[1::2], strict=True):
            out = {}
            for (a, sa), la in left.items():
                for (b, sb), lb in right.items():
                    d = grid[bisect_left(grid, a + b)] if a and b else a + b
                    t = sa + sb
                    assert t <= d and d * lower_scale <= t * upper_scale
                    if d > 4 * u:
                        assert t > u
                        discarded += 1
                        continue
                    out[d, t] = out.get((d, t), 0) + la * lb
            new.append(out)
        live = new

    got = [0] * (u + 1)
    reach = [0] * (u + 1)
    wrong = [0] * (u + 1)
    for (d, t), count in live[0].items():
        if t <= u:
            got[t] += count
            reach[t] += 1
            if d <= u:  # Negative control: truncate by formal degree alone.
                wrong[t] += count
    wanted = [comb(n, t) for t in range(u + 1)]
    assert got == wanted, (n, u, got, wanted)
    split_orders = sum(x > 1 for x in reach)
    errors = sum(x != y for x, y in zip(wrong, wanted, strict=True))
    return split_orders, discarded, errors


def main():
    cases = split_orders = discarded = errors = 0
    for n in range(1, 130):
        bounds = {1, min(n, 2), min(n, 11), min(n, 23), max(1, n // 2), n}
        for u in sorted(bounds):
            splits, cuts, failures = check_tree(n, u)
            cases += 1
            split_orders += splits
            discarded += cuts
            errors += failures
    assert (cases, split_orders, discarded) == (728, 12323, 454302)
    assert errors > 0
    print(f"Integer path counts: {cases} trees, {split_orders} split orders, "
          f"{discarded} discarded merges, {errors} wrong-cutoff mismatches")


if __name__ == "__main__":
    main()
