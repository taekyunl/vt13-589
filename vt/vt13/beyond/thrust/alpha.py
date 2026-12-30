"""Independent n=13 lower bounds on missing weight-two outputs.

Run with Python 3.10+ and assertions enabled. Only reads existing data.
The first component bounds missing *nonadjacent* pairs. The second
bounds missing outputs of weight two, including those with adjacent ones.
Both are necessary conditions, not an existence test.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPAN = HERE.parent / "span"
HOLE = 8192


@lru_cache(None)
def bounds(E, R, d, d0, alpha):
    """E residual nonloops, R residual loops, d odd degrees, d0 odd with no
    available loop, alpha independent-set number of the available loop path.
    """
    assert 0 <= E <= 55 and 0 <= alpha <= R <= 11
    assert 0 <= d0 <= d <= 11 and d % 2 == 0 and d - d0 <= R
    assert d0 <= 11 - R and d <= 2 * E
    nonloop = total = E + R + 1
    for h in range(max(0, d0 - d // 2), E + 1):
        if h >= total:
            break
        # Vertices with two equal labels consume one loop and one edge.
        # The greatest possible such count minimizes extra missing loops.
        b = min(R, E - h)
        c = b - (b + h - E) % 3
        if c < 0 or 2 * (c + h) < d:
            continue
        nonloop = min(nonloop, h)
        total = min(total, h + max(0, R - c - alpha))
    assert 0 <= nonloop <= total <= E + R
    return nonloop, total


def erase(x):
    s = format(x, "013b")
    return {int(s[:j] + s[j + 1:], 2) for j in range(13)}


def labels(x):
    # Zero-based positions of ones, shifted by the number of earlier ones.
    return tuple(i - j for j, i in enumerate(k for k in range(13) if (x >> k) & 1))


def reverse(x):
    return int(f"{x:013b}"[::-1], 2)


def verify_geometry():
    # Compare compressed-label deletion with actual binary deletion.
    for x in range(8192):
        a = labels(x)
        if len(a) in (2, 3, 4, 5):
            lower = {labels(y) for y in erase(x) if y.bit_count() == len(a) - 1}
            assert lower == {a[:j] + a[j + 1:] for j in range(len(a))}
    # Independent sets of the actual 11 parents with three consecutive ones.
    pure = [7 << j for j in range(11)]
    clash = []
    for i, j in combinations(range(11), 2):
        bad = bool(erase(pure[i]) & erase(pure[j]))
        assert bad == (j == i + 1)
        if bad:
            clash.append((1 << i) | (1 << j))
    assert len(clash) == 10
    # Compute alpha both by a path recurrence and exhaustive subset search.
    path = [0] * 2048
    for mask in range(2048):
        path[mask] = max(path[mask >> 1], (mask & 1) + path[mask >> 2])
        sub = mask
        best = 0
        while sub:
            if all(sub & p != p for p in clash):
                best = max(best, sub.bit_count())
            sub = (sub - 1) & mask
        assert path[mask] == best
    return path


def assignments():
    """Choose the largest free unit output first, then sort by balance and
    lexicographic labels, exactly the indexing convention of span/base.log.
    """
    v = list(map(int, (HERE.parent / "axis/o.090-589.dat").read_text().split()))
    budget, price, fee = v[0], v[1:4097], v[4097:]
    assert budget == 144462660 and len(fee) == 8192 and fee[0] == 0
    reserve = min(price[y] for y in range(4096) if y.bit_count() <= 3)
    assert reserve == 9000000 and min(fee) >= 0
    options = [[] for _ in range(12)]
    rev = {HOLE: HOLE}
    for i, j in combinations(range(13), 2):
        x = (1 << i) | (1 << j)
        if x in (5, reverse(5)):
            continue
        rev[x] = reverse(x)
        units = (1 << i) | (1 << (j - 1))
        assert units == sum(y for y in erase(x) if y.bit_count() == 1)
        edges = sum(1 << y for y in erase(x) if y.bit_count() == 2)
        options[j - 1].append((x, i, units, edges, fee[x]))
    result = []
    row = [HOLE] * 12

    def visit(unfilled, taken, value, quota):
        if value < 0:
            return
        if not unfilled:
            if row <= [rev[v] for v in reversed(row)]:
                result.append((value, tuple(row)))
            return
        k = unfilled.bit_length() - 1
        row[k] = HOLE
        visit(unfilled ^ (1 << k), taken,
              value - price[1 << k] + (reserve if quota else 0), max(0, quota - 1))
        for x, i, units, edges, cost in options[k]:
            if unfilled & units == units and not taken & edges:
                row[i] = row[k] = x
                visit(unfilled ^ units, taken | edges, value - cost, quota)

    visit(4095, 0, budget - 3 * reserve, 3)
    result.sort()
    assert len(result) == 549064
    assert all(a < b for a, b in zip(result, result[1:]))
    return result


def event_lists():
    rows = (HERE.parent / "cut/o.090-fan.dat").read_text().splitlines()
    assert int(rows[0]) == len(rows) - 1 == 251
    weights = []
    sets = []
    for row in rows[1:]:
        w, size, *members = map(int, row.split())
        assert len(set(members)) == size
        weights.append(w)
        sets.append(set(members))
    options = {x: erase(x) for x in range(8192) if x.bit_count() in (0, 2)}
    options.update({HOLE + (1 << i): {1 << i} for i in range(12)})
    active = {x: [i for i, f in enumerate(sets) if len(ball & f) % 2]
              for x, ball in options.items()}
    return weights, active


@lru_cache(None)
def check_bounds(E, R, d, d0, alpha):
    # Independent verification by enumerating triangles t, repeated labels
    # c and all-equal labels s, without maximizing c or using modular arithmetic.
    pairs = []
    for t in range(E // 3 + 1):
        for c in range(min(E - 3 * t, R) + 1):
            h = E - 3 * t - c
            if 2 * (c + h) < d + 2 * max(0, c - (d - d0)):
                continue
            for s in range(min(alpha, R - c) + 1):
                pairs.append((h, h + R - c - s))
    expected = tuple(min(column) for column in zip(*pairs))
    assert bounds(E, R, d, d0, alpha) == expected
    return expected


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    path = verify_geometry()
    signatures = {}
    for x in range(8192):
        if x.bit_count() != 2:
            continue
        edges = loops = odds = 0
        for y in erase(x):
            if y.bit_count() != 2:
                continue
            u, v = labels(y)
            if u == v:
                loops |= 1 << u
            else:
                edges += 1
                odds ^= (1 << u) | (1 << v)
        signatures[x] = edges, loops, odds
    closed = set()
    money = []
    weights, active = event_lists()
    for name in ("base", "focus", "extend", "retry", "four"):
        with (SPAN / (name + ".log")).open() as file:
            for line in file:
                if not line.startswith("case "):
                    continue
                fields = line.split()
                idx = int(fields[1])
                if name == "base":
                    assert idx == len(money)
                    money.append(int(fields[2]))
                assert int(fields[2]) == money[idx]
                if fields[-1] == "1":
                    assert idx not in closed
                    closed.add(idx)
    assert len(money) == 549064
    assert len(closed) == 184619
    hist = [Counter() for _ in range(6)]
    (all_h, all_total, all_both, open_h, open_total, open_both) = hist
    original = (SPAN / "units.dat").read_bytes()
    assert len(original) == 549064
    with (HERE / "units.txt").open() as remaining:
        for idx, (initial, row) in enumerate(assignments()):
            x2 = set(row) - {HOLE}
            missed = [HOLE + (1 << i) for i, a in enumerate(row) if a == HOLE]
            assert original[idx] == len(missed)
            counts = Counter(i for x in (0, *x2, *missed) for i in active[x])
            charge = sum(weights[i] * (n // 2) for i, n in counts.items())
            assert initial - charge == money[idx]
            E, used, odd = 55, 0, 0
            for x in x2:
                edges, loops, odds = signatures[x]
                assert not used & loops
                E -= edges
                used |= loops
                odd ^= odds
            available = 2047 ^ used
            h, total = check_bounds(E, available.bit_count(), odd.bit_count(),
                                    (odd & used).bit_count(), path[available])
            all_h[h] += 1
            all_total[total] += 1
            all_both[len(missed) + total] += 1
            if idx in closed:
                continue
            record = list(map(int, next(remaining).split()))
            assert record[:2] == [idx, money[idx]] and record[3] == len(missed)
            assert record[4:] == sorted(x2) + missed
            open_h[h] += 1
            open_total[total] += 1
            open_both[len(missed) + total] += 1
        assert next(remaining, None) is None
    print("11 triple parents, 10 collisions, 2048 loop masks checked")
    print("549064 balances matched, 364445 pending assignments matched")
    print("distinct parameter tuples cross-checked", check_bounds.cache_info().currsize)
    for tag, counts in zip(("all h", "all H2", "all H1+H2",
                            "pending h", "pending H2", "pending H1+H2"), hist):
        print(tag, sum(counts.values()), sorted(counts.items()))
    assert sum(open_h.values()) == 364445 and open_h[0] == 323024


if __name__ == "__main__":
    main()
