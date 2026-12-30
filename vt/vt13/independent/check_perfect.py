"""Replay extensions of the 64 logged low-weight exact covers at length 13.

This verifies the supplied list and all its forced extensions. It does
not enumerate the initial covers and does not certify list completeness.
No prices, output hints or parent tables are used.
"""
import hashlib
import re
from collections import Counter, deque
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

N = 13
INPUTS = range(1 << N)
OUTPUTS = range(1 << (N - 1))
LOW = {y for y in OUTPUTS if bin(y).count("1") <= 3}
assert len(LOW) == 299


def grade(x):
    return sum(i + 1 for i in range(N) if (x >> i) & 1) % (N + 1)


classes = [{x for x in INPUTS if grade(x) == i} for i in range(N + 1)]
parents = []
children = [set() for _ in INPUTS]
for y in OUTPUTS:
    bits = format(y, "012b")
    owner = {int(bits[:j] + b + bits[j:], 2) for j in range(N) for b in "01"}
    assert len(owner) == N + 1
    assert {grade(x) for x in owner} == set(range(N + 1))
    parents.append(owner)
    for x in owner:
        children[x].add(y)
assert all(children)
assert {x for x in INPUTS if children[x] & LOW} == {
    x for x in INPUTS if bin(x).count("1") <= 4
}


def extend(core):
    # Each output has a live set of possible owners. Removing a conflicting
    # candidate affects every output of that candidate. A FIFO queue of
    # forced columns gives a different order from the logged search.
    live = [s.copy() for s in parents]
    chosen, occupied, eliminated = set(), set(), set()
    queue = deque()
    impossible = set()

    def add(x):
        assert x not in eliminated and x not in chosen
        assert children[x].isdisjoint(occupied)
        chosen.add(x)
        occupied.update(children[x])
        for y in children[x]:
            for z in parents[y]:
                if z in eliminated:
                    continue
                eliminated.add(z)
                for v in children[z]:
                    live[v].remove(z)
                    if v in occupied:
                        continue
                    if not live[v]:
                        impossible.add(v)
                    elif len(live[v]) == 1:
                        queue.append(v)

    for x in core:
        assert x in INPUTS and bin(x).count("1") <= 4
        add(x)
    assert LOW <= occupied
    assert len(occupied) == sum(len(children[x]) for x in core)
    while queue and not impossible:
        y = queue.popleft()
        if y not in occupied:
            assert len(live[y]) == 1
            add(next(iter(live[y])))
    forced = len(chosen) - len(core)
    if impossible:
        y = min(impossible)
        assert y not in occupied and not live[y]
        assert all(children[x] & occupied for x in parents[y])
        return forced, None, y

    assert len(occupied) == len(OUTPUTS), "genuine branching would be needed"
    assert len(occupied) == sum(len(children[x]) for x in chosen)
    a = grade(next(iter(chosen)))
    assert chosen == classes[a], "non-VT perfect extension found"
    return forced, a, None


def main():
    path = Path(__file__).resolve().parent.parent / "perfect13.log"
    raw = path.read_bytes()
    print("Log SHA-256", hashlib.sha256(raw).hexdigest())
    lines = raw.decode().splitlines()
    assert sum(line.startswith("perfect size=") for line in lines) == 14
    assert sum(" low_selections=64" in line for line in lines) == 1
    seen, grades, sizes = set(), Counter(), Counter()
    failures = 0
    for j, line in enumerate(lines):
        if not line.startswith("core "):
            continue
        m = re.fullmatch(
            r"core (\d+) size (\d+) visits (\d+) branching (\d+) dead (\d+) "
            r"solutions (\d+) words((?: \d+)+)", line
        )
        assert m
        num, size, visits, branches, dead, done = map(int, m.groups()[:6])
        words = tuple(map(int, m[7].split()))
        assert len(words) == len(set(words)) == size
        assert num == len(seen) + 1 and frozenset(words) not in seen
        seen.add(frozenset(words))
        sizes[size] += 1
        forced, a, conflict = extend(words)
        assert branches == 0 and dead == int(a is None) and done == int(a is not None)
        if a is None:
            failures += 1
            print(f"core {num:2} size {size} forced {forced:3} conflict output {conflict}")
        else:
            grades[a] += 1
            assert visits == forced + 1
            assert lines[j + 1] == f"perfect size={size+forced} syndrome={a}"
            print(f"core {num:2} size {size} forced {forced:3} VT {a:2} total {size+forced}")
    assert len(seen) == 64 and failures == 50
    assert grades == Counter(range(N + 1))
    print("Initial sizes and counts", dict(sorted(sizes.items())))
    print("VT residue and cardinality", {i: len(classes[i]) for i in range(N + 1)})
    print("PASS. 64 distinct verified low covers, 50 forced conflicts, 14 forced VT extensions.")
    print("Every residue occurs once. No independent enumeration of the initial covers.")


if __name__ == "__main__":
    main()
