"""Count finished VT13 branches from complete pair.cpp logs, never partial snapshots.

This is an accounting check. It does not certify DFS pruning, the canonical
reduction or the association between executable and logs.
"""
from argparse import ArgumentParser
import hashlib
from math import isfinite
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent.parent / "pending.txt"
BASE_HASH = "f8fdaa9f18748e362cae972e808cf4c1b6038a975d02abf6ca96e293024a769d"
TOTAL, REMAINING = 549064, 122269
HEADER = "id balance original unit forced_nonloop forced_pair graph_fee best_root max_nodes local_minimum"

def require(ok, why):
    if not ok:
        raise ValueError(why)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def baseline():
    require(sha(BASE) == BASE_HASH, "unexpected version of joined589/pending.txt")
    with BASE.open(encoding="ascii") as f:
        require(next(f).strip() == HEADER, "wrong baseline columns")
        rows = {}
        for line in f:
            r = tuple(map(int, line.split()))
            require(len(r) == 10 and 0 <= r[0] < TOTAL and r[0] not in rows,
                    "malformed baseline row")
            rows[r[0]] = r
    require(len(rows) == REMAINING, "wrong baseline size")
    return rows

def jobs(path, rows):
    with path.open(encoding="ascii") as f:
        n = int(next(f, "0"))
        require(0 < n <= len(rows), f"{path} task count")
        tasks = {}
        for line in f:
            i, cap, k = map(int, line.split())
            require(i in rows and i not in tasks, f"{path} unknown or repeated ID {i}")
            require(0 < cap < 2**63 and k == rows[i][-1], f"{path} invalid cap or minimum at {i}")
            tasks[i] = cap
        require(len(tasks) == n, f"{path} expected {n} jobs, got {len(tasks)}")
    return tasks

def scan(dat, log, rows):
    tasks = jobs(dat, rows)
    order = list(tasks)
    n = len(tasks)
    solved, witness, leaves = set(), set(), set()
    count = nodes = deep = leaf_count = stats_at = 0
    seconds = 0
    with log.open(encoding="ascii") as f:
        require(next(f, "").strip() == "Minimum low hole fee 9000000", f"{log} wrong price")
        require(next(f, "").strip() ==
                f"target 3 margin 144462660 assignments 549064 first 0 stop {n} step 1 cap 0 depth 0",
                f"{log} wrong target, budget, count or options")
        for lineno, line in enumerate(f, start=3):
            where = f"{log}:{lineno}"
            fields = line.split()
            require(fields, f"{where} blank record")
            tag = fields.pop(0)
            if tag == "case":
                require(count < n and len(fields) in (15,18), f"{where} invalid case width/count")
                vals = tuple(map(int, fields))
                i,m,v,w,u,a,b,c,g,extra,plans,one,two,full,d,*tail = vals
                require(i == order[count], f"{where} expected ID {order[count]}, got {i}")
                r = rows[i]
                require((m,v,g) == (r[1],r[2],r[6]), f"{where} ID {i} baseline mismatch")
                require(d in (0,1) and 0 < w <= tasks[i] and (d or w == tasks[i]),
                        f"{where} ID {i} invalid completion or fuel")
                require(b == 0 and min(vals) >= 0 and u+c+a+full <= w and
                        (not tail or tail[1] <= w), f"{where} invalid counts or live candidate")
                if a:
                    leaves.add(i)
                if d:
                    solved.add(i)
                count += 1
                nodes += w
                deep += u
                leaf_count += a
            elif tag == "WIT":
                i, left, cost, *labels = map(int, fields)
                require(i in tasks and i not in witness and cost > left >= 0 and labels and
                        labels[0] == 0 and max(labels) < 12288 and min(labels) >= 0,
                        f"{where} malformed or surviving witness")
                witness.add(i)
            elif tag == "stats":
                summary = (f"{count} done {len(solved)} over 0 root 0 nodes {nodes} deep {deep} "
                           f"leaves {leaf_count} live 0 open {count-len(solved)} seconds")
                require(fields[:-1] == summary.split() and count > stats_at, f"{where} inconsistent statistics")
                t = float(fields[-1])
                require(isfinite(t) and t >= seconds and t > 0, f"{where} invalid elapsed time")
                stats_at, seconds = count, t
            elif tag == "PART":
                require(fields == [str(len(solved)), "of", str(n)] and stats_at == count == n,
                        f"{where} missing final stats, incorrect completion or task count")
                require(witness == leaves, f"{where} missing or extraneous WIT")
                require(next(f, None) is None, f"{where} trailing records")
                return tasks, solved, nodes
            else:
                raise ValueError(f"{where} unrecognized or unresolved record {tag}")
    raise ValueError(f"{log} missing PART footer")

def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("pairs", nargs="+", metavar="JOBS=LOG")
    ap.add_argument("--out", type=Path, default=HERE, help="output directory, default beside merge.py")
    ap.add_argument("--no-write", action="store_true", help="validate and summarize only")
    a = ap.parse_args()
    rows = baseline()
    done, seen, caps, inputs = set(), set(), {}, {BASE.resolve()}
    attempts = completions = visits = 0
    print("baseline", BASE_HASH, "pending", len(rows))
    for pair in a.pairs:
        left, right = pair.split("=",1)
        dat, log = Path(left), Path(right)
        inputs.update((dat.resolve(),log.resolve()))
        tasks, solved, nodes = scan(dat,log,rows)
        print(pair, "attempts", len(tasks), "closed", len(solved), "capped", len(tasks)-len(solved),
              "new", len(solved-done), "overlap", len(solved&done), "nodes", nodes)
        print("sha256 dat", sha(dat), "log", sha(log))
        attempts += len(tasks)
        completions += len(solved)
        visits += nodes
        seen.update(tasks)
        done.update(solved)
        for i, cap in tasks.items():
            if i not in solved:
                caps[i] = max(caps.get(i,0),cap)
    remaining = rows.keys()-done
    print("attempts",attempts,"visited IDs",len(seen),"capped only",len(seen-done),
          "untouched",len(rows)-len(seen),"duplicate completions",completions-len(done),"nodes",visits)
    print("new",len(done),"cumulative",TOTAL-len(remaining),"pending",len(remaining))
    if a.no_write:
        return
    targets = [a.out / name for name in ("closed.txt","pending.txt")]
    require(all(p.resolve() not in inputs for p in targets),"would overwrite input or baseline")
    a.out.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=a.out) as temp:
        closed, pending = [Path(temp)/p.name for p in targets]
        closed.write_text("".join(f"{i}\n" for i in sorted(done)),encoding="ascii")
        with pending.open("w", encoding="ascii") as f:
            print(HEADER,file=f)
            for i in sorted(remaining):
                r = rows[i]
                print(*r[:-2],max(r[-2],caps.get(i,0)),r[-1],file=f)
        for p in targets:
            src = Path(temp)/p.name
            print(sha(src),p.name)
            src.replace(p)

if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"merge failed: {exc}")
