#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
p=${1:-../../vt/vt13/beyond/axis/o.090-589.dat}
export OMP_DYNAMIC=FALSE OMP_NUM_THREADS=${OMP_NUM_THREADS:-3} OMP_WAIT_POLICY=PASSIVE LC_ALL=C
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
date
g++ -std=c++17 -O3 -march=native -fopenmp count.cpp -o "$b/cover"
"$b/cover" together.txt < "$p" >"$b/c.log"
cmp count.log "$b/c.log"
echo 'PASS 28759 positive minima replayed exactly'
date
g++ -std=c++17 -O3 -march=native -fopenmp audit_two.cpp -o "$b/replay"
"$b/replay" >replay.log
diff -q <(grep '^core ' audit_two.log|sort) <(grep '^core ' replay.log|sort)
diff -q <(grep '^total ' audit_two.log|cut -d' ' -f1-4) <(grep '^total ' replay.log|cut -d' ' -f1-4)
tail -1 replay.log
echo 'PASS audit_two full replay agrees'
date
