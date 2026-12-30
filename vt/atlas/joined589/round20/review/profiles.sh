#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=../../../../vt13/beyond
if [ ! -f "$base/cut/parity.inc" ]; then base=../../../../beyond; fi
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check";rmdir "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O2 -I"$base/cut" profiles.cpp -o "$tmp/check"
"$tmp/check" "$base/cut/o.090-fan.dat" "$base/axis/o.090-589.dat"
