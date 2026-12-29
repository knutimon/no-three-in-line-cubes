#!/bin/sh
# Run from this directory. Requirements: Python >= 3.8 and a C++17 compiler.
set -eu
export LC_ALL=C
d=$(mktemp -d "${TMPDIR:-/tmp}/cube.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
cxx=$(command -v "${CXX:-c++}")
"$cxx" -std=c++17 -O3 triples.cpp -o "$d/triples"
"$cxx" -std=c++17 -O3 count.cpp -o "$d/count"
"$d/count" > "$d/counts.txt"
diff -u counts.txt "$d/counts.txt"
for p in 11 13 17 19 23 29 37 43 53 59; do
    python3 generate.py "$p" "$d/points.csv"
    n=$((p+2*(p/11)+1))
    test "$(wc -l < "$d/points.csv")" -eq "$(awk -v p="$p" '$1==p {print $8}' counts.txt)"
    "$d/triples" "$n" "$d/points.csv"
done
echo 'Negative control with unequal spacing'
printf '0,0,0\n1,2,3\n3,6,9\n0,0,1\n' > "$d/bad.csv"
rc=0
"$d/triples" 10 "$d/bad.csv" || rc=$?
test "$rc" -eq 1
