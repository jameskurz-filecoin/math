#!/usr/bin/env bash
# Run from the project root. No external downloads. Requires nauty built for
# geng with its default single-word 32-bit objects, C++17, Python + NetworkX.
set -euo pipefail
N=${NAUTY:-/tmp/nauty2_8_9}
D=$(mktemp -d)
echo "Scratch directory $D"
C=${CXX:-clang++}
S=scripts/codex_round11
"$C" -std=c++17 -O3 "${S}_quartic.cpp" -o "$D/solve"
"$C" -std=c++17 -O3 "${S}_line.cpp" -o "$D/line"
"$C" -std=c++17 -O3 -DWORDSIZE=32 -DMAXN=WORDSIZE -I"$N" "${S}_snarks.cpp" \
   "$N"/{nautyW1,nautilW1,naugraphW1,schreier,naurng}.o -o "$D/snarks"
for n in {4..18..2}; do
  "$N/geng" -C -d3D3 "$n" >"$D/c$n.g6"
  "$D/line" <"$D/c$n.g6"
done
for i in {0..3}; do
  "$N/geng" -C -d3D3 20 "$i/4" >"$D/c20_$i.g6"
  "$D/line" <"$D/c20_$i.g6"
done
"$D/snarks" 18 <"$D/c18.g6" >"$D/s18"
cat "$D"/c20_*.g6 | "$D/snarks" 20 >"$D/s20"
"$D/snarks" 22 <"$D/s20" >"$D/seed22"
"$D/snarks" 24 <"$D/seed22" >"$D/s24"
python3 "${S}_examples.py" reduce <"$D/s24" | "$D/snarks" 22 >"$D/s22"
"$D/snarks" 26 <"$D/s24" >"$D/s26"
for pair in 18:2 20:6 22:31 24:155 26:1297; do
  test "$(wc -l <"$D/s${pair%:*}")" -eq "${pair#*:}"
done
python3 "${S}_examples.py" named >"$D/named"
cat "$D"/{named,s18,s20,s22,s24,s26} >"$D/extra"
python3 "${S}_examples.py" trunc <"$D/extra" >"$D/trunc"
"$D/line" <"$D/extra"
"$D/line" trunc <"$D/trunc"
head -1 "$D/extra" | "$D/line" dump >"$D/pet"
head -1 "$D/trunc" | "$D/line" trunc dump >"$D/tpet"
python3 "${S}_lean.py" "$D/pet" "$D/tpet" >"$D/finite"
sed -n '/^def petersenBase/,$p' lean/TSP/RootExamples.lean | diff -u - "$D/finite"
python3 "${S}_planar.py"
for n in 15 16; do
  parts=$((n==15 ? 4 : 8))
  jobs=()
  for ((i=0;i<parts;i++)); do
    ("$N/geng" -c -d4D4 "$n" "$i/$parts" | "$D/solve" >"$D/results-$n-$i") &
    jobs+=("$!")
  done
  for pid in "${jobs[@]}"; do wait "$pid"; done
  awk -v n="$n" -v parts="$parts" '$1==n {c++; for(i=2;i<=13;i++) a[i]+=$i}
    END {printf "%d", n; for(i=2;i<=13;i++) printf " %d",a[i]; print "";
      if(c!=parts || a[12] || a[11]!=3*a[7]+2*a[8]+a[9] || a[7]+a[8]+a[9]+a[10]!=n*a[2])exit 1}' "$D"/results-"$n"-*
done
