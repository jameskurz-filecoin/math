#!/bin/sh
# Run all checks in parallel (about one minute).  Needs Python 3 with SymPy, mpmath,
# NumPy and optionally SciPy, and a C/C++ compiler.
cd "$(dirname "$0")" || exit 1
unset PYTHONOPTIMIZE  # the checks are assert statements
tmp=$(mktemp -d) || exit 1
for f in verify_*.py; do
  ( if python3 -B -W error "$f" >"$tmp/$f.log" 2>&1; then echo "PASS  $f"
    else echo "FAIL  $f"; tail -n 5 "$tmp/$f.log"; touch "$tmp/failed"; fi ) &
done
wait
if [ -e "$tmp/failed" ]; then echo "Logs kept in $tmp"; exit 1; fi
rm -rf "$tmp"
echo "All scripts passed"
