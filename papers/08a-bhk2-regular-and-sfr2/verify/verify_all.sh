#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

T_START=$(date +%s)
UNPACK_DIR="$SCRIPT_DIR/certs_unpacked"
cleanup() {
  rm -rf "$UNPACK_DIR"
}
trap cleanup EXIT

echo "======================================================================"
echo "Paper 08A End-to-End Verification Suite"
echo "======================================================================"

echo "[1/11] Verifying SHA-256 checksums of certificate archives..."
if command -v sha256sum >/dev/null 2>&1; then
  (cd certs && sha256sum -c SHA256SUMS)
else
  (cd certs && shasum -a 256 -c SHA256SUMS)
fi

echo "[2/11] Unpacking certificate archives..."
rm -rf "$UNPACK_DIR"
mkdir -p "$UNPACK_DIR"
tar -xJf certs/regular_finite_certs.tar.xz -C "$UNPACK_DIR"
tar -xJf certs/regular_tail_certs.tar.xz -C "$UNPACK_DIR"

echo "[3/11] Compiling reg_cert.cpp with strict IEEE-754 flags..."
ARCH="$(uname -m)"
CXX_FLAGS="-O2 -std=c++17 -fno-fast-math -ffp-contract=off"
if [ "$ARCH" = "x86_64" ]; then
  CXX_FLAGS="$CXX_FLAGS -msse2 -mfpmath=sse"
fi
echo "  Arch: $ARCH | Flags: $CXX_FLAGS"
g++ $CXX_FLAGS reg_cert.cpp -o reg_cert

echo "[4/11] Exact Fraction check: Bujtas-Klavzar (2016) Theorem 1 (5 <= d <= 81)..."
python3 verify_bk.py

echo "[5/11] Exact Fraction check: gap-free coverage for all N in [6, 699]..."
python3 verify_coverage.py --cert-dir "$UNPACK_DIR" --dump-certs "$UNPACK_DIR/all_73212.in"

echo "[6/11] Re-verifying all 73,212 finite regular certificates with ./reg_cert..."
T_REG0=$(date +%s)
NCPU=$(python3 -c "import os; print(max(1, min(os.cpu_count() or 4, 10)))")
mkdir -p "$UNPACK_DIR/chunks"
python3 - "$UNPACK_DIR/all_73212.in" "$UNPACK_DIR/chunks" "$NCPU" <<'PYEOF'
import sys, os
inp, outdir, ncpu = sys.argv[1], sys.argv[2], int(sys.argv[3])
lines = open(inp).readlines()
assert len(lines) == 73212, f"Expected 73212 lines, got {len(lines)}"
for i in range(ncpu):
    with open(os.path.join(outdir, f"part_{i:02d}.in"), "w") as fh:
        fh.writelines(lines[i::ncpu])
PYEOF
ls "$UNPACK_DIR/chunks"/part_*.in | xargs -P "$NCPU" -I {} sh -c './reg_cert < "{}" > "{}.out"'
cat "$UNPACK_DIR/chunks"/part_*.in.out > "$UNPACK_DIR/all_73212.out"
OK_CNT=$(grep -c " OK " "$UNPACK_DIR/all_73212.out" || true)
FAIL_CNT=$(grep -c " FAIL " "$UNPACK_DIR/all_73212.out" || true)
TOT_CNT=$(wc -l < "$UNPACK_DIR/all_73212.out" | tr -d ' ')
T_REG1=$(date +%s)
echo "  reg_cert: $OK_CNT/$TOT_CNT OK, $FAIL_CNT FAIL ($((T_REG1 - T_REG0))s across $NCPU cores)"
if [ "$OK_CNT" != "73212" ] || [ "$FAIL_CNT" != "0" ] || [ "$TOT_CNT" != "73212" ]; then
  echo "ERROR: Expected 73212/73212 OK and 0 FAIL!" >&2
  grep " FAIL " "$UNPACK_DIR/all_73212.out" | head -n 5 >&2
  exit 1
fi

echo "  Running reg_cert negative controls (halved server rates + broken weight sum)..."
python3 - "$UNPACK_DIR/all_73212.in" "$UNPACK_DIR/neg_half.in" "$UNPACK_DIR/neg_qsum.in" <<'PYEOF'
import sys
lines = open(sys.argv[1]).readlines()
sample = lines[::366][:200]
assert len(sample) == 200
with open(sys.argv[2], "w") as f1, open(sys.argv[3], "w") as f2:
    for line in sample:
        toks = list(map(int, line.split()))
        K = toks[4]
        # Halve every server rate r = c/d by doubling d
        t1 = list(toks)
        for j in range(K):
            t1[5 + 5*j + 4] *= 2
        f1.write(" ".join(map(str, t1)) + "\n")
    # Corrupted weight sum (bump first weight numerator by 1)
    t2 = list(map(int, sample[0].split()))
    t2[5 + 1] += 1
    f2.write(" ".join(map(str, t2)) + "\n")
    # Heterogeneous denominators failing sum == 1
    t3 = list(map(int, sample[0].split()))
    t3[5 + 2] *= 2  # halves first weight only, leaving last denominator intact
    f2.write(" ".join(map(str, t3)) + "\n")
PYEOF
./reg_cert 20000 < "$UNPACK_DIR/neg_half.in" > "$UNPACK_DIR/neg_half.out"
NEG_FAIL=$(grep -c " FAIL " "$UNPACK_DIR/neg_half.out" || true)
./reg_cert 20000 < "$UNPACK_DIR/neg_qsum.in" > "$UNPACK_DIR/neg_qsum.out"
QSUM_FAIL=$(grep -c " qsum " "$UNPACK_DIR/neg_qsum.out" || true)
echo "  negative controls: halved server rates rejected $NEG_FAIL/200 | corrupted qsum rejected $QSUM_FAIL/2"
if [ "$NEG_FAIL" -lt 195 ] || [ "$QSUM_FAIL" != "2" ]; then
  echo "ERROR: Negative control did not reject corrupted certificates!" >&2
  exit 1
fi

echo "[7/11] Rigorous interval check: all 1,123 regular-tail certificates (N >= 700, P in [2, 18])..."
python3 verify_tail.py --cert-dir "$UNPACK_DIR"

echo "[8/11] Rigorous interval check: all 1,079 nearly-regular certificates (N >= 3000, rho = 1.02)..."
python3 verify_tailrho.py --cert-dir "$UNPACK_DIR"

echo "[9/11] Exact Fraction check: all 684 graphs with n <= 7, Delta <= 4..."
python3 verify_delta4.py

echo "[10/11] Pure exact-Fraction checks: Theorem 6.3 (d=8 barrier) & Theorem 6.1 (iso ceiling)..."
python3 verify_d8_barrier.py
python3 verify_iso_ceiling.py

echo "[11/11] Exact MILP + cell-by-cell check: C_4 and P_4 product-bound counterexamples..."
python3 verify_counter.py

T_END=$(date +%s)
echo "======================================================================"
echo "ALL PAPER 08A VERIFICATIONS PASSED (100%) in $((T_END - T_START))s!"
echo "======================================================================"
