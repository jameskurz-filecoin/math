#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

T_START=$(date +%s)
UNPACK_DIR="$SCRIPT_DIR/certs_unpacked"
cleanup() {
  rm -rf "$UNPACK_DIR" "$SCRIPT_DIR/rows_enum"
}
trap cleanup EXIT

echo "======================================================================"
echo "Paper 09 End-to-End Verification Suite"
echo "======================================================================"

echo "[1/5] Verifying SHA-256 checksums of certificate archive..."
if command -v sha256sum >/dev/null 2>&1; then
  (cd certs && sha256sum -c SHA256SUMS)
else
  (cd certs && shasum -a 256 -c SHA256SUMS)
fi

echo "[2/5] Unpacking JSON certificate archive..."
rm -rf "$UNPACK_DIR"
mkdir -p "$UNPACK_DIR"
tar -xJf certs/sfr2_certificates.tar.xz -C "$UNPACK_DIR"

echo "[3/5] Re-verifying all 2,228 SFR_2 certificates in rigorous mpmath.iv interval arithmetic..."
python3 verify_arb_certs.py --cert-dir "$UNPACK_DIR"

echo "[4/5] Exact Fraction check: all 94,395 regular pairs (d >= 7), bounded ratios, Theorems 3 & 4..."
python3 verify_all_regular_pairs.py

echo "[5/5] Compiling rows_enum.c & verifying J_8, Paley(29), K_1 Box C_4, G_16, and F_2^5..7 (309M rows)..."
cc -O3 rows_enum.c -o rows_enum
python3 verify_barriers_and_f2.py --rows-bin ./rows_enum

T_END=$(date +%s)
echo "======================================================================"
echo "ALL PAPER 09 VERIFICATIONS PASSED (100%) in $((T_END - T_START))s!"
echo "======================================================================"
