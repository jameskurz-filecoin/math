#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

T_START=$(date +%s)

echo "======================================================================"
echo "Paper 08B End-to-End Verification Suite"
echo "======================================================================"

echo "[1/5] Exact Fraction check: planar girth >= 6 (149 configs, 20,781 patterns, 88,595 nodes)..."
python3 verify_planar_g6.py

echo "[2/5] Negative controls for girth >= 6 (5-cycle refused + 1,000/1,000 corrupted rejected)..."
python3 ctrl6.py

echo "[3/5] Exact Fraction check: girth >= 5 adaptive 5-cycles (27 patterns + 600 corrupted + controls)..."
python3 verify_girth5_5cycles.py

echo "[4/5] Exact Fraction dual refutation of Bridge (B1) (G338, H8, Tree8 + C4, P5 controls)..."
python3 verify_b1_refutation.py

echo "[5/5] Exact Fraction theorem & sharpness checks (Max-Dom Rounding, Self-Paired, H_{6,3}, J, K_{2,4})..."
python3 verify_theorems.py

T_END=$(date +%s)
echo "======================================================================"
echo "ALL PAPER 08B VERIFICATIONS PASSED (100%) in $((T_END - T_START))s!"
echo "======================================================================"
