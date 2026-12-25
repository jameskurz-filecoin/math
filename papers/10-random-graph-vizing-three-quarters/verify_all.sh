#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

START_TIME=$(python3 -c "import time; print(time.time())")

echo "=== [1/4] Exact finite enumeration of Lemmas 1(a) and 2(a),(b) ==="
python3 scripts/check_exact_finite.py

echo ""
echo "=== [2/4] High-precision large-n checks of (M1), (M2), and Lemma 4 ==="
python3 scripts/check_large_n_asymptotics.py ABC

echo ""
echo "=== [3/4] Overlap ranges B, C, D and dense p >= 1/2 second moment ==="
python3 scripts/check_overlaps_and_dense.py

echo ""
echo "=== [4/4] Independent 6-suite adversarial audit ==="
python3 scripts/check_adversarial_suite.py

ELAPSED=$(python3 -c "import time; print(f'{time.time() - float($START_TIME):.2f}s')")
echo ""
echo "=================================================="
echo "ALL 4 VERIFICATION SCRIPTS PASSED IN ${ELAPSED}."
echo "=================================================="
