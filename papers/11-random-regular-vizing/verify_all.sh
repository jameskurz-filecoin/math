#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

START_TIME=$(python3 -c "import time; print(time.time())")

echo "=== [1/4] Exact finite enumeration of Lemmas 2.1(a), 3.2, and 3.3 ==="
python3 scripts/check_exact_finite.py

echo ""
echo "=== [2/4] High-precision large-n simplicity cancellation and pair bounds ==="
python3 scripts/check_large_n_cancellation.py

echo ""
echo "=== [3/4] Simple random regular graph switching checks and extension inequality ==="
python3 scripts/check_regular_switchings_mc.py

echo ""
echo "=== [4/4] Independent 6-suite adversarial audit ==="
python3 scripts/check_adversarial_audit.py

ELAPSED=$(python3 -c "import time; print(f'{time.time() - float($START_TIME):.2f}s')")
echo ""
echo "=================================================="
echo "ALL 4 VERIFICATION SCRIPTS PASSED IN ${ELAPSED}."
echo "=================================================="
