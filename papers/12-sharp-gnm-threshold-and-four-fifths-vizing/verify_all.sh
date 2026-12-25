#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

START_TIME=$(python3 -c "import time; print(time.time())")

echo "=== [1/5] High-precision Hypothesis S and size-biased overlap solver ==="
python3 scripts/check_hyps_and_sizebias.py

echo ""
echo "=== [2/5] Exact 2-D convolution check of Lemma 7-H ==="
python3 scripts/check_lemma7h_exact.py

echo ""
echo "=== [3/5] Bivariate conditional CLT (Lemma C) empirical verification ==="
python3 scripts/check_lemmaC_clt.py

echo ""
echo "=== [4/5] Small-n exact dominating-set size-bias verification ==="
python3 scripts/check_sizebias_small_n.py

echo ""
echo "=== [5/5] Six-suite independent adversarial audit ==="
python3 scripts/check_adversarial_audit.py

ELAPSED=$(python3 -c "import time; print(f'{time.time() - float($START_TIME):.2f}s')")
echo ""
echo "=================================================="
echo "ALL 5 VERIFICATION SCRIPTS PASSED IN ${ELAPSED}."
echo "=================================================="
