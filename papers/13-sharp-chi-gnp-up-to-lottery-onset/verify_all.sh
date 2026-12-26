#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
START_TIME=$(python3 -c "import time; print(time.time())")

echo "================================================================"
echo "Running Unified Verification Suite (python3 -W error + Lean 4.37.0)"
echo "================================================================"

echo "=== [1/5] First Moment, Uniform LCLT, Harvest Pack & A.E. One-Point ==="
python3 -W error "$DIR/scripts/verify_first_moment_and_harvest.py"

echo ""
echo "=== [2/5] Two 1D Engines (Row-Aware 1D Conditioned-Sum & 1D Switching at r_0=3) ==="
python3 -W error "$DIR/scripts/verify_two_1d_engines.py"

echo ""
echo "=== [3/5] Unified N_{0.25} Landscape, 2/ln n Breakdown & Full-Spectrum Table ==="
python3 -W error "$DIR/scripts/verify_unified_landscape_and_breakdown.py"

LAKE="${LAKE:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"
if [[ ! -x "$LAKE" ]]; then
  echo "ERROR: 'lake' executable not found in PATH or at \$HOME/.elan/bin/lake" >&2
  exit 1
fi

TMP_AUDIT="$(mktemp)"
trap 'rm -f "$TMP_AUDIT"' EXIT

echo ""
echo "=== [4/5] Lean 4.37.0 End-to-End Audit (lean/chi-gnp-e2e: 634/634 strictly standard axioms) ==="
if [[ -d "$DIR/../../lean/chi-gnp-e2e" ]]; then
  E2E_DIR="$(cd "$DIR/../../lean/chi-gnp-e2e" && pwd)"
elif [[ -d "$DIR/../../lean_chi_gnp_e2e" ]]; then
  E2E_DIR="$(cd "$DIR/../../lean_chi_gnp_e2e" && pwd)"
else
  echo "ERROR: Could not locate lean/chi-gnp-e2e (or lean_chi_gnp_e2e)" >&2
  exit 1
fi
(cd "$E2E_DIR" && "$LAKE" build --wfail && "$LAKE" build PalomarChallenge && "$LAKE" env lean ChiGnpE2E/Audit.lean > "$TMP_AUDIT" 2>&1)
python3 -W error - "$TMP_AUDIT" "$E2E_DIR/comparator_chi_gnp_e2e.json" "$E2E_DIR/PalomarChallenge.lean" "$E2E_DIR/PalomarSolution.lean" <<'PY'
import json, pathlib, re, sys
audit_path, comp_path, chal_path, sol_path = sys.argv[1:5]
with open(audit_path) as f:
    text = f.read()
if "warning:" in text or "error:" in text or "sorryAx" in text:
    raise SystemExit(f"Lean e2e audit contained warning/error/sorry:\n{text}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
with open(comp_path) as f:
    comp = json.load(f)
palomar_expected = set(comp["theorem_names"])
found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    decl = m.group(1)
    axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
    if not axioms.issubset(allowed):
        raise SystemExit(f"Disallowed axioms for {decl}: {axioms}")
    found[decl] = axioms
for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
    found[m.group(1)] = set()
missing_pal = palomar_expected - set(found.keys())
if len(found) != 634 or missing_pal:
    raise SystemExit(f"Expected 634 declarations (26 Palomar + 608 core), got {len(found)}; missing_pal={missing_pal}")
sol = pathlib.Path(sol_path).read_text()
if ":= by" in sol or re.search(r"\b(sorry|admit)\b", sol):
    raise SystemExit("PalomarSolution.lean must contain pure term-mode proofs only (0 ':= by', 0 sorry).")
print("  PASS: 634/634 Lean 4.37.0 end-to-end declarations verified (608 core + 26 Palomar endpoints, strictly standard axioms, 0 warnings).")
PY

echo ""
echo "=== [5/5] Lean 4.37.0 Finite-Engine Audit (lean/chi-gnp-unified: 99/99 strictly standard axioms) ==="
if [[ -d "$DIR/../../lean/chi-gnp-unified" ]]; then
  LEAN_DIR="$(cd "$DIR/../../lean/chi-gnp-unified" && pwd)"
elif [[ -d "$DIR/../../lean_chi_gnp_unified" ]]; then
  LEAN_DIR="$(cd "$DIR/../../lean_chi_gnp_unified" && pwd)"
else
  echo "ERROR: Could not locate lean/chi-gnp-unified (or lean_chi_gnp_unified)" >&2
  exit 1
fi
(cd "$LEAN_DIR" && "$LAKE" build --wfail && "$LAKE" build PalomarChallenge && "$LAKE" env lean Audit.lean > "$TMP_AUDIT" 2>&1)
python3 -W error - "$TMP_AUDIT" "$LEAN_DIR/comparator_chi_gnp_unified.json" <<'PY'
import json, re, sys
audit_path, comp_path = sys.argv[1:3]
with open(audit_path) as f:
    text = f.read()
if "warning:" in text or "error:" in text or "sorryAx" in text:
    raise SystemExit(f"Lean unified audit contained warning/error/sorry:\n{text}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
with open(comp_path) as f:
    comp = json.load(f)
palomar_expected = set(comp["theorem_names"])
found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    decl = m.group(1)
    axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
    if not axioms.issubset(allowed):
        raise SystemExit(f"Disallowed axioms for {decl}: {axioms}")
    found[decl] = axioms
missing_pal = palomar_expected - set(found.keys())
if len(found) != 99 or missing_pal:
    raise SystemExit(f"Expected 99 declarations (36 Palomar twins + 63 core), got {len(found)}; missing_pal={missing_pal}")
print("  PASS: 99/99 Lean 4.37.0 finite-engine declarations verified (63 core + 36 Palomar twins, strictly standard axioms, 0 warnings).")
PY

ELAPSED=$(python3 -c "import time; print(f'{time.time() - float($START_TIME):.2f}s')")
echo ""
echo "================================================================"
echo "ALL 5 VERIFICATION SUITES PASSED IN ${ELAPSED} (0 warnings, exit 0)."
echo "================================================================"
