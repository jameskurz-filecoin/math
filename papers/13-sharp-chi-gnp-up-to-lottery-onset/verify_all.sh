#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
START_TIME=$(python3 -c "import time; print(time.time())")

echo "================================================================"
echo "Running Unified Verification Suite (python3 -W error + Lean 4.37.0)"
echo "================================================================"

echo "=== [1/4] First Moment, Uniform LCLT, Harvest Pack & A.E. One-Point ==="
python3 -W error "$DIR/scripts/verify_first_moment_and_harvest.py"

echo ""
echo "=== [2/4] Two 1D Engines (Row-Aware 1D Conditioned-Sum & 1D Switching at r_0=3) ==="
python3 -W error "$DIR/scripts/verify_two_1d_engines.py"

echo ""
echo "=== [3/4] Unified N_{0.25} Landscape, 2/ln n Breakdown & Full-Spectrum Table ==="
python3 -W error "$DIR/scripts/verify_unified_landscape_and_breakdown.py"

echo ""
echo "=== [4/4] Lean 4.37.0 Kernel Audit (lean/chi-gnp-unified: 99/99 strictly standard axioms) ==="
if [[ -d "$DIR/../../lean/chi-gnp-unified" ]]; then
  LEAN_DIR="$(cd "$DIR/../../lean/chi-gnp-unified" && pwd)"
elif [[ -d "$DIR/../../lean_chi_gnp_unified" ]]; then
  LEAN_DIR="$(cd "$DIR/../../lean_chi_gnp_unified" && pwd)"
else
  echo "ERROR: Could not locate lean/chi-gnp-unified (or lean_chi_gnp_unified)" >&2
  exit 1
fi
TMP_AUDIT="$(mktemp)"
trap 'rm -f "$TMP_AUDIT"' EXIT
LAKE="${LAKE:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"
if [[ ! -x "$LAKE" ]]; then
  echo "ERROR: 'lake' executable not found in PATH or at \$HOME/.elan/bin/lake" >&2
  exit 1
fi
(cd "$LEAN_DIR" && "$LAKE" build --wfail && "$LAKE" build PalomarChallenge && "$LAKE" env lean Audit.lean > "$TMP_AUDIT" 2>&1)
python3 -W error - "$TMP_AUDIT" "$LEAN_DIR/comparator_chi_gnp_unified.json" "$LEAN_DIR/PalomarChallenge.lean" "$LEAN_DIR/PalomarSolution.lean" <<'PY'
import json, pathlib, re, sys
audit_path, comp_path, chal_path, sol_path = sys.argv[1:5]
with open(audit_path) as f:
    text = f.read()
if "warning:" in text or "error:" in text or "sorryAx" in text:
    raise SystemExit(f"Lean audit contained warning/error/sorry:\n{text}")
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
    raise SystemExit(f"Expected 99 declarations (all 36 Palomar twins + 63 core), got {len(found)}; missing_pal={missing_pal}")

# PalomarChallenge / PalomarSolution verbatim statement & pure term-mode check
chal = pathlib.Path(chal_path).read_text()
sol = pathlib.Path(sol_path).read_text()
def extract_theorems(src: str) -> dict[str, tuple[str, str]]:
    out = {}
    pat = re.compile(r"(theorem\s+([A-Za-z0-9_]+)\b.*?)(:=\s*(?:by\b.*|[^\n]+(?:\n[ \t]+[^\n]+)*))(?=\n\n|\n/--|\ntheorem\s|\nend\s|\Z)", re.S)
    for m in pat.finditer(src):
        out[m.group(2)] = (m.group(1).strip(), m.group(3).strip())
    return out

chal_thms = extract_theorems(chal)
sol_thms = extract_theorems(sol)
expected_short = {name.split(".", 1)[1] for name in palomar_expected}
if set(chal_thms) != expected_short or set(sol_thms) != expected_short:
    raise SystemExit(f"Palomar theorem set mismatch: chal={len(chal_thms)}, sol={len(sol_thms)}, expected={len(expected_short)}")
for name in sorted(expected_short):
    c_sig, c_proof = chal_thms[name]
    s_sig, s_proof = sol_thms[name]
    if c_sig != s_sig:
        raise SystemExit(f"Verbatim statement mismatch for {name}:\nCHAL:\n{c_sig}\nSOL:\n{s_sig}")
    if "sorry" not in c_proof:
        raise SystemExit(f"Expected intentional sorry in PalomarChallenge for {name}")
    if re.search(r"\b(by|sorry|admit)\b", s_proof):
        raise SystemExit(f"Expected pure term-mode proof (no 'by'/'sorry') in PalomarSolution for {name}: {s_proof}")

print("  PASS: 99/99 Lean 4.37.0 declarations verified (63 core + 36 Palomar twins, strictly [propext, Classical.choice, Quot.sound], 0 warnings).")
print("  PASS: 36/36 PalomarChallenge/PalomarSolution verbatim signatures & pure term-mode proofs verified.")
PY

ELAPSED=$(python3 -c "import time; print(f'{time.time() - float($START_TIME):.2f}s')")
echo ""
echo "================================================================"
echo "ALL 4 VERIFICATION SUITES PASSED IN ${ELAPSED} (0 warnings, exit 0)."
echo "================================================================"
