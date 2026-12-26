#!/usr/bin/env bash
# End-to-end verification suite for Paper 15:
#   "Sharp Concentration and Discrete-Gaussian Dichotomy for the Hadwiger Number
#    of Dense Random Graphs"
#
# Dependencies:
#   - Python 3 with `mpmath` (only external Python package required; stdlib otherwise).
#     Install via: python3 -m pip install mpmath
#   - Lean 4.37.0 toolchain via elan/lake (override binary via LAKE=/path/to/lake).
#     If Mathlib's precompiled .olean cache is absent, fetch it first via:
#       (cd ../../lean/hadwiger-gnp && lake exe cache get)
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$(cd "$ROOT_DIR/../../lean/hadwiger-gnp" && pwd)"
LAKE="${LAKE:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"
if [ ! -x "$LAKE" ]; then
  echo "ERROR: 'lake' executable not found on PATH or at \$HOME/.elan/bin/lake." >&2
  exit 1
fi

if ! python3 -c "import mpmath" >/dev/null 2>&1; then
  echo "ERROR: Python package 'mpmath' is required by scripts/verify_hadwiger.py." >&2
  echo "Install it with: python3 -m pip install mpmath" >&2
  exit 1
fi

START_TIME=$(python3 -c "import time; print(time.time())")

echo "================================================================"
echo "Paper 15 Verification Suite (python3 -W error + Lean 4.37.0)"
echo "================================================================"

echo "=== [1/2] Python Verification Suite (Checks 1-5, zero skipped assertions, 30/30 exact GF Stage-2) ==="
python3 -W error "$ROOT_DIR/scripts/verify_hadwiger.py"

echo ""
echo "=== [2/2] Lean 4.37.0 Build (--wfail), Axiom Parsing & Palomar Verbatim Audit ==="
(
  cd "$LEAN_DIR"
  MATHLIB_OLEAN=".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
  if [ ! -f "$MATHLIB_OLEAN" ]; then
    echo "NOTE: Mathlib .olean cache not found at $MATHLIB_OLEAN." >&2
    echo "      For a fast build, run: (cd \"$LEAN_DIR\" && \"$LAKE\" exe cache get)" >&2
  fi
  "$LAKE" build --wfail
  "$LAKE" build PalomarChallenge >/dev/null
  echo "PalomarChallenge compilation check PASSED (exit 0)."

  # 1. Verify zero sorry, admit, native_decide, or custom axiom declarations in built code (after comment stripping)
  python3 -W error - <<'PYEOF'
import glob, re
files = sorted(glob.glob("HadwigerGnp/*.lean")) + ["HadwigerGnp.lean", "PalomarSolution.lean", "Audit.lean"]
for path in files:
    with open(path) as f:
        src = f.read()
    src = re.sub(r"/-[\s\S]*?-/", "", src)
    src = re.sub(r"--[^\n]*", "", src)
    for tok in [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"^\s*(?:private\s+)?axiom\b"]:
        if re.search(tok, src, re.MULTILINE):
            raise SystemExit(f"ERROR: Forbidden token {tok} found in code of {path}!")
print(f"Code hygiene audit PASSED: 0 sorry/admit/native_decide/custom axiom across {len(files)} built Lean files.")
PYEOF

  # 2. Execute Audit.lean and verify all 97 declarations use strictly standard axioms
  AUDIT_OUT="$("$LAKE" env lean Audit.lean 2>&1)"
  python3 -W error - "$AUDIT_OUT" "$LEAN_DIR/comparator_hadwiger_gnp.json" <<'PYEOF'
import json, re, sys

out, comp_path = sys.argv[1], sys.argv[2]
if "warning:" in out or "error:" in out or "sorryAx" in out:
    raise SystemExit(f"ERROR: Lean audit emitted warning/error/sorry:\n{out}")

allowed = {"propext", "Classical.choice", "Quot.sound"}
with open(comp_path) as f:
    comp = json.load(f)
palomar_expected = set(comp["theorem_names"])

found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
    decl = m.group(1)
    axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
    if not axs.issubset(allowed):
        raise SystemExit(f"ERROR: Disallowed axioms for {decl}: {sorted(axs)}")
    found[decl] = axs

missing_pal = palomar_expected - set(found.keys())
if len(found) != 97 or missing_pal:
    raise SystemExit(f"ERROR: Expected 97 audited declarations (71 core + 26 Palomar), got {len(found)}; missing_pal={missing_pal}")

print(f"Axiom audit PASSED: {len(found)}/97 declarations use strictly standard axioms {sorted(allowed)}.")
PYEOF

  # 3. Verify PalomarSolution.lean is pure term-mode (0 by/sorry/private/native_decide)
  #    and matches PalomarChallenge.lean verbatim on all definitions and all 26 theorem statements
  python3 -W error - <<'PYEOF'
import re

def strip_comments(src):
    src = re.sub(r"/-[\s\S]*?-/", "", src)
    src = re.sub(r"--[^\n]*", "", src)
    return src

def norm_ws(s):
    return re.sub(r"\s+", " ", s).strip()

with open("PalomarChallenge.lean") as f:
    chal = strip_comments(f.read())
with open("PalomarSolution.lean") as f:
    sol = strip_comments(f.read())

for tok in [r"\bby\b", r"\bsorry\b", r"\bprivate\b", r"\bnative_decide\b"]:
    if re.search(tok, sol):
        raise SystemExit(f"ERROR: Forbidden token {tok} found in PalomarSolution.lean!")

def extract_decls(text):
    pat = re.compile(
        r"^(?P<kind>(?:noncomputable\s+)?def|abbrev|structure|theorem)\s+(?P<name>[A-Za-z0-9_']+)",
        re.MULTILINE,
    )
    matches = list(pat.finditer(text))
    defs, thms = {}, {}
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        block = re.sub(r"\bend\s+PalomarHadwigerGnp[\s\S]*$", "", text[start:end])
        kind = m.group("kind")
        name = m.group("name")
        if kind == "theorem":
            head = re.sub(r":=(?!.*:=).*$", "", norm_ws(block))
            thms[name] = head.strip()
        else:
            defs[name] = norm_ws(block)
    return defs, thms

c_defs, c_thms = extract_decls(chal)
s_defs, s_thms = extract_decls(sol)

if set(c_defs.keys()) != set(s_defs.keys()):
    raise SystemExit(f"ERROR: Definition name mismatch: {set(c_defs.keys()) ^ set(s_defs.keys())}")
for k in sorted(c_defs):
    if c_defs[k] != s_defs[k]:
        raise SystemExit(f"ERROR: Definition {k} mismatch!\nCHAL: {c_defs[k]}\nSOL : {s_defs[k]}")

if len(c_thms) != 26 or set(c_thms.keys()) != set(s_thms.keys()):
    raise SystemExit(f"ERROR: Expected 26 theorem matches, got chal={len(c_thms)}, sol={len(s_thms)}")
for k in sorted(c_thms):
    if c_thms[k] != s_thms[k]:
        raise SystemExit(f"ERROR: Theorem {k} statement mismatch!\nCHAL: {c_thms[k]}\nSOL : {s_thms[k]}")

print(f"Palomar verbatim & term-mode audit PASSED: {len(c_thms)}/26 theorems and {len(c_defs)}/{len(c_defs)} definitions match verbatim; 0 by/sorry/private/native_decide.")
PYEOF
)

ELAPSED=$(python3 -c "import time; print(f'{time.time() - float($START_TIME):.2f}s')")
echo ""
echo "================================================================"
echo "ALL PAPER 15 VERIFICATION SUITES & LEAN 4.37.0 CHECKS PASSED IN ${ELAPSED}."
echo "================================================================"
