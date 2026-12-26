#!/usr/bin/env bash
# End-to-end verification suite for Paper 18:
#   "Exact Linear Term and Polynomial Power Saving for the Number of Steiner Triple Systems"
#
# Prerequisites: python3 (numpy, scipy, mpmath, sympy), ruby (for YAML parse check),
# Lean 4.37.0 (run 'lake exe cache get' in ../../lean/sts-exact-linear-power-saving/
# on a fresh clone), and tectonic or pdflatex.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE  # Finite checks rely on assert statements.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$(cd "$ROOT_DIR/../../lean/sts-exact-linear-power-saving" && pwd)"
LAKE="${LAKE:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"
if [ ! -x "$LAKE" ]; then
  echo "ERROR: 'lake' executable not found on PATH or at \$HOME/.elan/bin/lake." >&2
  exit 1
fi

START_TIME=$(python3 -c "import time; print(time.time())")

echo "========================================================================"
echo "Paper 18 Verification Suite (python3 -B -W error + Lean 4.37.0)"
echo "========================================================================"

echo "=== [1/4] Python Verification Suite ==="
python3 -B -W error "$ROOT_DIR/scripts/verify_linear_constant_and_lp.py"
python3 -B -W error "$ROOT_DIR/scripts/verify_two_coloring_and_splitting.py"
python3 -B -W error "$ROOT_DIR/scripts/verify_open_clique_repair.py"
python3 -B -W error "$ROOT_DIR/scripts/verify_link_paths.py"

echo ""
echo "=== [2/4] YAML Metadata Validation & Temp-Dir LaTeX Build ==="
ruby -ryaml -e 'YAML.safe_load_file(ARGV[0])' "$LEAN_DIR/formalization.yaml"
echo "YAML validation PASSED: formalization.yaml parsed cleanly."

TEX_SRC="$ROOT_DIR/paper.tex"
TEX_TMP="$(mktemp -d)"
trap 'rm -rf "$TEX_TMP"' EXIT
cp "$TEX_SRC" "$TEX_TMP/paper.tex"
if command -v tectonic >/dev/null 2>&1; then
  (cd "$TEX_TMP" && tectonic -X compile paper.tex >/dev/null 2>&1 || tectonic paper.tex >/dev/null)
  echo "LaTeX temp-dir compilation PASSED via tectonic (tracked paper.pdf untouched)."
elif command -v pdflatex >/dev/null 2>&1; then
  (cd "$TEX_TMP" && pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null && pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null)
  echo "LaTeX temp-dir compilation PASSED via pdflatex (tracked paper.pdf untouched)."
else
  echo "WARNING: Neither tectonic nor pdflatex found on PATH; skipping temp-dir LaTeX build." >&2
fi

echo ""
echo "=== [3/4] Lean 4.37.0 Build (--wfail), Axiom Audit & Palomar Verbatim Audit ==="
(
  cd "$LEAN_DIR"
  "$LAKE" build --wfail
  "$LAKE" build PalomarChallenge >/dev/null
  echo "PalomarChallenge compilation check PASSED (exit 0)."

  # 1. Verify every .lean file begins with `module` and built files have zero forbidden tokens
  python3 -B -W error - <<'PYEOF'
import glob, re

all_files = sorted(glob.glob("StsExactLinear/*.lean")) + [
    "StsExactLinear.lean",
    "PalomarChallenge.lean",
    "PalomarSolution.lean",
    "Audit.lean",
]
for path in all_files:
    with open(path) as f:
        first_line = f.readline().strip()
    if first_line != "module":
        raise SystemExit(f"ERROR: {path} does not start with 'module' (got {first_line!r})")

built_files = [p for p in all_files if p != "PalomarChallenge.lean"]
for path in built_files:
    with open(path) as f:
        src = f.read()
    src = re.sub(r"/-[\s\S]*?-/", "", src)
    src = re.sub(r"--[^\n]*", "", src)
    for tok in [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"^\s*(?:private\s+)?axiom\b"]:
        if re.search(tok, src, re.MULTILINE):
            raise SystemExit(f"ERROR: Forbidden token {tok} found in code of {path}!")

print(f"Code hygiene & module-header audit PASSED: {len(all_files)}/9 files start with 'module'; "
      f"0 sorry/admit/native_decide/custom axiom across {len(built_files)} built Lean files.")
PYEOF

  # 2. Execute Audit.lean and verify all 63 declarations use strictly standard axioms
  AUDIT_OUT="$("$LAKE" env lean Audit.lean 2>&1)"
  python3 -B -W error - "$AUDIT_OUT" "$LEAN_DIR/comparator_sts_exact_linear.json" <<'PYEOF'
import glob, json, re, sys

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
for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
    found[m.group(1)] = set()

missing_pal = palomar_expected - set(found.keys())
core = set()
for path in glob.glob("StsExactLinear/*.lean"):
    with open(path) as f:
        core.update("StsExactLinear." + name for name in
                    re.findall(r"^theorem (\w+)", f.read(), re.MULTILINE))
if set(found) != core | palomar_expected:
    raise SystemExit(f"Audit inventory mismatch: {set(found) ^ (core | palomar_expected)}")
if len(found) != 63 or missing_pal:
    raise SystemExit(
        f"ERROR: Expected 63 audited declarations (39 core + 24 Palomar), "
        f"got {len(found)}; missing_pal={missing_pal}"
    )

print(f"Axiom audit PASSED: {len(found)}/63 declarations use strictly standard axioms {sorted(allowed)}.")
PYEOF

  # 3. Verify PalomarSolution.lean is pure term-mode (0 by/sorry/private/native_decide)
  #    and matches PalomarChallenge.lean verbatim on all 11 definitions/instances and all 24 theorems
  python3 -B -W error - <<'PYEOF'
import re

def strip_comments(src):
    src = re.sub(r"/-[\s\S]*?-/", "", src)
    src = re.sub(r"--[^\n]*", "", src)
    return src

with open("PalomarChallenge.lean") as f:
    chal = strip_comments(f.read())
with open("PalomarSolution.lean") as f:
    sol = strip_comments(f.read())

for tok in [r"\bby\b", r"\bsorry\b", r"\bprivate\b", r"\bnative_decide\b"]:
    if re.search(tok, sol):
        raise SystemExit(f"ERROR: Forbidden token {tok} found in PalomarSolution.lean!")

def extract_decls(text):
    pat = re.compile(
        r"^(?P<kind>(?:noncomputable\s+)?def|abbrev|instance|structure|theorem)\s+(?P<name>[A-Za-z0-9_']+|(?=\{))",
        re.MULTILINE,
    )
    matches = list(pat.finditer(text))
    defs, thms = {}, {}
    inst_idx = 0
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        block = re.sub(r"\bend\s+PalomarStsExactLinear[\s\S]*$", "", text[start:end])
        kind = m.group("kind")
        name = m.group("name") or f"_inst_{inst_idx}"
        if kind == "instance":
            inst_idx += 1
            defs[name] = block.strip()
        elif kind == "theorem":
            head = block.rsplit(":=", 1)[0]
            thms[name] = head.strip()
        else:
            defs[name] = block.strip()
    return defs, thms

c_defs, c_thms = extract_decls(chal)
s_defs, s_thms = extract_decls(sol)

if len(c_defs) != 11:
    raise SystemExit(f"Expected 11 definitions/instances, found {len(c_defs)}")
if set(c_defs.keys()) != set(s_defs.keys()):
    raise SystemExit(f"ERROR: Definition name mismatch: {set(c_defs.keys()) ^ set(s_defs.keys())}")
for k in sorted(c_defs):
    if c_defs[k] != s_defs[k]:
        raise SystemExit(f"ERROR: Definition {k} mismatch!\nCHAL: {c_defs[k]}\nSOL : {s_defs[k]}")

if len(c_thms) != 24 or set(c_thms.keys()) != set(s_thms.keys()):
    raise SystemExit(f"ERROR: Expected 24 theorem matches, got chal={len(c_thms)}, sol={len(s_thms)}")
for k in sorted(c_thms):
    if c_thms[k] != s_thms[k]:
        raise SystemExit(f"ERROR: Theorem {k} statement mismatch!\nCHAL: {c_thms[k]}\nSOL : {s_thms[k]}")

print(f"Palomar verbatim & term-mode audit PASSED: {len(c_thms)}/24 theorems and "
      f"{len(c_defs)}/{len(c_defs)} definitions match verbatim; 0 by/sorry/private/native_decide.")
PYEOF
)

echo ""
echo "=== [4/4] Summary ==="
ELAPSED=$(python3 -c "import time; print(f'{time.time() - float($START_TIME):.2f}s')")
echo "========================================================================"
echo "ALL PAPER 18 VERIFICATION SUITES & LEAN 4.37.0 CHECKS PASSED IN ${ELAPSED}."
echo "========================================================================"
