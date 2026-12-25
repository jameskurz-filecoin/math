# Paper 08B Verification Bundle

Self-contained exact-rational (`fractions.Fraction`) verification suite for planar graphs of girth $\ge 6$, girth-$\ge 5$ adaptive 5-cycle reducibility, the Bridge (B1) refutation ($\mathrm{SFR}_2(H) < \gamma_{R,f}(H)$), Universal Max-Domination Rounding, the Self-Paired Gadget Barrier, and sharpness controls.

## Quick Start

```bash
pip install -r requirements.txt
chmod +x verify_all.sh
./verify_all.sh
```

Requirements: Python 3.9+ with packages listed in `requirements.txt`. Zero `ortools` or `python-flint` dependency; every leaf certificate and dual bound is verified independently in exact Python `Fraction` arithmetic.

## Contents

- `verify_planar_g6.py` (+ helpers `cert6.py`, `fams6.py`, `eng3.py`) — Verifies all 149 reducible configurations (20,781 target patterns, 88,595 branch-and-bound nodes, 0 failures) for planar graphs of girth $\ge 6$ in exact `Fraction` arithmetic.
- `ctrl6.py` — Negative controls for girth $\ge 6$: confirms the 5-cycle of 3-vertices is refused and 1,000/1,000 corrupted leaf certificates are rejected.
- `verify_girth5_5cycles.py` (+ helpers `fast_adapt.py`, `ad_adapt.py`) — Verifies all 27 target patterns of $(3,3,3,3,3)$, $(2,3,3,3,3)$, and $(2,4,3,3,3)$ 5-cycles in girth-$\ge 5$ graphs in exact `Fraction` arithmetic, confirms 600/600 corrupted leaf certificates are rejected, and confirms $(4,3,3,3,3)$ and $(4,4,3,3,3)$ controls are refused.
- `verify_b1_refutation.py` — Standalone exact `Fraction` primal/dual certification of $\gamma_{R,f}$ and full set-level $\mathrm{SFR}_2$ dual upper bounds (across all $2^n - 1$ nonempty subsets) refuting Bridge (B1) on `G338` ($167/34 < 5$), `H8` ($45/8 < 6$), and `Tree8` ($151/26 < 6$), plus `C4` and `P5` negative controls.
- `verify_theorems.py` — Exact `Fraction` verification of Universal Max-Domination Rounding (3,000 random graphs + negative control), Self-Paired Gadget Barrier, and sharpness certificates ($H_{6,3}$, $C_4$ at $\alpha = 11/20$, 12-vertex $J$, and fixed-$y$ failure on $K_{2,4}$).
