# Paper 08A Verification Bundle

Self-contained verification suite for the all-degree regular-graph theorem, nearly-regular large-degree theorem, bounded-degree ($\Delta \le 4$) theorem, linear-bound sampling barriers, and refutations of the stronger product inequality $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma_{\{2\}}(H)$.

## Quick Start

```bash
pip install -r requirements.txt
chmod +x verify_all.sh
./verify_all.sh
```

Requirements: `g++` (C++17) and Python 3.9+ with packages listed in `requirements.txt`. No `python-flint` or `ortools` installation is required: tail certificates are verified using `mpmath.iv` outward-rounded interval arithmetic (25 decimal digits, ~83 bits of precision), and the $C_4$ and $P_4$ counterexamples use `scipy.optimize.milp` (HiGHS exact MIP).

## Contents

- `certs/regular_finite_certs.tar.xz` — All 73,212 finite regular certificates covering $6 \le N \le 699$ (`fin.5,60.out`, `fin.60,150.out`, `fin.150,300.out`, `fin.300,500.out`, `fin.500,700.out`, `fix92.0.02.out`). Note: 3 superseded `FAIL` lines in `fin.60,150.out` at $N = 93$ are replaced by the 179 `OK` certificates in `fix92.0.02.out`, yielding 73,212 `OK` certificates with zero gaps.
- `certs/regular_tail_certs.tar.xz` — All 1,123 regular-tail certificates (`tail700.pkl`, $N \ge 700, P \in [2, 18]$) and all 1,079 nearly-regular certificates (`tailrho51_50_3000.pkl`, $N \ge 3000, \rho = 51/50 = 1.02, P \in [2/1.02, 18]$).
- `certs/SHA256SUMS` — SHA-256 digests for both certificate archives.
- `reg_cert.cpp` — Outward-rounded IEEE-754 interval verifier compiled with `-O2 -std=c++17 -fno-fast-math -ffp-contract=off` (and `-msse2 -mfpmath=sse` on `x86_64`). Includes exact `__int128` rational verification of $\sum q_j = 1$ (including heterogeneous-denominator protection) and division-by-zero interval guards.
- `verify_bk.py` — Exact `Fraction` check of Bujtás–Klavžar (2016) Theorem 1 for $5 \le d \le 81$ and confirmation that $(d+1)\varphi_d^{\mathrm{BK}} < G(d+1)$ for $5 \le d \le 73$.
- `verify_coverage.py` — Exact `Fraction` check that all 694 values $N \in [6, 699]$ are covered with zero gaps from $P = 2$ to $\min(N\varphi_{N-1}^{\mathrm{BK}}, G(N))$.
- `verify_tail.py` — Rigorous `mpmath.iv` outward-rounded interval verification of all 1,123 regular-tail certificates + contiguity + $N_0$ soundness + halved-rate negative control.
- `verify_tailrho.py` — Rigorous `mpmath.iv` outward-rounded interval verification of all 1,079 nearly-regular certificates + contiguity + $N_0$ soundness + halved-rate negative control.
- `verify_delta4.py` — Exact `Fraction` verification of all 684 graphs with $n \le 7, \Delta \le 4$.
- `verify_d8_barrier.py` — Pure `Fraction` (zero float) 3-row certificate of Theorem 6.3 ($d = 8, \varphi = 0.2733$): exact quadratic check of (L1)/(L2) over all $T \in (0, 1/4]$, weighted cost $\ge 1.004995107 > 1.004995 > 1$ across all $k \in \{1, \dots, 40\}$ and all $\rho \ge 0$, plus analytic pure-`Fraction` lower bound $> 4.0 > 1$ for all $k \ge 41$.
- `verify_iso_ceiling.py` — Pure `Fraction` proof of $4/(d+4) < (1+\ln(d+1))/(d+1)$ for $4 \le d \le 19$ (and $e^3 < 21$ for $d \ge 20$) plus $p_{\mathrm{iso}}(d) < (1+\ln(d+1))/(d+1)$ for $4 \le d \le 100$.
- `verify_counter.py` — Exact cell-by-cell + HiGHS MILP verification of the $C_4$ and $P_4$ counterexamples to $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma_{\{2\}}(H)$.
