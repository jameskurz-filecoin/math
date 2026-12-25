# Server Fair Reception and the Brešar–Henning–Klavžar Question for $\{2\}$-Domination: All Regular Graphs, Bounded Maximum Degree, and Sparse Random Graphs

**Author:** James Kurz ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))  
**Files:** [paper.pdf](paper.pdf) · [paper.tex](paper.tex) · [Literature audit](LITERATURE_AUDIT.md) · [Lean 4 library](../../lean/bhk2/) · [Archived certificates & verifiers](verify/)

## Plain-English Summary

When two networks $G$ and $H$ are combined into a grid-like Cartesian product $G \square H$, Vizing's conjecture asks whether guarding every node in the product requires at least $\gamma(G)\gamma(H)$ guards. In 2006, Brešar, Henning, and Klavžar posed the $\{2\}$-domination relaxation: if every node in the product must be covered twice (total weight at least $2$ in its closed neighborhood), is the total guard weight $\gamma_{\{2\}}(G \square H)$ always at least $\gamma(G)\gamma(H)$?

Until now, beyond classes already known for Vizing's original conjecture, the only broad exact class settled specifically for $\{2\}$-domination was claw-free graphs (Krop and Davila, 2020), while classical one-factor fair-reception methods stall even on the $4$-cycle $C_4$ and on regular graphs of large degree. This paper introduces **Set-Level Server Fair Reception** ($\mathrm{SFR}_2$) and its column-level potential $\theta(H)$, coupling direct column coverage with cross-row "server deficits" at under-covered cells with zero packing-number loss on $G$. Paired with a new Concave Greedy–Fractional-Matching Cover Lemma, this framework settles $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$ against every finite graph $G$ for every $d$-regular graph of every degree $d \ge 0$, every graph with maximum degree $\Delta(H) \le 4$, every nearly regular large-degree graph ($\delta \ge 2999$, degree ratio $\le 1.02$), and hence asymptotically almost every Erdős–Rényi random graph $G(n,p)$ strictly above the connectivity threshold ($np/\ln n \to \infty$) with no order condition linking $G$ and $H$. The paper also refutes the stronger product bound $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma_{\{2\}}(H)$ on $C_4$ and $P_4$, proves the sharp $C_4$ constant $8/3$, and establishes sharp barriers for uniform column sampling.

## Headline Results

| Result | Scope | Verification |
| :--- | :--- | :--- |
| $\gamma_{\{2\}}(G \square H) \ge \mathrm{SFR}_2(H)\gamma(G) \ge \theta(H)\gamma(G)$ | All finite simple graphs $G, H$ (zero $\rho(G)$ loss) | End-to-end Lean 4 (`BHK2.twoDom_boxProd_ge_sfr2`, `BHK2.twoDom_boxProd_ge_theta`) |
| Uniform degree bounds and unconditional exact cubic bound $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$ | All finite $G$ and all cubic $H$ (plus $\Delta \le 2$, $\Delta \ge 2$, $d$-regular) | End-to-end Lean 4 (`BHK2.bhk2_of_cubic`, `BHK2.twoDom_boxProd_ge_of_regular`) |
| Exact refutation of $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma_{\{2\}}(H)$ on $C_4$ and $P_4$, and sharp constant $\inf_G \gamma_{\{2\}}(G \square C_4)/\gamma(G) = 8/3$ | Explicit finite gadgets ($C_4$ family in Lean; $C_4, P_4$ MILP checks) | End-to-end Lean 4 (`BHK2.conjectureS_refutation_cycle4`, `BHK2.twoDom_boxProd_cycle4_ge`) + exact MILP (`verify/verify_counter.py`) |
| Concave Greedy–Fractional-Matching Cover Lemma and elementary $2/3$ fractional-matching bound | All finite simple graphs $H$, subsets $X, R$, and $\delta \ge N - 1$ | End-to-end Lean 4 (`BHK2.concave_greedy_matching_cover`, `BHK2.exists_matching_ge_two_thirds_weight`, `BHK2.domNum_le_coveringG`) |
| Exact BHK $k = 2$ for every $d$-regular graph of every degree $d \ge 0$ | All finite $G$ and all $d$-regular $H$ (BK 2016 used only for $5 \le d \le 73$; self-contained for $d \ge 74$) | Lean 4 ($P \ge 18$ tail: `BHK2.sfr2_largeP_of_coveringG`) + archived interval certificates (`verify/reg_cert.cpp`, `verify/verify_tail.py`, `verify/verify_coverage.py`) |
| Exact BHK $k = 2$ for all graphs with $\Delta(H) \le 4$ (leaves permitted) | All finite $G$ and all $H$ with $\Delta(H) \le 4$ | Analytic proof (HSY 2011, MS 1989) + exact `Fraction` check of $684$ graphs on $n \le 7$ (`verify/verify_delta4.py`) |
| Exact BHK $k = 2$ for nearly regular large-degree graphs ($\delta \ge 2999$, ratio $\le 1.02$) and sparse $G(n,p)$ ($np/\ln n \to \infty$) | Against every finite $G$ with no order link between $G$ and $H$ | Lean 4 ($P \ge 18$ tail) + `mpmath.iv` outward-rounded interval certificates (`verify/verify_tailrho.py`) + analytic proof |
| Dense targets, false-twin blow-ups, dense $G(n,p)$, and sharp uniform column-sampling ceilings ($4/(d+4)$ and $d = 8$ barrier) | All finite graphs / uniform $k$-column `(L1)`–`(L2)` relaxation | Analytic proof + pure `Fraction` verifiers (`verify/verify_iso_ceiling.py`, `verify/verify_d8_barrier.py`) |

## Scope Boundaries

- The core structural theorems (`twoDom_boxProd_ge_sfr2`, `twoDom_boxProd_ge_theta`, uniform degree and exact cubic bounds, the $C_4$ sharp $8/3$ bound and counterexample, the Concave Greedy–Fractional-Matching Cover Lemma, covering function $G$ identities, and the $P \ge 18$ regular-graph tail) are kernel-checked in Lean 4.37.0 over Mathlib with strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- The finite regular-graph regime ($6 \le N \le 699$, $73{,}212$ certificates) is checked by a conservative outward-widened C++ interval verifier (`verify/reg_cert.cpp`) with exact `__int128` weight-sum checks and exact `Fraction` coverage verification; the intermediate tail regimes ($N \ge 700$ regular, $1{,}123$ certificates; $N \ge 3000$ nearly regular, $1{,}079$ certificates) are checked in 25-digit outward-rounded `mpmath.iv` interval arithmetic with contiguity and negative controls.
- For $5 \le d \le 73$ regular graphs, the proof invokes Bujtás and Klavžar (2016, Theorem 1), whose hypotheses are independently checked in exact `Fraction` arithmetic by `verify/verify_bk.py`; for $d \ge 74$, the proof is completely self-contained.

## Reproducing Locally

```sh
# 1. Lean 4.37 build & standard-axiom audit
(cd ../../lean/bhk2 && lake build && lake env lean Audit.lean)

# 2. Full certificate & exact-rational verification suite
(cd verify && pip install -r requirements.txt && ./verify_all.sh)
```
