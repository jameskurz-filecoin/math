# Regularity-Free `{2}`-Domination, Italian Domination, and Large-Gap Vizing Bounds

**Author:** James Kurz (`james.kurz@gmail.com`, ORCID [0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

This folder contains the manuscript (`paper.tex`, `paper.pdf`) and the self-contained verification suite (`verify/`) establishing regularity-free Cartesian-product domination bounds across `{2}`-domination, Italian domination, classical domination, total domination, and Roman domination. The companion Lean 4.37.0 formalization suite (`DominationProducts.*`, located under `lean/domination-products/` in `jameskurz-filecoin/math`) formally kernel-verifies the regularity-free cover lemma, the three-line Italian and `{2}`-domination product packing theorems, the slope-four bound, the universal `11/12` classical gap bound, and exact classical Vizing for all $d$-regular pairs with $d \ge 27$ with zero external cover hypotheses.

## Overview of Main Results

Earlier server-fair-reception results for the 2006 Brešar--Henning--Klavžar question relied on near-regularity because their cover lemma replaced fractional domination by uniform degree weights. Here we remove all regularity, minimum-degree, and degree-ratio assumptions:

1. **Regularity-Free Large-Gap `{2}`-Domination and Italian Domination (Theorems 3.1--3.3):** Using a generalized concave greedy--fractional-matching cover lemma for arbitrary set systems (kernel-verified in Lean 4.37.0 as `DominationProducts.regularity_free_cover_lemma`) and an LP-duality target-peeling recursion, every graph $H$ whose domination number exceeds $16$ times its fractional domination number (pure hand), $6.5$ times ($523$ interval certificates), or $6.27$ times ($40$ Poisson interval certificates) satisfies $\gamma_{\{2\}}(G \square H) \ge \gamma_I(G \square H) \ge \gamma(G)\gamma(H)$ against every finite graph $G$. Consequences include sparse random graphs $G(n,p)$ down to constant average degree $c_0/n \le p \le 1/2$, Yuster-type graphs, and verbatim lifts to arbitrary finite digraphs and pointed hypergraphs.
2. **Spread Fractional Packings and Equitable Partitions (Theorem 4.1, Corollary 4.3):** Any graph admitting a nearly optimal spread fractional packing ($z(V) \ge \gamma_f(H)/1.02$ and $\max z \le 1/3060$, or $1.03$ and $1/10300$) satisfies $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$ against every $G$, covering every equitable partition in which, for each cell $j$, there exists a cell $i$ whose vertices each have at least $3{,}060$ closed neighbors in $j$, regardless of degree ratios ($1{,}637$ interval certificates).
3. **Product Packing, Linear-in-$\kappa$ Pairs, Regular Italian Pairs, and $\mathbb{F}_2^r$ (Section 5):** Two three-line product-packing bounds (verified in Lean 4.37.0) sharpen bounded-ratio pair thresholds from quadratic to linear in $\kappa$ ($\kappa = 2, \delta \ge 47$ for Italian domination), prove Italian BHK for all pairs of regular graphs with $d_G, d_H \ge 7$ ($94{,}395$ exact rational pairs; self-contained for $d_G, d_H \ge 8$ across $93{,}961$ pairs), construct an explicit connected large-$\delta$ obstruction for unbounded $\kappa$, and certify $\mathrm{SFR}_2(\mathbb{F}_2^r) \ge \gamma(\mathbb{F}_2^r)$ for $r = 5, 6, 7$ by exact enumeration of all $309{,}039{,}182$ rows.
4. **Weighted $d$-Degenerate Rounding, $2$-Degenerate $\theta_T \ge \frac{7}{8}\gamma_T$, and Structural Barriers (Section 6):** A polynomial-time $[0,1]$-interval rounding algorithm achieves exact marginals $\Pr[v \in D] = \min(1, d x_v)$ on every $d$-degenerate graph, proving $\gamma_c(T) \le d\gamma_{f,c}(T)$ for all costs $c \ge 0$. On $2$-degenerate graphs, one-sided dual weights $P_G(1/2)$ give $\theta_T(H) \ge \frac{7}{8}\gamma_H(T)$ and $\gamma_H(T) \le \frac{3}{2}\gamma_{I,f}(H;T)$ by hand, while an explicit $16$-vertex graph $G_{16}$ proves $\frac{7}{8}$ is exact for $P_G(1/2)$ even under arbitrary asymmetric local server matrices. Exact refutations $J_8$ (arboricity $2$), $\mathrm{Paley}(29)$ ($14$-regular), and $K_1 \square C_4$ pinpoint sharp boundaries for $\gamma \le \gamma_{I,f}$ and $\gamma_I \ge \theta \cdot \gamma$.
5. **Classical Gap Bounds, Bounded-Ratio Classical Pairs, and $(1-\varepsilon)$ Total and Roman Vizing (Sections 7--8):** Verified end-to-end in Lean 4.37.0 (`DominationProducts.theorem3_eleven_twelfths`, `DominationProducts.theorem4_general`, `DominationProducts.theorem4_regular_ge_27`, with zero external cover hypotheses), $\gamma(G \square H) \ge \gamma(G)(\gamma(H) - \frac{11}{12}\gamma_f(H))$ gives new bounded-degree-ratio and unequal-degree classical Vizing criteria and provides a new Lean-verified proof recovering the known $d \ge 27$ regular-pair threshold of Clark, Ismail, and Suen (2003; recorded as Theorem 7.2 of Brešar et al., and sharper than Hosking's $k \ge 32$ Arnautov--Payan threshold). Adapting the cover--peeling method yields $(1-\varepsilon)$ total Vizing and $(1-\varepsilon)$ Roman Vizing for every graph with fractional gap at least $C_0 \varepsilon^{-1}\ln(2/\varepsilon)$, breaking the universal $\frac{1}{2}$ bounds and implying $(1 - o(1))$ Roman Vizing for $G(n,p)$ whenever $np \to \infty$.

## One-Command Verification

Requires Python 3 with `mpmath` (`pip install -r verify/requirements.txt`) and a standard C compiler (`cc`). From inside `verify/`:

```bash
cd verify
./verify_all.sh
```

This checks the `SHA-256` digest of `certs/sfr2_certificates.tar.xz` ($91\,\mathrm{KB}$), re-verifies all $2{,}228$ interval certificates ($610{,}666$ rigorous `mpmath.iv` boxes plus a $25/25$ halved-rate negative control), confirms all $94{,}395$ exact rational regular pairs and classical thresholds, verifies $J_8$, $\mathrm{Paley}(29)$, $K_1 \square C_4$, and $G_{16}$ in exact `Fraction` arithmetic, and compiles `rows_enum.c` to certify all $309{,}039{,}182$ rows of $\mathbb{F}_2^5, \mathbb{F}_2^6, \mathbb{F}_2^7$.

## Directory Layout

- `paper.tex`, `paper.pdf` — Complete manuscript and compiled PDF.
- `verify/verify_all.sh` — End-to-end clean-checkout verification script.
- `verify/certs/sfr2_certificates.tar.xz`, `verify/certs/SHA256SUMS` — Archived JSON interval certificates and checksums.
- `verify/verify_arb_certs.py` — Independent rigorous `mpmath.iv` interval verifier for all $2{,}228$ certificates.
- `verify/verify_all_regular_pairs.py` — Exact rational verifier for regular pairs ($d \ge 7$), bounded-ratio tables, and classical Theorems 7.1--7.2.
- `verify/verify_barriers_and_f2.py`, `verify/rows_enum.c` — Exact verifier for $J_8$, $\mathrm{Paley}(29)$, $K_1 \square C_4$, $G_{16}$, and $\mathbb{F}_2^5, \mathbb{F}_2^6, \mathbb{F}_2^7$.
