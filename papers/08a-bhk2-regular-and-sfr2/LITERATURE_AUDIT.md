# Literature & Citation Audit — BHK $k = 2$ Papers (08A & Companion 08B)

**Updated:** December 25, 2026  
**Scope:** Live Crossref, OpenAlex, Zenodo, and arXiv verification of every cited paper, DOI, exact numerical constant, and novelty claim across Paper 08A (`papers/08a-bhk2-regular-and-sfr2/paper.tex`) and its companion manuscript Paper 08B (planar girth $\ge 6$ and $d$-degenerate packing).

---

## 1. Executive Novelty Verdict

An exhaustive citation audit was performed across:
- **All works indexed in OpenAlex citing Brešar, Henning, and Klavžar (2006)** (`10.11650/twjm/1500557305`) from 2007 through December 2026;
- **All works citing Krop and Davila (2020)** (`10.20429/tag.2020.070104`) through December 2026;
- **Recent 2026 arXiv and Zenodo preprints on Vizing's conjecture**, including Steiner (2026, `arXiv:2606.14414`), Aliabadi and Krop (2026, `arXiv:2607.01109`), Wu and Peng (Dec 2026, `10.5281/zenodo.25285945`), and Yu (Dec 2026, `10.5281/zenodo.25296489`), as well as random-graph Vizing literature (Contractor and Krop 2015, `arXiv:1502.00708`) and bounded-arboricity / $d$-degenerate dominating-set LP literature (Bansal and Umboh 2017, `10.1016/j.ipl.2017.01.011`; Sun 2021, `10.1007/978-3-030-92702-8_3`).

### Prior Exact Classes and Benchmarks for Question 1.1 ($\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$)
1. **All classes satisfying Vizing's original conjecture** ($\gamma(G \square H) \ge \gamma(G)\gamma(H)$, since $\gamma_{\{2\}} \ge \gamma$): decomposable graphs and class $\mathcal{A}_0$ (Barcalkin–German 1979, including trees and $\rho = \gamma$), type-$\mathcal{X}$ graphs (Hartnell–Rall 1995), chordal graphs (Aharoni–Szabó 2009), fair-reception graphs with $\mathrm{FR}(H) \ge \gamma(H)$ (Brešar–Rall 2009), and graphs with $\gamma \le 3$.
2. **Claw-free graphs** (Krop–Davila 2020, *Theory Appl. Graphs* 7(1), Art. 4, `10.20429/tag.2020.070104`, `arXiv:1708.01656`): proved the stronger Roman $\{2\}$-domination bound $\gamma_{\{2\}}(G \square H) \ge \gamma_{R2}(G \square H) \ge \gamma(G)\gamma(H)$ whenever $G$ is claw-free. Also explicitly noted that Brešar, Henning, and Klavžar (2006) posed $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$ as a question.
3. **Fractional product lower bound:** Fisher (1994)'s argument for $\gamma(G \square H) \ge \gamma_f(G)\gamma(H)$ adapts directly to $\gamma_{\{2\}}(G \square H) \ge \gamma_f(G)\gamma_{\{2\}}(H) \ge 2\gamma_f(G)\gamma_f(H)$, settling any pair with $2\gamma_f(G)\gamma_f(H) \ge \gamma(G)\gamma(H)$.
4. **Multiplicative / weaker Vizing-type bounds for $\{k\}$-domination:** Brešar–Henning–Klavžar (2006), Hou–Lu (2009), Pilipczuk–Pilipczuk–Škrekovski (2012), John–Suen (2013), and Choudhary–Margulies–Hicks (2015, $\gamma_{\{k\}}(G)\gamma_{\{k\}}(H) \le 2k\gamma_{\{k\}}(G \square H)$).
5. **Universal constant-factor bounds for Vizing's conjecture ($\gamma(G \square H) \ge c\gamma(G)\gamma(H)$):** Clark–Suen (2000, $c = 1/2$), Suen–Tarr (2012), Steiner (2026, `arXiv:2606.14414`, $c = (5+\sqrt{73})/24 \approx 0.5643$ via capacity-$2$ packing $\rho_2$), and unrefereed 2026 preprints by Aliabadi–Krop (2026, `arXiv:2607.01109`, claiming $c = 2/3$ using $\rho_2$), Wu–Peng (Dec 2026, `10.5281/zenodo.25285945`, claiming $c = 73/100$), and Yu (Dec 2026, `10.5281/zenodo.25296489`, claiming $c = 149/200$). None of these establishes the exact factor-$1$ inequality $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$ for the classes below.
6. **Random graphs:** Contractor and Krop (2015, `arXiv:1502.00708`, *"Vizing's conjecture for almost all pairs of graphs"*) established Vizing's conjecture for almost all pairs $(G,H)$ under order constraints linking both factors ($|V(G)| \ge \gamma(G)\gamma(H)$ and $|V(H)| \ge \gamma(G)\gamma(H)$). By contrast, our Corollary 5.6 holds for asymptotically almost every $H \sim G(n,p)$ whenever $np/\ln n \to \infty$ (strictly above the connectivity threshold $\ln n/n$) against **every** finite simple graph $G$, with **no order restriction on $G$**.
7. **Bounded-arboricity / $d$-degenerate dominating-set LP bounds (relevant to Companion Paper 08B):** Bansal and Umboh (2017, *Inform. Process. Lett.* 122:21–24, `10.1016/j.ipl.2017.01.011`) gave an $O(\alpha)$ ($3\alpha$) LP rounding bound for minimum dominating set on graphs of arboricity $\alpha$, and Sun (2021, WAOA 2021, LNCS 12982:39–47, `10.1007/978-3-030-92702-8_3`) improved the weighted LP integrality gap to $\alpha + 1$. Companion Paper 08B establishes the sharp unweighted capped-packing bound $\gamma_H(T) \le \Phi_d(H;T) \le d\gamma_f(H;T)$ for $d$-degenerate graphs (giving $\gamma_{R,f}(H) \ge \gamma(H)$ at $d = 2$) and the universal max-domination rounding theorem.

### Strictly New Results Confirmed (Zero Overlap Through December 2026)
No published paper or preprint through December 2026 establishes any of the following:
- **Set-Level Server Fair Reception ($\mathrm{SFR}_2$)** and the column-level potential **$\theta(H)$**, proving $\gamma_{\{2\}}(G \square H) \ge \mathrm{SFR}_2(H)\gamma(G) \ge \theta(H)\gamma(G)$ with zero $\rho(G)$ loss.
- **Exact affirmative resolution of Question 1.1 ($\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma(H)$)** against *every* finite simple graph $G$ for:
  - **every $d$-regular graph of every degree $d \ge 0$** (Paper 08A, Theorem 5.4 — relying only on Bujtás–Klavžar (2016) Theorem 1 for $5 \le d \le 73$ and completely self-contained via Lemma 5.1 for $d \ge 74$);
  - **all graphs with $\Delta(H) \le 4$** (leaves permitted; Paper 08A, Theorem 4.1);
  - **all nearly regular large-degree graphs** ($\delta(H) \ge 2999$, $\Delta(H)+1 \le 1.02(\delta(H)+1)$; Paper 08A, Theorem 5.5) and consequently **asymptotically almost every Erdős–Rényi random graph $G(n,p)$ strictly above the connectivity threshold ($np/\ln n \to \infty$)** against every finite graph $G$ with no order restriction on $G$ (Paper 08A, Corollary 5.6);
  - **dense-target graphs, false-twin blow-ups**, and a certificate-free by-hand proof for dense $G(n,p)$ ($n^{-1/5} \le p \le 1/2$) (Paper 08A, Theorem 5.7 and Corollary 5.8);
  - **all planar and projective-planar graphs of girth at least $6$** (unbounded degree) and **all $1$-subdivisions** (Companion Paper 08B).
- **Exact refutation** of the stronger inequality $\gamma_{\{2\}}(G \square H) \ge \gamma(G)\gamma_{\{2\}}(H)$ (for graphs without isolated vertices) on $H = C_4$ and $H = P_4$, and the sharp constant $\inf_G \gamma_{\{2\}}(G \square C_4)/\gamma(G) = 8/3$ (Paper 08A, Theorem 3.1 and Corollary 3.3).
- **Non-transfer of $\theta$ and $\mathrm{SFR}_2$ to Italian domination** at $G = K_1, H = C_4$ ($2 < 8/3$; Paper 08A, Proposition 2.5).
- **Sharp uniform column-sampling ceilings under `(L1)`--`(L2)` alone:** pure by-hand non-asymptotic failure at $p = 4/(d+4)$ for all $d \ge 3$ and all $k \ge 1, \rho \ge 0$, with $p_{\mathrm{iso}}(d) < 4/(d+4) < (1+\ln(d+1))/(d+1)$ for all $d \ge 4$ (Paper 08A, Theorem 6.1), and a $3$-row exact-rational $d = 8$ barrier giving weighted cost $\ge 1.0049951 > 1$ for all $k \ge 1, \rho \ge 0$ (Paper 08A, Theorem 6.3).

### Recent 2025–2026 Citing Works Checked (Confirmed Orthogonal)
All 2025–2026 works citing BHK (2006) treat different problems: grids (Lee–Liu `arXiv:2502.00134`; Bakhodirkhodzhaev 2026; Fang 2026), rooted products (Kim 2025; Cabrera Martínez et al. 2026), and secure integer domination (Gowtham Priya 2025).

---

## 2. Verification of External Domination & Combinatorial Bounds

| Result / Constant | Source | Verification Status | Used in Paper 08A? |
|---|---|---|---|
| $\gamma(G) \le n/2$ ($\delta \ge 1$) | Ore (1962), *Theory of Graphs*, AMS Colloq. Publ. 38, DOI `10.1090/coll/038` | **Directly verified** (classical; formalized in Lean 4) | Yes (Theorem 2.2, $T_1$ domination) |
| Half-integrality of fractional matching polytope ($2/3$-integrality) | Balinski (1965), *Management Sci.* 12(3):253–313, DOI `10.1287/mnsc.12.3.253` | **Directly verified** via Crossref | Yes (Lemma 5.1, concave cover step) |
| $\gamma(G) \le 2n/5$ ($\delta \ge 2$, 7 exceptions on $\le 7$ vertices) | McCuaig–Shepherd (1989), *J. Graph Theory* 13(6):749–762, DOI `10.1002/jgt.3190130610` | **Directly verified** via Crossref | Yes (Theorem 4.1, $F \cap C = \emptyset$; 7-vertex exceptions checked in `Fraction`) |
| $\gamma(K; V\setminus X)$ bound $\frac{1}{8}(3|K| + 5|X| + \mathrm{sc} + \mathrm{bc} + 2\delta_1)$ | Henning–Schiermeyer–Yeo (2011), *Electron. J. Combin.* 18(1), #P12, DOI `10.37236/499` | **Directly verified** via Crossref & EJC Theorem 4 | Yes (Theorem 4.1, $F \cap C \neq \emptyset$) |
| $\gamma(G) \le n/3$ ($\delta \ge 5$) | Bujtás (2021), *Discuss. Math. Graph Theory* 41(3):763–783, DOI `10.7151/dmgt.2339`, `arXiv:1912.13499` | **Directly verified** via Crossref + arXiv | Quick Corollary 2.4(ii) only; **NOT required** by Theorem 5.4 (all $d$-regular graphs) |
| $\gamma(G) \le \frac{127}{418}n$ ($\delta \ge 6$) & $\frac{2}{7}n$ ($\delta \ge 7$) | Bujtás–Henning (2021, `10.1016/j.disc.2021.112449`; 2025, `10.1016/j.disc.2025.114424`) | Crossref-verified metadata | **Eliminated completely!** Neither constant is used anywhere in Paper 08A. |
| Theorem 1 bounds for all $d \ge 5$ (used for $5 \le d \le 73$) | Bujtás–Klavžar (2016), *Graphs Combin.* 32(2):511–519, DOI `10.1007/s00373-015-1585-7`, `arXiv:1410.4334` | **Directly verified line-by-line!** Abstract illustrates $5 \le \delta \le 50$; Theorem 1 holds for all $d \ge 5$. Hypotheses (i)–(vi) verified in exact `Fraction` (`verify/verify_bk.py`) for $5 \le d \le 81$; beats $G(N)$ for $5 \le d \le 73$. | Yes (Theorem 5.4 for $5 \le d \le 73$; $d \ge 74$ is self-contained via $G(N)$) |
| $\gamma(G) \le \frac{1+\ln(\delta+1)}{\delta+1}n$ | Arnautov (1974), *Prikl. Mat. i Programmirovanie* 11:3–8; Payan (1975), *Cahiers Centre Études Recherche Opér.* 17:307–317 | **Directly verified** (classical; also implied by Lemma 5.1) | Yes (Theorem 6.1 ceiling comparison) |
| Almost-regular large-girth $\gamma \ge (1-\varepsilon)n\ln d / d$ | Yuster (2001), *The domatic number of regular and almost regular graphs*, `arXiv:math/0111257`, Theorem 3.1 | **Directly verified** via arXiv | Yes (Section 6 discussion after Theorem 6.1) |

---

## 3. Master Verified Bibliography Table

Every DOI and identifier below was verified against `api.crossref.org`, `api.openalex.org`, `zenodo.org/api`, or `arxiv.org` through December 25, 2026:

1. **Aharoni & Szabó (2009)** — *Vizing's conjecture for chordal graphs*, Discrete Math. 309(6):1766–1768. DOI: `10.1016/j.disc.2008.02.025`.
2. **Aliabadi & Krop (2026)** — *A $2/3$ bound for Vizing's conjecture*, unrefereed preprint (2026). `arXiv:2607.01109`.
3. **Arnautov (1974)** — *Estimation of the exterior stability number of a graph by means of the minimal degree of the vertices*, Prikl. Mat. i Programmirovanie 11:3–8 (Russian).
4. **Balinski (1965)** — *Integer programming: methods, uses, computations*, Management Sci. 12(3):253–313. DOI: `10.1287/mnsc.12.3.253`.
5. **Bansal & Umboh (2017)** — *Tight approximation bounds for dominating set on graphs of bounded arboricity*, Inform. Process. Lett. 122:21–24. DOI: `10.1016/j.ipl.2017.01.011`. *(Companion Paper 08B context.)*
6. **Barcalkin & German (1979)** — *The external stability number of the Cartesian product of graphs*, Bul. Akad. Štiince RSS Moldoven. 1979(1):5–8 (Russian).
7. **Brešar, Dorbec, Goddard, Hartnell, Henning, Klavžar & Rall (2012)** — *Vizing's conjecture: a survey and recent results*, J. Graph Theory 69(1):46–76. DOI: `10.1002/jgt.20565`.
8. **Brešar, Henning & Klavžar (2006)** — *On integer domination in graphs and Vizing-like problems*, Taiwanese J. Math. 10(5):1317–1328. DOI: `10.11650/twjm/1500557305`.
9. **Brešar & Rall (2009)** — *Fair reception and Vizing's conjecture*, J. Graph Theory 61(1):45–54. DOI: `10.1002/jgt.20366`.
10. **Bujtás (2021)** — *Domination number of graphs with minimum degree five*, Discuss. Math. Graph Theory 41(3):763–783. DOI: `10.7151/dmgt.2339` (`arXiv:1912.13499`).
11. **Bujtás & Klavžar (2016)** — *Improved upper bounds on the domination number of graphs with minimum degree at least five*, Graphs Combin. 32(2):511–519. DOI: `10.1007/s00373-015-1585-7` (`arXiv:1410.4334`).
12. **Chellali, Haynes, Hedetniemi, Hedetniemi & McRae (2016)** — *A Roman domination chain*, Graphs Combin. 32(1):79–92. DOI: `10.1007/s00373-015-1566-x`.
13. **Choudhary, Margulies & Hicks (2015)** — *Integer domination of Cartesian product graphs*, Discrete Math. 338(7):1239–1242. DOI: `10.1016/j.disc.2015.01.032` (`arXiv:1209.1842`).
14. **Clark & Suen (2000)** — *An inequality related to Vizing's conjecture*, Electron. J. Combin. 7(1), #N4. DOI: `10.37236/1542`.
15. **Contractor & Krop (2015)** — *Vizing's conjecture for almost all pairs of graphs*, preprint (2015). `arXiv:1502.00708`.
16. **Domke, Hedetniemi, Laskar & Fricke (1991)** — *Relationships between integer and fractional parameters of graphs*, in *Graph Theory, Combinatorics, and Applications*, Vol. 1 (Y. Alavi et al., eds.), Wiley, New York, pp. 371–387.
17. **Farber (1984)** — *Domination, independent domination, and duality in strongly chordal graphs*, Discrete Appl. Math. 7(2):115–130. DOI: `10.1016/0166-218x(84)90061-1`. *(Companion Paper 08B.)*
18. **Fisher (1994)** — *Domination, fractional domination, 2-packing, and graph products*, SIAM J. Discrete Math. 7(3):493–498. DOI: `10.1137/s0895480191217806`.
19. **Henning & Klostermeyer (2017)** — *Italian domination in trees*, Discrete Appl. Math. 217:557–564. DOI: `10.1016/j.dam.2016.09.035`.
20. **Henning, Schiermeyer & Yeo (2011)** — *A new bound on the domination number of graphs with minimum degree two*, Electron. J. Combin. 18(1), #P12. DOI: `10.37236/499`.
21. **Hou & Lu (2009)** — *On the $\{k\}$-domination number of Cartesian products of graphs*, Discrete Math. 309(10):3413–3419. DOI: `10.1016/j.disc.2008.07.030`.
22. **John & Suen (2013)** — *Graph products and integer domination*, Discrete Math. 313(3):217–224. DOI: `10.1016/j.disc.2012.10.008`.
23. **Krop & Davila (2020)** — *On a Vizing-type integer domination conjecture*, Theory Appl. Graphs 7(1), Art. 4, pp. 1–7. DOI: `10.20429/tag.2020.070104` (`arXiv:1708.01656`).
24. **McCuaig & Shepherd (1989)** — *Domination in graphs with minimum degree two*, J. Graph Theory 13(6):749–762. DOI: `10.1002/jgt.3190130610`.
25. **Ore (1962)** — *Theory of Graphs*, AMS Colloquium Publications, Vol. 38, Providence, RI. DOI: `10.1090/coll/038`.
26. **Payan (1975)** — *Sur le nombre d'absorption d'un graphe simple*, Cahiers Centre Études Recherche Opér. 17:307–317.
27. **Pilipczuk, Pilipczuk & Škrekovski (2012)** — *Some results on Vizing's conjecture and related problems*, Discrete Appl. Math. 160(16–17):2484–2490. DOI: `10.1016/j.dam.2012.06.011`.
28. **Steiner (2026)** — *A constant-factor step towards Vizing's conjecture*, preprint (2026). `arXiv:2606.14414`.
29. **Suen & Tarr (2012)** — *An improved inequality related to Vizing's conjecture*, Electron. J. Combin. 19(1), #P8. DOI: `10.37236/15`.
30. **Sun (2021)** — *An improved approximation bound for minimum weight dominating set on graphs of bounded arboricity*, in *Approximation and Online Algorithms (WAOA 2021)*, Lecture Notes in Comput. Sci., Vol. 12982, Springer, pp. 39–47. DOI: `10.1007/978-3-030-92702-8_3`. *(Companion Paper 08B context.)*
31. **Vizing (1968)** — *Some unsolved problems in graph theory*, Russian Math. Surveys 23(6):125–141. DOI: `10.1070/rm1968v023n06abeh001252`.
32. **Wu & Peng (2026)** — *A seventy-three hundredths domination bound for Cartesian products of graphs*, unrefereed preprint (Dec 2026). DOI: `10.5281/zenodo.25285945`.
33. **Yu (2026)** — *A strict $149/200$ bound for domination in Cartesian products of graphs*, unrefereed preprint (Dec 2026). DOI: `10.5281/zenodo.25296489`.
34. **Yuster (2001)** — *The domatic number of regular and almost regular graphs*, preprint (2001). `arXiv:math/0111257`.
