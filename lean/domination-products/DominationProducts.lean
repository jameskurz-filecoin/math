module

public import DominationProducts.Defs
public import DominationProducts.CoveringLemma
public import DominationProducts.CFR
public import DominationProducts.LemmaEPrime
public import DominationProducts.ProductPacking
public import DominationProducts.Theorem3And4

/-!
# Domination Products: Lean 4.37.0 Formalization Suite

Root entry point exporting all verified theorem suites over Mathlib's
`SimpleGraph.boxProd`, with `module` headers throughout and standard axioms only:
- `DominationProducts.Defs`: Core definitions for domination, `{2}`-domination,
  Italian domination, fractional domination, and fractional packings
- `DominationProducts.CoveringLemma`: Regularity-free concave greedy--fractional-matching
  cover lemma (`regularity_free_cover_lemma`, `domNum_le_add_coveringG`,
  `concave_greedy_matching_cover`, `domNum_le_coveringG`)
- `DominationProducts.CFR`: Weighted Coupled Fair Reception (`cfr_two_cover`,
  `vizing_of_cfr_rat`) and exact singleton price identities
- `DominationProducts.LemmaEPrime`: Finite deterministic weighted-CFR core
  (`vizing_of_lemma_E_prime`)
- `DominationProducts.ProductPacking`: Three-line Italian and `{2}`-domination
  product packing theorems (`italian_product_packing_frac`,
  `italianDomNum_boxProd_ge_packing`, `twoDomNum_boxProd_ge_packing`)
- `DominationProducts.Theorem3And4`: End-to-end slope-four bound (`vizing_four_bound`),
  universal `11/12` classical gap bound (`theorem3_eleven_twelfths`), general
  bounded-ratio classical pairs (`theorem4_general`), and exact `d`-regular pairs
  for all `d ≥ 27` (`theorem4_regular_ge_27`) with zero external cover hypotheses
-/
