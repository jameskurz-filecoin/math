module

public import StsE2E.NativeCounts

/-!
# Section 6. Balancing via a reversible single-path transfer

Send unit mass from a packing by splitting it uniformly among its positive
paths. Each target can receive mass only along negative paths. This avoids
any choice of a representative in each alternating-path fibre.
-/

@[expose] public section
namespace StsE2E
open Finset
noncomputable section

theorem weighted_transfer {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A B : Finset α) (p m : α → Finset β) (f : α → β → α)
    (hp : ∀ x ∈ A, 0 < (p x).card)
    (hf : ∀ x ∈ A, ∀ y ∈ p x, f x y ∈ B ∧ y ∈ m (f x y) ∧
      f (f x y) y = x ∧ (m (f x y)).card ≤ (p x).card) :
    A.card ≤ B.card := by
  let F : (Σ _ : α, β) → (Σ _ : α, β) := fun z => ⟨f z.1 z.2, z.2⟩
  have inv (z : Σ _ : α, β) (h : z ∈ A.sigma p) : F (F z) = z := by
    rcases z with ⟨x,y⟩
    obtain ⟨hx,hy⟩ := mem_sigma.mp h
    simp only [F, (hf x hx y hy).2.2.1]
  have inj : Set.InjOn F (A.sigma p) := fun z hz w hw he =>
    (inv z hz).symm.trans ((congrArg F he).trans (inv w hw))
  have sub : (A.sigma p).image F ⊆ B.sigma m := by
    intro w hw
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨(hf x hx y hy).1,(hf x hx y hy).2.1⟩
  suffices (A.card : ℝ) ≤ B.card by exact_mod_cast this
  calc
    _ = ∑ z ∈ A.sigma p, (1 : ℝ) / (p z.1).card := by
      rw [sum_sigma]
      conv_lhs => rw [← mul_one (A.card : ℝ), ← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro x hx
      dsimp only
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_self (by exact_mod_cast (hp x hx).ne')]
    _ ≤ ∑ z ∈ (A.sigma p).image F, (1 : ℝ) / (m z.1).card := by
      rw [sum_image inj]
      refine sum_le_sum fun ⟨x,y⟩ h => ?_
      obtain ⟨hx,hy⟩ := mem_sigma.mp h
      have h₁ := hf x hx y hy
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (card_pos.mpr ⟨y,h₁.2.1⟩))
        (Nat.cast_le.mpr h₁.2.2.2)
    _ ≤ ∑ z ∈ B.sigma m, (1 : ℝ) / (m z.1).card :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [sum_sigma]
      conv_rhs => rw [← mul_one (B.card : ℝ), ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro x _
      dsimp only
      rw [sum_const, nsmul_eq_mul, mul_one_div]
      by_cases h : (m x).card = 0
      · simp [h]
      · rw [div_self (by exact_mod_cast h)]

def degreeFibre {N I : ℕ} (d : Fin N → ℕ) : Finset (PackingLevel N I) :=
  univ.filter fun P => ∀ v, (leaveGraph N P.val).degree v = d v

def balanceList {N : ℕ} (d : Fin N → ℕ) (x y : Fin N) (v : Fin N) :=
  if v = x then d x - 2 else if v = y then d y + 2 else d v

theorem flip_positive_path {N I : ℕ} (P : PackingLevel N I) {x y : Fin N}
    (hxy : x ≠ y) (γ : Finset (AugV N 0))
    (hγ : γ ∈ posPaths (packingLevelEquivColoredZero N I P) x y) :
    let A := packingLevelEquivColoredZero N I P
    let Q := flipPackingPaths P hxy {γ}
    let B := packingLevelEquivColoredZero N I Q
    posPaths B x y = (posPaths A x y).erase γ ∧
    negPaths B x y = insert γ (negPaths A x y) ∧
    (∀ v, (leaveGraph N Q.val).degree v =
      balanceList (fun a => (leaveGraph N P.val).degree a) x y v) := by
  classical
  intro A Q B
  have hp : γ ∈ altPaths A x y ∧ pathCharge A x y γ = 2 := mem_filter.mp hγ
  have ht : ({γ} : Finset _) ⊆ altPaths A x y := singleton_subset_iff.mpr hp.1
  have he : B = flipPathSubset A hxy {γ} ht := by
    unfold B Q
    rw [flipPackingPaths_eq P hxy ht]
    exact (packingLevelEquivColoredZero N I).apply_symm_apply (flipPathSubset A hxy {γ} ht)
  have halt : altPaths B x y = altPaths A x y := by rw [he, flipPathSubset_altPaths]
  have hc (δ) (hδ : δ ∈ altPaths A x y) :
      pathCharge B x y δ = if δ = γ then -pathCharge A x y δ else pathCharge A x y δ := by
    rw [he, flipPathSubset_pathCharge _ _ _ _ hδ]; simp only [mem_singleton]
  have hpos : posPaths B x y = (posPaths A x y).erase γ := by
    ext δ
    simp only [posPaths,mem_filter,mem_erase,halt]
    by_cases hδ : δ ∈ altPaths A x y
    · by_cases hd : δ = γ
      · subst δ; norm_num [hc _ hp.1, hp.2]
      · simp [hδ,hc _ hδ,hd]
    · simp [hδ]
  have hneg : negPaths B x y = insert γ (negPaths A x y) := by
    ext δ
    simp only [negPaths,mem_filter,mem_insert,halt]
    by_cases hd : δ = γ
    · subst δ; simp [hp.1,hc _ hp.1,hp.2]
    · by_cases hδ : δ ∈ altPaths A x y
      · simp [hd,hδ,hc _ hδ]
      · simp [hd,hδ]
  refine ⟨hpos,hneg,?_⟩
  have hdiff := degree_diff_eq_two_mul_path_imbalance B hxy
  have hdiff' := degree_diff_eq_two_mul_path_imbalance A hxy
  have hn : γ ∉ negPaths A x y := by norm_num [negPaths, hp.2]
  have hpa : γ ∈ posPaths A x y := hγ
  rw [hpos,hneg,card_erase_of_mem hpa,card_insert_of_notMem hn,
    Nat.cast_sub (card_pos.mpr ⟨γ,hpa⟩),Nat.cast_add,Nat.cast_one] at hdiff
  have hs : ((coloredLeaveGraph B).degree x : ℝ) + (coloredLeaveGraph B).degree y =
      ((coloredLeaveGraph A).degree x : ℝ) + (coloredLeaveGraph A).degree y := by
    rw [he]
    obtain ⟨a,b⟩ := swapComponent_degree_anchors A hxy _ (subset_biUnion_isSwitchClosed _ hxy ht)
    rw [sum_sub_distrib] at a
    rw [sum_sub_distrib] at b
    unfold flipPathSubset
    linarith
  have hx : (coloredLeaveGraph B).degree x + 2 = (coloredLeaveGraph A).degree x := by
    exact_mod_cast (show ((coloredLeaveGraph B).degree x : ℝ) + 2 = (coloredLeaveGraph A).degree x by linarith)
  have hy : (coloredLeaveGraph B).degree y = (coloredLeaveGraph A).degree y + 2 := by
    exact_mod_cast (show ((coloredLeaveGraph B).degree y : ℝ) = (coloredLeaveGraph A).degree y + 2 by linarith)
  intro v
  have hA (a) : (leaveGraph N P.val).degree a = (coloredLeaveGraph A).degree a :=
    (coloredLeave_degree_eq A a).symm
  have hB (a) : (leaveGraph N Q.val).degree a = (coloredLeaveGraph B).degree a :=
    (coloredLeave_degree_eq B a).symm
  simp only [hA,hB,balanceList]
  split_ifs with h1 h2
  · subst v; omega
  · subst v; exact hy
  · rw [he]; exact swapComponent_degree_off_anchors A hxy _ _ h1 h2

theorem degreeFibre_balance {N I : ℕ} (d : Fin N → ℕ) {x y : Fin N}
    (hxy : x ≠ y) (hgap : d y + 4 ≤ d x) :
    (degreeFibre (I := I) d).card ≤ (degreeFibre (I := I) (balanceList d x y)).card := by
  classical
  let A := packingLevelEquivColoredZero N I
  let p := fun P => posPaths (A P) x y
  let m := fun P => negPaths (A P) x y
  have gap (P : PackingLevel N I) (hP : P ∈ degreeFibre d) :
      (m P).card + 2 ≤ (p P).card := by
    have h := degree_diff_eq_two_mul_path_imbalance (A P) hxy
    have hdeg (a : Fin N) : (coloredLeaveGraph (A P)).degree a = d a :=
      (coloredLeave_degree_eq (A P) a).trans ((mem_filter.mp hP).2 a)
    rw [hdeg,hdeg] at h
    unfold p m
    exact_mod_cast (show ((negPaths (A P) x y).card : ℝ) + 2 ≤ (posPaths (A P) x y).card by
      linarith [show (d y : ℝ) + 4 ≤ d x by exact_mod_cast hgap])
  apply weighted_transfer _ _ p m (fun P γ => flipPackingPaths P hxy {γ})
    (fun P hP => by have := gap P hP; omega)
  intro P hP γ hγ
  obtain ⟨_,hm,hd⟩ := flip_positive_path P hxy γ hγ
  have hsub : ({γ} : Finset _) ⊆ altPaths (A P) x y :=
    singleton_subset_iff.mpr (mem_filter.mp hγ).1
  have hlist : (fun v => (leaveGraph N P.val).degree v) = d := funext (mem_filter.mp hP).2
  refine ⟨mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩, ?_,
    flipPackingPaths_involutive P hxy hsub, ?_⟩
  · rw [hd, hlist]
  · unfold m A; rw [hm]; exact mem_insert_self _ _
  · have hl := card_insert_le γ (m P)
    have hh := gap P hP
    unfold m A at hl hh ⊢
    rw [hm]
    omega

lemma leaveGraph_degree_odd_of_even {n : ℕ} (heven : Even n)
    {P : Finset (Finset (Fin n))} (hP : IsPartialSTS n P) (v : Fin n) :
    Odd ((leaveGraph n P).degree v) := by
  classical
  -- Count pairs `{v, w}` (`w ≠ v`): either in `leaveGraph` or in a unique block `B ∈ P` containing `v`.
  let U : Finset (Fin n) := (leaveGraph n P).neighborFinset v
  let Bv : Finset (Finset (Fin n)) := P.filter (fun B => v ∈ B)
  let C : Finset (Fin n) := Bv.biUnion (fun B => B.erase v)
  have hdisj : Disjoint U C := by
    rw [Finset.disjoint_left]
    intro w hwU hwC
    have hadj : (leaveGraph n P).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwU
    obtain ⟨B, hBv, hwB⟩ := Finset.mem_biUnion.mp hwC
    rcases Finset.mem_filter.mp hBv with ⟨hBP, hvB⟩
    exact hadj.2 B hBP ⟨hvB, (Finset.mem_erase.mp hwB).2⟩
  have hunion : U ∪ C = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, U, C, Bv,
      SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro (hadj | ⟨B, ⟨_, _⟩, hne, _⟩)
      · exact hadj.1.symm
      · exact hne
    · intro hwv
      by_cases hex : ∃ B ∈ P, v ∈ B ∧ w ∈ B
      · obtain ⟨B, hBP, hvB, hwB⟩ := hex
        exact Or.inr ⟨B, ⟨hBP, hvB⟩, hwv, hwB⟩
      · push Not at hex
        exact Or.inl ⟨hwv.symm, fun B hBP ⟨hvB, hwB⟩ => hex B hBP hvB hwB⟩
  have hC_card : C.card = 2 * Bv.card := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ B ∈ Bv, (B.erase v).card = 2 := fun B hB => by
        rcases Finset.mem_filter.mp hB with ⟨hBP, hvB⟩
        rw [Finset.card_erase_of_mem hvB, hP.1 B hBP]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro B₁ h1 B₂ h2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_filter.mp h1 with ⟨hB1P, hv1⟩
      rcases Finset.mem_filter.mp h2 with ⟨hB2P, hv2⟩
      rcases Finset.mem_erase.mp hw1 with ⟨hwv, hw1'⟩
      rcases Finset.mem_erase.mp hw2 with ⟨_, hw2'⟩
      exact hne (isPartialSTS_unique_block hP hwv.symm hB1P hv1 hw1' hB2P hv2 hw2')
  have htot : U.card + C.card = n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  obtain ⟨k,hk⟩ := heven
  have hn : 0 < n := Nat.zero_lt_of_lt v.isLt
  change Odd U.card
  exact ⟨k - Bv.card - 1, by omega⟩

theorem balance_energy_decreases {N : ℕ} (d : Fin N → ℕ) {x y : Fin N}
    (hxy : x ≠ y) (hgap : d y + 4 ≤ d x) :
    ∑ v, (balanceList d x y v) ^ 2 < ∑ v, d v ^ 2 := by
  have decomp (f : Fin N → ℕ) : ∑ v, f v =
      ∑ v ∈ (univ.erase x).erase y, f v + f y + f x := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hxy.symm, mem_univ _⟩), sum_erase_add _ _ (mem_univ _)]
  rw [decomp (fun v => (balanceList d x y v) ^ 2), decomp (fun v => d v ^ 2)]
  have he : ∑ v ∈ (univ.erase x).erase y, balanceList d x y v ^ 2 =
      ∑ v ∈ (univ.erase x).erase y, d v ^ 2 := by
    apply sum_congr rfl
    intro v hv
    obtain ⟨hy,hv'⟩ := mem_erase.mp hv
    simp [balanceList,hy,(mem_erase.mp hv').1]
  rw [he]
  simp only [balanceList, hxy.symm, ↓reduceIte]
  have h : d x = d x - 2 + 2 := by omega
  nlinarith [congrArg (fun t : ℕ => t ^ 2) h]

theorem degreeFibre_maximal {N I H : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) (d : Fin N → ℕ) :
    (degreeFibre (I := I) d).card ≤ (degreeFibre (I := I) (fun _ : Fin N => H)).card := by
  classical
  induction d using WellFounded.induction (measure (fun a : Fin N → ℕ => ∑ v, a v ^ 2)).wf with
  | h d ih =>
    by_cases hd : d = fun _ => H
    · rw [hd]
    by_cases hn : (degreeFibre (I := I) d).Nonempty
    · obtain ⟨P,hP⟩ := hn
      have hv := (mem_filter.mp hP).2
      have hsum := leaveGraph_sum_degrees P
      simp_rw [hv] at hsum
      have hsum' : ∑ v, d v = ∑ _v : Fin N, H := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      have odd (v : Fin N) : Odd (d v) := by
        rw [← hv]; exact leaveGraph_degree_odd_of_even hN P.2.1 v
      obtain ⟨z,hz⟩ := Function.ne_iff.mp hd
      change d z ≠ H at hz
      obtain ⟨x,hx⟩ : ∃ x, H < d x := by
        by_contra! h
        have lt : ∑ v, d v < ∑ _v : Fin N, H :=
          sum_lt_sum (fun v _ => h v) ⟨z, mem_univ _, lt_of_le_of_ne (h z) hz⟩
        exact lt.ne hsum'
      obtain ⟨y,hy⟩ : ∃ y, d y < H := by
        by_contra! h
        have lt : ∑ _v : Fin N, H < ∑ v, d v :=
          sum_lt_sum (fun v _ => h v) ⟨x, mem_univ _, hx⟩
        exact lt.ne hsum'.symm
      have hxy : x ≠ y := by intro h; subst x; omega
      have hgap : d y + 4 ≤ d x := by
        obtain ⟨a,ha⟩ := odd x
        obtain ⟨b,hb⟩ := odd y
        obtain ⟨c,hc⟩ := hH
        omega
      exact (degreeFibre_balance d hxy hgap).trans
        (ih (balanceList d x y) (balance_energy_decreases d hxy hgap))
    · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]; exact Nat.zero_le _

theorem packingCount_le_regular {N I H : ℕ} (hN : Even N) (hH : Odd H)
    (he : N * H + 6 * I = N * (N - 1)) :
    packingCount N I ≤ N ^ N * regularCount N I H := by
  classical
  let fib := fun f : Fin N → Fin N => degreeFibre (I := I) (fun v => (f v).val)
  have cover : (univ : Finset (PackingLevel N I)) ⊆ univ.biUnion fib := by
    intro P _
    let f : Fin N → Fin N := fun v => ⟨(leaveGraph N P.val).degree v, by
      simpa using (leaveGraph N P.val).degree_lt_card_verts v⟩
    exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  have hc : (degreeFibre (I := I) (fun _ : Fin N => H)).card = regularCount N I H := by
    rw [← pinnedFamily_terminal]
    congr 1
    ext P
    simp only [degreeFibre,pinnedFamily,mem_filter,mem_univ,true_and]
    exact ⟨fun h v _ => h v, fun h v => h v v.isLt⟩
  calc
    packingCount N I = (univ : Finset (PackingLevel N I)).card := card_univ.symm
    _ ≤ (univ.biUnion fib).card := card_le_card cover
    _ ≤ ∑ f : Fin N → Fin N, (fib f).card := card_biUnion_le
    _ ≤ ∑ _f : Fin N → Fin N, regularCount N I H :=
      sum_le_sum fun f _ => (degreeFibre_maximal hN hH he (fun v => (f v).val)).trans hc.le
    _ = _ := by simp

theorem reserve_regular_pos (r : ReserveSplit) (hh : 2 ≤ r.H) :
    0 < regularCount r.N r.I r.H := by
  have hn := r.hH_le
  have hs : r.H + 1 ≤ r.N := by unfold ReserveSplit.N; omega
  have hm := r.hH_mod
  have he : r.N * r.H + 6 * r.I = r.N * (r.N - 1) := by
    rw [show 6 * r.I = r.N * (r.N - 1 - r.H) from Nat.mul_div_cancel' r.six_dvd_I_num,
      ← Nat.left_distrib]
    congr 1; omega
  have hodd : Odd r.H := ⟨r.H / 2, by omega⟩
  have hs' := packingCount_le_regular (even_iff_two_dvd.mpr r.even_N) hodd he
  have hp : 0 < packingCount r.N r.I := Fintype.card_pos_iff.mpr
    (packingLevel_nonempty_of_leave (by omega) (by nlinarith))
  exact Nat.pos_of_mul_pos_left (hp.trans_le hs')

end
end StsE2E
