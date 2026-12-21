module

public import PropertyBThree.RadhakrishnanSrinivasan

/-!
# Cherkashin–Kozik (2015): Global and Local Lower Bounds for Hypergraph $r$-Colouring

This module formalizes Theorems 2 and 3 of D. D. Cherkashin and J. Kozik,
*"A note on random greedy coloring of uniform hypergraphs"*, Random Structures & Algorithms
**47** (2015), 407–413 (`arXiv:1310.1368`), together with the bridge to
`Hypergraph.minChromaticEdges n (r + 1)` from `google-deepmind/formal-conjectures`:

- **General $r$-colourability threshold $m(n, r)$ (`propertyBNumberR`):**
  - `propertyBNumberR_two_eq`: `propertyBNumberR n 2 = propertyBNumber n`.
  - `minChromaticEdges_succ_eq_propertyBNumberR`: for all `n ≥ 2` and `r ≥ 1`,
    `Hypergraph.minChromaticEdges n (r + 1) = (propertyBNumberR n r : ℕ∞)`.
- **Discrete birth-time short-edge & conflicting $r$-chain probability bounds:**
  - `am_gm_fin`: elementary AM–GM inequality on `Fin r → ℝ` via `1 + x ≤ exp x`.
  - `fprob_shortEvent_le`: `Pr(shortEvent L f) ≤ n · (L / M) ^ (n - 1)`.
  - `fprob_chainEvent_le`: `Pr(chainEvent L s) ≤ ((M - r L) / M) ^ (r - 1) · ((M + r - 1) / (M r)) ^ (r (n - 2))`.
- **Cherkashin–Kozik Theorem 2 (Global $r$-colouring lower bound):**
  - `hypergraphColorable_of_ck_global`, `cherkashin_kozik_rColor_lower`,
    `cherkashin_kozik_rColor_isBigO`, `cherkashin_kozik_minChromaticEdges_isBigO`:
    for every fixed `r ≥ 2`,
    $$m(n, r) = \Omega\!\left(\left(\frac{n}{\ln n}\right)^{\frac{r - 1}{r}} r^n\right).$$
- **Cherkashin–Kozik Theorem 3 (Local $r$-colouring lower bound via Asymmetric LLL):**
  - `hypergraphColorable_of_ck_local`, `hasPropertyB_of_ck_local`,
    `localColorabilityNumber`, `cherkashin_kozik_local_isBigO`:
    combining the discrete birth-time model with `lovasz_local_lemma_product_asymmetric` yields
    $$D(n, r) = \Omega\!\left(\left(\frac{n}{\ln n}\right)^{\frac{r - 1}{r}} r^n\right),$$
    including the local Radhakrishnan–Srinivasan bound at `r = 2`.
-/

@[expose] public section

open Filter Asymptotics

namespace PropertyBNumber

/-! ### General $r$-Colourability Number $m(n, r)$ and Bridge to `minChromaticEdges` -/

/-- Edge counts of finite `n`-uniform hypergraphs that admit no weak proper `r`-colouring. -/
def counterexampleSizesR (n r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (v : ℕ) (H : Finset (Finset (Fin v))),
    H.IsUniform n ∧ H.card = m ∧ ¬ H.HypergraphColorable r}

/-- Minimum number of edges `m(n, r)` of a finite `n`-uniform hypergraph that is not
`r`-colourable. -/
noncomputable def propertyBNumberR (n r : ℕ) : ℕ :=
  sInf (counterexampleSizesR n r)

theorem card_mem_counterexampleSizesR_of_not_colorable {α : Type*} [DecidableEq α]
    {n r : ℕ} {F : Finset (Finset α)} (hunif : F.IsUniform n) (hno : ¬ F.HypergraphColorable r) :
    F.card ∈ counterexampleSizesR n r := by
  classical
  let V : Finset α := F.biUnion id
  let eV : ↥V ≃ Fin V.card := Fintype.equivFinOfCardEq (Fintype.card_coe V)
  by_cases hFempty : F = ∅
  · subst hFempty
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨1, ∅, by simp [Finset.IsUniform], by simp, ?_⟩
      rintro ⟨c, _⟩
      exact Fin.elim0 (c ⟨0, by decide⟩)
    · exfalso
      exact hno ⟨fun _ => ⟨0, Nat.pos_of_ne_zero hr0⟩, by simp [Finset.IsProperHypergraphColoring]⟩
  have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
  by_cases hn0 : n = 0
  · subst hn0
    -- Every edge is empty, so `F = {∅}`.
    refine ⟨0, {∅}, fun e he => by rw [Finset.mem_singleton.mp he]; rfl, ?_, ?_⟩
    · have hF_eq : F = {∅} := by
        ext e
        simp only [Finset.mem_singleton]
        constructor
        · intro he; exact Finset.card_eq_zero.mp (hunif e he)
        · rintro rfl
          obtain ⟨e₀, he₀⟩ := hFne
          rwa [Finset.card_eq_zero.mp (hunif e₀ he₀)] at he₀
      rw [hF_eq, Finset.card_singleton, Finset.card_singleton]
    · rintro ⟨c, hc⟩
      obtain ⟨x, hx, -⟩ := hc ∅ (Finset.mem_singleton_self ∅)
      exact Finset.notMem_empty x hx
  · obtain ⟨e₀, he₀⟩ := hFne
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hunif e₀ he₀]; omega : 0 < e₀.card)
    have hx₀V : x₀ ∈ V := Finset.mem_biUnion.mpr ⟨e₀, he₀, hx₀⟩
    let toFin : α → Fin V.card := fun x =>
      if hx : x ∈ V then eV ⟨x, hx⟩ else eV ⟨x₀, hx₀V⟩
    let H : Finset (Finset (Fin V.card)) := F.image (Finset.image toFin)
    have hinj_img : Set.InjOn (Finset.image toFin) (F : Set (Finset α)) := by
      intro e₁ he₁ e₂ he₂ hEq
      ext x
      constructor
      · intro hx1
        have hmem : toFin x ∈ e₂.image toFin := hEq ▸ Finset.mem_image_of_mem toFin hx1
        obtain ⟨y, hy2, hxy⟩ := Finset.mem_image.mp hmem
        have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e₁, he₁, hx1⟩
        have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨e₂, he₂, hy2⟩
        simp only [toFin, hxV, hyV, ↓reduceDIte] at hxy
        have : y = x := congr_arg Subtype.val (eV.injective hxy)
        exact this ▸ hy2
      · intro hx2
        have hmem : toFin x ∈ e₁.image toFin := hEq.symm ▸ Finset.mem_image_of_mem toFin hx2
        obtain ⟨y, hy1, hxy⟩ := Finset.mem_image.mp hmem
        have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e₂, he₂, hx2⟩
        have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨e₁, he₁, hy1⟩
        simp only [toFin, hxV, hyV, ↓reduceDIte] at hxy
        have : y = x := congr_arg Subtype.val (eV.injective hxy)
        exact this ▸ hy1
    refine ⟨V.card, H, ?_, Finset.card_image_of_injOn hinj_img, ?_⟩
    · intro e' he'
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp he'
      have hinj : Set.InjOn toFin (e : Set α) := by
        intro x hx y hy hxy
        have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e, heF, hx⟩
        have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨e, heF, hy⟩
        simp only [toFin, hxV, hyV, ↓reduceDIte] at hxy
        exact congr_arg Subtype.val (eV.injective hxy)
      rw [Finset.card_image_of_injOn hinj]
      exact hunif e heF
    · rintro ⟨c, hc⟩
      refine hno ⟨c ∘ toFin, fun e he => ?_⟩
      obtain ⟨u, hu, w, hw, huw⟩ := hc (e.image toFin) (Finset.mem_image_of_mem _ he)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨x, hx, y, hy, huw⟩

/-- The complete `n`-uniform hypergraph on `r * (n - 1) + 1` vertices is not `r`-colourable
(for `n ≥ 1`, `r ≥ 1`), proving `(counterexampleSizesR n r).Nonempty`. -/
theorem not_hypergraphColorable_complete {n r : ℕ} (hn : 1 ≤ n) (_hr : 1 ≤ r) :
    ¬ ((Finset.univ : Finset (Fin (r * (n - 1) + 1))).powersetCard n).HypergraphColorable r := by
  rintro ⟨c, hc⟩
  let fiber (j : Fin r) : Finset (Fin (r * (n - 1) + 1)) :=
    Finset.univ.filter fun x => c x = j
  have hsum : ∑ j : Fin r, (fiber j).card = r * (n - 1) + 1 := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (r * (n - 1) + 1))))
      (t := (Finset.univ : Finset (Fin r))) (f := c) (fun _ _ => Finset.mem_univ _)
    simpa [fiber, Finset.card_univ, Fintype.card_fin] using h1.symm
  have hex : ∃ j : Fin r, n ≤ (fiber j).card := by
    by_contra hlt
    push Not at hlt
    have hle : ∑ j : Fin r, (fiber j).card ≤ ∑ _j : Fin r, (n - 1) :=
      Finset.sum_le_sum fun j _ => by have := hlt j; omega
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hle
    omega
  obtain ⟨j, hj⟩ := hex
  obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq hj
  have hemem : e ∈ (Finset.univ : Finset (Fin (r * (n - 1) + 1))).powersetCard n :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hc e hemem
  have hcx : c x = j := (Finset.mem_filter.mp (hesub hx)).2
  have hcy : c y = j := (Finset.mem_filter.mp (hesub hy)).2
  exact hxy (hcx.trans hcy.symm)

theorem counterexampleSizesR_nonempty {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (counterexampleSizesR n r).Nonempty := by
  let H := (Finset.univ : Finset (Fin (r * (n - 1) + 1))).powersetCard n
  exact ⟨H.card, r * (n - 1) + 1, H, fun e he => (Finset.mem_powersetCard.mp he).2, rfl,
    not_hypergraphColorable_complete hn hr⟩

/-- `propertyBNumberR n 2 = propertyBNumber n` for all `n ≥ 1`. -/
theorem propertyBNumberR_two_eq {n : ℕ} (hn : 1 ≤ n) :
    propertyBNumberR n 2 = propertyBNumber n := by
  apply le_antisymm
  · have hmem : propertyBNumber n ∈ counterexampleSizes n :=
      Nat.sInf_mem (counterexampleSizes_nonempty hn)
    obtain ⟨v, A, hcA, hB⟩ := hmem
    let H : Finset (Finset (Fin v)) := Finset.univ.image A
    have hunif : H.IsUniform n := fun e he => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
      exact hcA i
    have hH_le : H.card ≤ propertyBNumber n := by
      simpa [H] using (Finset.card_image_le
        (s := (Finset.univ : Finset (Fin (propertyBNumber n)))) (f := A))
    have hmemR : H.card ∈ counterexampleSizesR n 2 :=
      ⟨v, H, hunif, rfl, fun hc => hB ((Finset.hypergraphColorable_two_iff H).mp hc)⟩
    exact le_trans (Nat.sInf_le hmemR) hH_le
  · have hmem : propertyBNumberR n 2 ∈ counterexampleSizesR n 2 :=
      Nat.sInf_mem (counterexampleSizesR_nonempty hn (by decide))
    obtain ⟨v, H, hunif, hcard, hno⟩ := hmem
    have hnoB : ¬ H.HasPropertyB := fun hB => hno ((Finset.hypergraphColorable_two_iff H).mpr hB)
    have hmem2 : H.card ∈ counterexampleSizes n :=
      card_mem_counterexampleSizes_of_not_hasPropertyB hunif hnoB
    rw [← hcard]
    exact Nat.sInf_le hmem2

/-- Every edge-minimal `n`-uniform non-`r`-colourable hypergraph with `n ≥ 2` and `r ≥ 1` has
weak chromatic number exactly `r + 1`. -/
theorem hasHypergraphChromaticNumber_succ_of_minimal {v n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {H : Finset (Finset (Fin v))} (hunif : H.IsUniform n)
    (hno : ¬ H.HypergraphColorable r)
    (hmin : ∀ e ∈ H, (H.erase e).HypergraphColorable r) :
    H.HasHypergraphChromaticNumber (r + 1) := by
  refine ⟨?_, ?_⟩
  · have hne : H.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hno ⟨fun _ => ⟨0, by omega⟩, by simp [hempty, Finset.IsProperHypergraphColoring]⟩
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨c, hc⟩ := hmin e₀ he₀
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hunif e₀ he₀]; omega : 0 < e₀.card)
    let c' : Fin v → Fin (r + 1) := fun y =>
      if y = x then ⟨r, Nat.lt_succ_self r⟩ else ⟨(c y).val, by omega⟩
    refine ⟨c', fun e he => ?_⟩
    by_cases hxe : x ∈ e
    · have hcard : 1 < e.card := by rw [hunif e he]; omega
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hcard x
      refine ⟨x, hxe, y, hy, ?_⟩
      intro heq
      have hval := congr_arg Fin.val heq
      simp only [c', ↓reduceIte, hyx] at hval
      have := (c y).isLt
      omega
    · have he' : e ∈ H.erase e₀ := Finset.mem_erase.mpr ⟨fun h => hxe (h ▸ hx), he⟩
      obtain ⟨u, hu, w, hw, huw⟩ := hc e he'
      have hux : u ≠ x := fun h => hxe (h ▸ hu)
      have hwx : w ≠ x := fun h => hxe (h ▸ hw)
      refine ⟨u, hu, w, hw, ?_⟩
      intro heq
      have hval := congr_arg Fin.val heq
      simp only [c', hux, hwx, ↓reduceIte] at hval
      exact huw (Fin.ext hval)
  · intro j hj hcol
    exact hno (hcol.mono (by omega : j ≤ r))

/-- Exact bridge to `google-deepmind/formal-conjectures`: for all `n ≥ 2` and `r ≥ 1`,
`Hypergraph.minChromaticEdges n (r + 1) = (propertyBNumberR n r : ℕ∞)`. -/
theorem minChromaticEdges_succ_eq_propertyBNumberR {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    Hypergraph.minChromaticEdges n (r + 1) = (propertyBNumberR n r : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hmem : propertyBNumberR n r ∈ counterexampleSizesR n r :=
      Nat.sInf_mem (counterexampleSizesR_nonempty (by omega) hr)
    obtain ⟨v, H, hunif, hcard, hno⟩ := hmem
    have hmin : ∀ e ∈ H, (H.erase e).HypergraphColorable r := by
      intro e he
      by_contra hno'
      have hmem' : (H.erase e).card ∈ counterexampleSizesR n r :=
        ⟨v, H.erase e, fun e' he' => hunif e' (Finset.mem_of_mem_erase he'), rfl, hno'⟩
      have hle : propertyBNumberR n r ≤ (H.erase e).card := Nat.sInf_le hmem'
      rw [Finset.card_erase_of_mem he, hcard] at hle
      have hpos : 0 < propertyBNumberR n r := by
        rw [← hcard]; exact Finset.card_pos.mpr ⟨e, he⟩
      omega
    have hchi : H.HasHypergraphChromaticNumber (r + 1) :=
      hasHypergraphChromaticNumber_succ_of_minimal hn hr hunif hno hmin
    calc Hypergraph.minChromaticEdges n (r + 1)
        ≤ (H.card : ℕ∞) := iInf_le_of_le v (iInf_le_of_le H (iInf_le_of_le hunif
            (iInf_le_of_le hchi le_rfl)))
      _ = (propertyBNumberR n r : ℕ∞) := by rw [hcard]
  · refine le_iInf fun v => le_iInf fun H => le_iInf fun hunif => le_iInf fun hchi => ?_
    have hno : ¬ H.HypergraphColorable r := hchi.2 r (Nat.lt_succ_self r)
    have hmem : H.card ∈ counterexampleSizesR n r := ⟨v, H, hunif, rfl, hno⟩
    exact_mod_cast Nat.sInf_le hmem

/-! ### Elementary AM–GM Inequality on `Fin r → ℝ` -/

/-- Pólya's elementary proof of AM–GM on `Fin r → ℝ`: for `r ≥ 1` and `d i ≥ 0`,
`∏ i, d i ≤ ((∑ i, d i) / r) ^ r`. -/
theorem am_gm_fin {r : ℕ} (hr : 1 ≤ r) {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (∏ i : Fin r, d i) ≤ ((∑ i : Fin r, d i) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  set A : ℝ := (∑ i : Fin r, d i) / (r : ℝ)
  have hA_nonneg : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun i _ => hd i) (le_of_lt hr_pos)
  by_cases hA0 : A = 0
  · have hsum0 : ∑ i : Fin r, d i = 0 := by
      have : A * (r : ℝ) = ∑ i : Fin r, d i := div_mul_cancel₀ _ (ne_of_gt hr_pos)
      rw [hA0, zero_mul] at this
      exact this.symm
    have hd0 : ∀ i : Fin r, d i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hd j).mp hsum0 i (Finset.mem_univ i)
    have hprod0 : ∏ i : Fin r, d i = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin r)) (hd0 _)
    rw [hprod0, hA0, zero_pow (by omega : r ≠ 0)]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have hstep : ∀ i : Fin r, d i / A ≤ Real.exp (d i / A - 1) := fun i => by
      have := Real.add_one_le_exp (d i / A - 1)
      linarith
    have hprod_le : ∏ i : Fin r, (d i / A) ≤ ∏ i : Fin r, Real.exp (d i / A - 1) := by
      classical
      suffices h : ∀ s : Finset (Fin r),
          ∏ i ∈ s, (d i / A) ≤ ∏ i ∈ s, Real.exp (d i / A - 1) from h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has]
          exact mul_le_mul (hstep a) ih (Finset.prod_nonneg fun i _ => div_nonneg (hd i) (le_of_lt hA_pos))
            (le_of_lt (Real.exp_pos _))
    have hsum_exp : ∑ i : Fin r, (d i / A - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have hsum_eq : ∑ i : Fin r, d i = A * (r : ℝ) := by
        simp only [A]; field_simp [ne_of_gt hr_pos]
      rw [hsum_eq]
      field_simp [ne_of_gt hA_pos]
      ring
    have hprod_exp : ∏ i : Fin r, Real.exp (d i / A - 1) = 1 := by
      rw [← Real.exp_sum, hsum_exp, Real.exp_zero]
    have hprod_div : ∏ i : Fin r, (d i / A) = (∏ i : Fin r, d i) / A ^ r := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_div, hprod_exp, div_le_one (pow_pos hA_pos r)] at hprod_le
    exact hprod_le

/-! ### Short-Edge and Non-Short Conflicting $r$-Chain Events on `Fin v → Fin M` -/

/-- Under birth-time assignment `t : Fin v → Fin M`, an edge `f` is `L`-short if the spread of
its birth times is strictly less than `L`. -/
def IsShortEdge {v M : ℕ} (L : ℕ) (t : Fin v → Fin M) (f : Finset (Fin v)) : Prop :=
  ∀ x ∈ f, ∀ y ∈ f, (t y).val - (t x).val < L

section
open scoped Classical

/-- The event on `Fin v → Fin M` that edge `f` is `L`-short. -/
noncomputable def shortEvent {v M : ℕ} (L : ℕ) (f : Finset (Fin v)) : Finset (Fin v → Fin M) :=
  Finset.univ.filter fun t => IsShortEdge L t f

end

theorem mem_shortEvent {v M : ℕ} {L : ℕ} {f : Finset (Fin v)} {t : Fin v → Fin M} :
    t ∈ shortEvent (M := M) L f ↔ IsShortEdge L t f := by
  simp [shortEvent]

theorem dependsOnlyOn_shortEvent {v M : ℕ} (L : ℕ) (f : Finset (Fin v)) :
    DependsOnlyOn (shortEvent (M := M) L f) f := by
  intro t₁ t₂ hEq
  simp only [mem_shortEvent, IsShortEdge]
  constructor <;> intro h x hx y hy
  · rw [← hEq x hx, ← hEq y hy]; exact h x hx y hy
  · rw [hEq x hx, hEq y hy]; exact h x hx y hy

/-- Exact discrete short-edge probability bound: for `f.card = n ≥ 1` and `M ≥ 1`,
`Pr(shortEvent L f) ≤ n · (L / M) ^ (n - 1)` (with no `+ 1/M` error term!). -/
theorem fprob_shortEvent_le {v M L n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {f : Finset (Fin v)} (hf : f.card = n) :
    fprob (uniformProb (Fin v → Fin M)) (shortEvent (M := M) L f) ≤
      (n : ℝ) * ((L : ℝ) / (M : ℝ)) ^ (n - 1) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hfn_le : n ≤ v := by
    calc n = f.card := hf.symm
      _ ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_univ f
      _ = v := by simp
  by_cases hL0 : L = 0
  · subst hL0
    have hne : f.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hne
    have hEq0 : shortEvent (M := M) 0 f = ∅ := by
      ext t
      simp only [mem_shortEvent, IsShortEdge, Finset.notMem_empty, iff_false]
      intro h
      exact Nat.not_lt_zero _ (h x₀ hx₀ x₀ hx₀)
    rw [hEq0, fprob_empty]
    positivity
  · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
    let Ex (x₀ : Fin v) : Finset (Fin v → Fin M) :=
      Finset.univ.filter fun t : Fin v → Fin M =>
        ∀ y ∈ f, (t x₀).val ≤ (t y).val ∧ (t y).val - (t x₀).val < L
    have hsub : shortEvent (M := M) L f ⊆ f.biUnion Ex := by
      intro t ht
      have hshort := mem_shortEvent.mp ht
      have hne : f.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image f (fun u => (t u).val) hne
      exact Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun y hy => ⟨hmin y hy, hshort x₀ hx₀ y hy⟩⟩⟩
    have hEx_card : ∀ x₀ ∈ f, (Ex x₀).card ≤ M * L ^ (n - 1) * M ^ (v - n) := by
      intro x₀ hx₀
      set f' : Finset (Fin v) := f.erase x₀
      have hf'_card : f'.card = n - 1 := by rw [Finset.card_erase_of_mem hx₀, hf]
      let g : (Fin v → Fin M) → Fin M × (↥f' → Fin L) × ({z : Fin v // z ∉ f} → Fin M) :=
        fun t => (t x₀,
          fun y => if h : (t y.1).val - (t x₀).val < L then ⟨(t y.1).val - (t x₀).val, h⟩
            else ⟨0, hL_pos⟩,
          fun z => t z.1)
      have hinj : Set.InjOn g (Ex x₀ : Set (Fin v → Fin M)) := by
        intro t₁ ht₁ t₂ ht₂ hEq
        have ht₁' := (Finset.mem_filter.mp ht₁).2
        have ht₂' := (Finset.mem_filter.mp ht₂).2
        have hx₀_eq : t₁ x₀ = t₂ x₀ := congr_arg Prod.fst hEq
        funext u
        by_cases hux : u = x₀
        · subst hux; exact hx₀_eq
        · by_cases huf : u ∈ f
          · have huf' : u ∈ f' := Finset.mem_erase.mpr ⟨hux, huf⟩
            have h1 := congr_fun (congr_arg (fun p => p.2.1) hEq) ⟨u, huf'⟩
            have hlt1 : (t₁ u).val - (t₁ x₀).val < L := (ht₁' u huf).2
            have hlt2 : (t₂ u).val - (t₂ x₀).val < L := (ht₂' u huf).2
            have hle1 : (t₁ x₀).val ≤ (t₁ u).val := (ht₁' u huf).1
            have hle2 : (t₂ x₀).val ≤ (t₂ u).val := (ht₂' u huf).1
            simp only [g, hlt1, hlt2, ↓reduceDIte] at h1
            have hval := congr_arg (Fin.val : Fin L → ℕ) h1
            have htx : (t₁ x₀).val = (t₂ x₀).val := congr_arg Fin.val hx₀_eq
            dsimp only at hval
            exact Fin.ext (by omega)
          · exact congr_fun (congr_arg (fun p => p.2.2) hEq) ⟨u, huf⟩
      have hle := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
      have hcard_compl : Fintype.card {z : Fin v // z ∉ f} = v - n := by
        let Ψ : {z : Fin v // z ∉ f} ≃ ↥(Finset.univ \ f) :=
          { toFun := fun z => ⟨z.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, z.2⟩⟩
            invFun := fun z => ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.card_congr Ψ, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, hf]
      have hcard_cod :
          (Finset.univ : Finset (Fin M × (↥f' → Fin L) × ({z : Fin v // z ∉ f} → Fin M))).card =
            M * L ^ (n - 1) * M ^ (v - n) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hf'_card, hcard_compl, mul_assoc]
      simpa [hcard_cod] using hle
    have hcard_tot : (shortEvent (M := M) L f).card ≤ n * (M * L ^ (n - 1) * M ^ (v - n)) := by
      calc (shortEvent (M := M) L f).card
          ≤ (f.biUnion Ex).card := Finset.card_le_card hsub
        _ ≤ ∑ x₀ ∈ f, (Ex x₀).card := Finset.card_biUnion_le
        _ ≤ ∑ _x₀ ∈ f, (M * L ^ (n - 1) * M ^ (v - n)) := Finset.sum_le_sum hEx_card
        _ = n * (M * L ^ (n - 1) * M ^ (v - n)) := by rw [Finset.sum_const, smul_eq_mul, hf]
    rw [fprob_uniformProb]
    have huniv : (Fintype.card (Fin v → Fin M) : ℝ) = (M : ℝ) ^ v := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_cast
    rw [huniv, div_le_iff₀ (pow_pos hM_pos v)]
    have hcardR : ((shortEvent (M := M) L f).card : ℝ) ≤
        (n : ℝ) * ((M : ℝ) * (L : ℝ) ^ (n - 1) * (M : ℝ) ^ (v - n)) := by
      exact_mod_cast hcard_tot
    have hpow_v : (M : ℝ) ^ v = (M : ℝ) * (M : ℝ) ^ (n - 1) * (M : ℝ) ^ (v - n) := by
      have : v = 1 + (n - 1) + (v - n) := by omega
      conv_lhs => rw [this, pow_add, pow_add, pow_one]
    calc ((shortEvent (M := M) L f).card : ℝ)
        ≤ (n : ℝ) * ((M : ℝ) * (L : ℝ) ^ (n - 1) * (M : ℝ) ^ (v - n)) := hcardR
      _ = (n : ℝ) * ((L : ℝ) / (M : ℝ)) ^ (n - 1) * (M : ℝ) ^ v := by
            rw [hpow_v, div_pow]
            field_simp [ne_of_gt hM_pos]

/-- Support (union of all edges) of a sequence of `r` edges `s : Fin r → Finset (Fin v)`. -/
def chainSupport {v r : ℕ} (s : Fin r → Finset (Fin v)) : Finset (Fin v) :=
  Finset.univ.biUnion s

section
open scoped Classical

/-- The event on `Fin v → Fin M` that `s` is a non-`L`-short conflicting `r`-chain
(in birth-time order). -/
noncomputable def chainEvent {v M r : ℕ} (L : ℕ) (s : Fin r → Finset (Fin v)) :
    Finset (Fin v → Fin M) :=
  Finset.univ.filter fun t : Fin v → Fin M =>
    (∀ i : Fin (r - 1), ∃ x : Fin v,
      s ⟨i.1, by omega⟩ ∩ s ⟨i.1 + 1, by omega⟩ = {x} ∧
      (∀ u ∈ s ⟨i.1, by omega⟩, (t u).val ≤ (t x).val) ∧
      (∀ w ∈ s ⟨i.1 + 1, by omega⟩, (t x).val ≤ (t w).val)) ∧
    (∀ i : Fin r, ¬ IsShortEdge L t (s i))

end

theorem mem_chainEvent {v M r : ℕ} {L : ℕ} {s : Fin r → Finset (Fin v)} {t : Fin v → Fin M} :
    t ∈ chainEvent (M := M) L s ↔
      (∀ i : Fin (r - 1), ∃ x : Fin v,
        s ⟨i.1, by omega⟩ ∩ s ⟨i.1 + 1, by omega⟩ = {x} ∧
        (∀ u ∈ s ⟨i.1, by omega⟩, (t u).val ≤ (t x).val) ∧
        (∀ w ∈ s ⟨i.1 + 1, by omega⟩, (t x).val ≤ (t w).val)) ∧
      (∀ i : Fin r, ¬ IsShortEdge L t (s i)) := by
  simp [chainEvent]

theorem dependsOnlyOn_chainEvent {v M r : ℕ} (L : ℕ) (s : Fin r → Finset (Fin v)) :
    DependsOnlyOn (chainEvent (M := M) L s) (chainSupport s) := by
  intro t₁ t₂ hEq
  have hmem : ∀ (i : Fin r) (u : Fin v), u ∈ s i → t₁ u = t₂ u := fun i u hu =>
    hEq u (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩)
  simp only [mem_chainEvent, IsShortEdge]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hsh => h2 i fun x hx y hy => ?_⟩
    · obtain ⟨x, hinter, hmax, hmin⟩ := h1 i
      have hx1 : x ∈ s ⟨i.1, by omega⟩ :=
        (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self x)).1
      refine ⟨x, hinter, fun u hu => ?_, fun w hw => ?_⟩
      · rw [← hmem _ u hu, ← hmem _ x hx1]; exact hmax u hu
      · rw [← hmem _ x hx1, ← hmem _ w hw]; exact hmin w hw
    · rw [hmem i x hx, hmem i y hy]; exact hsh x hx y hy
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hsh => h2 i fun x hx y hy => ?_⟩
    · obtain ⟨x, hinter, hmax, hmin⟩ := h1 i
      have hx1 : x ∈ s ⟨i.1, by omega⟩ :=
        (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self x)).1
      refine ⟨x, hinter, fun u hu => ?_, fun w hw => ?_⟩
      · rw [hmem _ u hu, hmem _ x hx1]; exact hmax u hu
      · rw [hmem _ x hx1, hmem _ w hw]; exact hmin w hw
    · rw [← hmem i x hx, ← hmem i y hy]; exact hsh x hx y hy

/-- Telescoping sum identity for non-decreasing boundaries `0 ≤ a_0 ≤ ... ≤ a_{r-2} ≤ M - 1`:
`∑ i : Fin r, (hi i - lo i + 1) = M + r - 1`. -/
private theorem sum_chain_gaps {r M : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M)
    (a : Fin (r - 1) → ℕ)
    (hmono : ∀ j : Fin (r - 2), a ⟨j.1, by omega⟩ ≤ a ⟨j.1 + 1, by omega⟩)
    (hlast : a ⟨r - 2, by omega⟩ ≤ M - 1) :
    (∑ i : Fin r,
      ((if h : i.1 + 1 < r then a ⟨i.1, by omega⟩ else M - 1) -
        (if h : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ else 0) + 1)) = M + r - 1 := by
  let lo : Fin r → ℕ := fun i => if h : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ else 0
  let hi : Fin r → ℕ := fun i => if h : i.1 + 1 < r then a ⟨i.1, by omega⟩ else M - 1
  have hle : ∀ i : Fin r, lo i ≤ hi i := by
    intro i
    by_cases h0 : 0 < i.1
    · by_cases h1 : i.1 + 1 < r
      · simp only [lo, hi, h0, h1, ↓reduceDIte]
        have hm := hmono ⟨i.1 - 1, by omega⟩
        have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin (r - 1)) = ⟨i.1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [hidx] at hm
      · simp only [lo, hi, h0, h1, ↓reduceDIte]
        have hidx : (⟨i.1 - 1, by omega⟩ : Fin (r - 1)) = ⟨r - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact hlast
    · simp only [lo, hi, h0, ↓reduceDIte]
      exact Nat.zero_le _
  -- Show by induction on `k ≤ r` that `∑_{i < k} (hi i - lo i) = hi (k - 1)` for `k ≥ 1`.
  have htele : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ r) →
      ∑ i ∈ Finset.range k, (if hi' : i < r then hi ⟨i, hi'⟩ - lo ⟨i, hi'⟩ else 0) =
        hi ⟨k - 1, by omega⟩ := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
        intro _
        simp [lo, hi, show 0 < r by omega]
    | succ m hm ih =>
        intro hms
        rw [Finset.sum_range_succ, ih (by omega)]
        have hm_lt : m < r := by omega
        simp only [hm_lt, ↓reduceDIte]
        have hlo_eq : lo ⟨m, hm_lt⟩ = hi ⟨m - 1, by omega⟩ := by
          simp only [lo, hi, show 0 < m by omega, show (m - 1) + 1 < r by omega, ↓reduceDIte]
        have hle_m := hle ⟨m, hm_lt⟩
        rw [hlo_eq] at hle_m ⊢
        have hidx : (⟨m + 1 - 1, by omega⟩ : Fin r) = ⟨m, hm_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        omega
  have hsum_range :
      ∑ i : Fin r, (hi i - lo i) =
        ∑ i ∈ Finset.range r, (if hi' : i < r then hi ⟨i, hi'⟩ - lo ⟨i, hi'⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if hi' : i < r then hi ⟨i, hi'⟩ - lo ⟨i, hi'⟩ else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  have hsum_add : ∑ i : Fin r, (hi i - lo i + 1) = (∑ i : Fin r, (hi i - lo i)) + r := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  change ∑ i : Fin r, (hi i - lo i + 1) = M + r - 1
  rw [hsum_add, hsum_range, htele r (by omega) le_rfl]
  have hhi_last : hi ⟨r - 1, by omega⟩ = M - 1 := by
    simp only [hi, show ¬ (r - 1 + 1 < r) by omega, ↓reduceDIte]
  rw [hhi_last]
  omega

/-- **Exact discrete probability bound for a non-short conflicting `r`-chain (`chainEvent L s`):**
for `r ≥ 2`, `n ≥ 2`, `M ≥ 1`, `r * L ≤ M`, and any `n`-uniform `r`-chain `s`,
$$\Pr(\text{chainEvent}\ L\ s) \le \left(\frac{M - r L}{M}\right)^{r - 1}
  \left(\frac{M + r - 1}{M \cdot r}\right)^{r (n - 2)}.$$ -/
theorem fprob_chainEvent_le {v M L n r : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) (hM : 1 ≤ M)
    {F : Finset (Finset (Fin v))} {s : Fin r → Finset (Fin v)}
    (hs : IsRChain F s) (hunif : ∀ i : Fin r, (s i).card = n) :
    fprob (uniformProb (Fin v → Fin M)) (chainEvent (M := M) L s) ≤
      (((M - r * L : ℕ) : ℝ) / (M : ℝ)) ^ (r - 1) *
        ((((M : ℝ) + (r : ℝ) - 1) / (M : ℝ)) / (r : ℝ)) ^ (r * (n - 2)) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  -- Extract the unique joint vertices `x : Fin (r - 1) → Fin v`.
  have hx_ex : ∀ i : Fin (r - 1), ∃ x : Fin v, s ⟨i.1, by omega⟩ ∩ s ⟨i.1 + 1, by omega⟩ = {x} :=
    fun i => Finset.card_eq_one.mp (hs.2.1 i)
  let x : Fin (r - 1) → Fin v := fun i => (hx_ex i).choose
  have hx_spec : ∀ i : Fin (r - 1), s ⟨i.1, by omega⟩ ∩ s ⟨i.1 + 1, by omega⟩ = {x i} :=
    fun i => (hx_ex i).choose_spec
  have hx_mem_left : ∀ i : Fin (r - 1), x i ∈ s ⟨i.1, by omega⟩ := fun i =>
    (Finset.mem_inter.mp ((hx_spec i) ▸ Finset.mem_singleton_self (x i))).1
  have hx_mem_right : ∀ i : Fin (r - 1), x i ∈ s ⟨i.1 + 1, by omega⟩ := fun i =>
    (Finset.mem_inter.mp ((hx_spec i) ▸ Finset.mem_singleton_self (x i))).2
  -- Show `x` is injective (non-consecutive edges are disjoint).
  have hx_inj : Function.Injective x := by
    intro i j hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h : i.1 = j.1 => hne (Fin.ext h)) with hlt | hgt
    · have hdisj := hs.2.2 ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (by dsimp only; omega)
      exact Finset.disjoint_left.mp hdisj (hx_mem_left i) (hEq ▸ hx_mem_right j)
    · have hdisj := hs.2.2 ⟨j.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by dsimp only; omega)
      exact Finset.disjoint_left.mp hdisj (hx_mem_left j) (hEq.symm ▸ hx_mem_right i)
  -- Partition `U = chainSupport s` into `X = image x` and interiors `I i = s i \ X`.
  set X : Finset (Fin v) := Finset.univ.image x
  have hX_card : X.card = r - 1 := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  let I : Fin r → Finset (Fin v) := fun i => s i \ X
  have hI_card : ∀ i : Fin r,
      (I i).card = if i.1 = 0 ∨ i.1 = r - 1 then n - 1 else n - 2 := by
    intro i
    -- Characterize `s i ∩ X`.
    have hsi_inter : s i ∩ X =
        (if h : 0 < i.1 then {x ⟨i.1 - 1, by omega⟩} else ∅) ∪
        (if h : i.1 + 1 < r then {x ⟨i.1, by omega⟩} else ∅) := by
      ext u
      simp only [X, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · rintro ⟨hui, ⟨j, rfl⟩⟩
        by_cases hj1 : j.1 + 1 = i.1
        · left
          have hpos : 0 < i.1 := by omega
          simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
          exact congr_arg x (Fin.ext (by dsimp only; omega))
        · by_cases hj2 : j.1 = i.1
          · right
            have hlt : i.1 + 1 < r := by omega
            simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
            exact congr_arg x (Fin.ext (by dsimp only; omega))
          · exfalso
            rcases (by omega : j.1 + 2 ≤ i.1 ∨ i.1 + 2 ≤ j.1 + 1) with hcase | hcase
            · exact Finset.disjoint_left.mp
                (hs.2.2 ⟨j.1, by omega⟩ i (by dsimp only; omega)) (hx_mem_left j) hui
            · exact Finset.disjoint_left.mp
                (hs.2.2 i ⟨j.1 + 1, by omega⟩ (by dsimp only; omega)) hui (hx_mem_right j)
      · rintro (hL | hR)
        · by_cases hpos : 0 < i.1
          · simp only [hpos, ↓reduceDIte, Finset.mem_singleton] at hL
            subst hL
            refine ⟨?_, ⟨⟨i.1 - 1, by omega⟩, rfl⟩⟩
            have hm := hx_mem_right ⟨i.1 - 1, by omega⟩
            have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
            rwa [hidx] at hm
          · simp only [hpos, ↓reduceDIte, Finset.notMem_empty] at hL
        · by_cases hlt : i.1 + 1 < r
          · simp only [hlt, ↓reduceDIte, Finset.mem_singleton] at hR
            subst hR
            exact ⟨hx_mem_left ⟨i.1, by omega⟩, ⟨⟨i.1, by omega⟩, rfl⟩⟩
          · simp only [hlt, ↓reduceDIte, Finset.notMem_empty] at hR
    have hcard_sdiff : (I i).card = (s i).card - (s i ∩ X).card := by
      rw [show I i = s i \ X from rfl, Finset.card_sdiff, Finset.inter_comm]
    rw [hcard_sdiff, hunif i, hsi_inter]
    by_cases h0 : i.1 = 0
    · simp only [h0, true_or, ↓reduceIte, lt_irrefl, ↓reduceDIte, show 0 + 1 < r by omega,
        Finset.empty_union, Finset.card_singleton]
    · by_cases hlast : i.1 = r - 1
      · simp only [hlast, or_true, ↓reduceIte, show 0 < r - 1 by omega,
          show ¬ (r - 1 + 1 < r) by omega, ↓reduceDIte, Finset.union_empty, Finset.card_singleton]
      · have hpos : 0 < i.1 := by omega
        have hlt : i.1 + 1 < r := by omega
        have hne_x : x ⟨i.1 - 1, by omega⟩ ≠ x ⟨i.1, by omega⟩ := fun h => by
          have := congr_arg Fin.val (hx_inj h)
          dsimp only at this; omega
        simp only [h0, hlast, or_self, ↓reduceIte, hpos, hlt, ↓reduceDIte]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne_x),
          Finset.card_singleton, Finset.card_singleton]
  -- Pairwise disjointness of `I i` and `I j`, and `U = X ∪ ⋃ i, I i`.
  have hI_disj : Pairwise fun i j : Fin r => Disjoint (I i) (I j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    obtain ⟨husi, huX⟩ := Finset.mem_sdiff.mp hui
    obtain ⟨husj, -⟩ := Finset.mem_sdiff.mp huj
    rcases lt_or_gt_of_ne (fun h : i.1 = j.1 => hij (Fin.ext h)) with hlt | hgt
    · by_cases hstep : j.1 = i.1 + 1
      · have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hstep
        have hi_eq : i = ⟨i.1, by omega⟩ := rfl
        have hmem : u ∈ s ⟨i.1, by omega⟩ ∩ s ⟨i.1 + 1, by omega⟩ :=
          Finset.mem_inter.mpr ⟨husi, hj_eq ▸ husj⟩
        rw [hx_spec ⟨i.1, by omega⟩, Finset.mem_singleton] at hmem
        exact huX (hmem ▸ Finset.mem_image_of_mem x (Finset.mem_univ _))
      · exact Finset.disjoint_left.mp (hs.2.2 i j (by omega)) husi husj
    · by_cases hstep : i.1 = j.1 + 1
      · have hi_eq : i = ⟨j.1 + 1, by omega⟩ := Fin.ext hstep
        have hmem : u ∈ s ⟨j.1, by omega⟩ ∩ s ⟨j.1 + 1, by omega⟩ :=
          Finset.mem_inter.mpr ⟨husj, hi_eq ▸ husi⟩
        rw [hx_spec ⟨j.1, by omega⟩, Finset.mem_singleton] at hmem
        exact huX (hmem ▸ Finset.mem_image_of_mem x (Finset.mem_univ _))
      · exact Finset.disjoint_left.mp (hs.2.2 j i (by omega)) husj husi
  set U : Finset (Fin v) := chainSupport s
  have hU_eq : U = X ∪ Finset.univ.biUnion I := by
    ext u
    simp only [U, chainSupport, I, X, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨i, hui⟩
      by_cases huX : ∃ j : Fin (r - 1), x j = u
      · exact Or.inl huX
      · exact Or.inr ⟨i, hui, huX⟩
    · rintro (⟨j, rfl⟩ | ⟨i, hui, -⟩)
      · exact ⟨⟨j.1, by omega⟩, hx_mem_left j⟩
      · exact ⟨i, hui⟩
  have hU_card : U.card = r * n - (r - 1) := by
    have hdisj_XI : Disjoint X (Finset.univ.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro i _
      exact Finset.disjoint_sdiff
    rw [hU_eq, Finset.card_union_of_disjoint hdisj_XI, hX_card,
      Finset.card_biUnion (fun i _ j _ hij => hI_disj hij)]
    have hsum_I : ∑ i : Fin r, (I i).card = r * (n - 2) + 2 := by
      have h1 : ∑ i : Fin r, (I i).card =
          ∑ i : Fin r, ((n - 2) + if i.1 = 0 ∨ i.1 = r - 1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hI_card i]
        split_ifs <;> omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have h2 : (∑ i : Fin r, if i.1 = 0 ∨ i.1 = r - 1 then 1 else 0) = 2 := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : (Finset.univ.filter fun i : Fin r => i.1 = 0 ∨ i.1 = r - 1) =
            {⟨0, by omega⟩, ⟨r - 1, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
        rw [hfilt, Finset.card_pair (by intro h; have := congr_arg Fin.val h; dsimp only at this; omega)]
      rw [h2]
    rw [hsum_I]
    have hmul_sub : r * (n - 2) + 2 * r = r * n := by
      calc r * (n - 2) + 2 * r = r * ((n - 2) + 2) := by ring
        _ = r * n := by rw [Nat.sub_add_cancel hn]
    omega
  have hU_le_v : r * n - (r - 1) ≤ v := by
    rw [← hU_card]
    calc U.card ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_univ U
      _ = v := by simp
  -- Valid joint birth-time tuples `a : Fin (r - 1) → Fin M`.
  let validA : Finset (Fin (r - 1) → Fin M) :=
    Finset.univ.filter fun a =>
      (∀ j : Fin (r - 1), (j.1 + 1) * L ≤ (a j).val ∧ (a j).val + (r - 1 - j.1) * L ≤ M - 1) ∧
      (∀ j : Fin (r - 2), (a ⟨j.1, by omega⟩).val + L ≤ (a ⟨j.1 + 1, by omega⟩).val)
  -- Bound `validA.card ≤ (M - r * L) ^ (r - 1)`.
  have hvalidA_card : validA.card ≤ (M - r * L) ^ (r - 1) := by
    by_cases hMrL : M ≤ r * L
    · have hsub0 : M - r * L = 0 := Nat.sub_eq_zero_of_le hMrL
      have hvalid0 : validA = ∅ := by
        ext a
        simp only [validA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨h1, -⟩
        have h0 := h1 ⟨0, by omega⟩
        dsimp only at h0
        simp only [Nat.zero_add, Nat.sub_zero, one_mul] at h0
        have htot : L + (r - 1) * L = r * L := by
          calc L + (r - 1) * L = (1 + (r - 1)) * L := by ring
            _ = r * L := by rw [show 1 + (r - 1) = r by omega]
        omega
      rw [hvalid0, Finset.card_empty]
      exact Nat.zero_le _
    · have hpos : 0 < M - r * L := by omega
      let enc : (Fin (r - 1) → Fin M) → (Fin (r - 1) → Fin (M - r * L)) := fun a j =>
        if h : (j.1 + 1) * L ≤ (a j).val ∧ (a j).val + (r - 1 - j.1) * L ≤ M - 1 then
          ⟨(a j).val - (j.1 + 1) * L, by
            have htot : (j.1 + 1) * L + (r - 1 - j.1) * L = r * L := by
              have hsumj : (j.1 + 1) + (r - 1 - j.1) = r := by omega
              calc (j.1 + 1) * L + (r - 1 - j.1) * L = ((j.1 + 1) + (r - 1 - j.1)) * L := by ring
                _ = r * L := by rw [hsumj]
            omega⟩
        else ⟨0, hpos⟩
      have hinj : Set.InjOn enc (validA : Set (Fin (r - 1) → Fin M)) := by
        intro a₁ ha₁ a₂ ha₂ hEq
        have ha₁' := (Finset.mem_filter.mp ha₁).2.1
        have ha₂' := (Finset.mem_filter.mp ha₂).2.1
        funext j
        have hj := congr_fun hEq j
        simp only [enc, ha₁' j, ha₂' j, and_self, ↓reduceDIte] at hj
        have hval := congr_arg (Fin.val : Fin (M - r * L) → ℕ) hj
        simp only at hval
        have h1 := (ha₁' j).1
        have h2 := (ha₂' j).1
        exact Fin.ext (by omega)
      have hle := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
      simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hle
  -- Fiber `chainEvent L s` over `a ∈ validA` where `a j = t (x j)`.
  let fiber (a : Fin (r - 1) → Fin M) : Finset (Fin v → Fin M) :=
    (chainEvent (M := M) L s).filter fun t => (fun j => t (x j)) = a
  have hchain_sub : chainEvent (M := M) L s ⊆ validA.biUnion fiber := by
    intro t ht
    obtain ⟨hconf, hnotshort⟩ := mem_chainEvent.mp ht
    let a : Fin (r - 1) → Fin M := fun j => t (x j)
    -- Extract exact ordering for each `i : Fin (r - 1)`.
    have hord : ∀ i : Fin (r - 1),
        (∀ u ∈ s ⟨i.1, by omega⟩, (t u).val ≤ (a i).val) ∧
        (∀ w ∈ s ⟨i.1 + 1, by omega⟩, (a i).val ≤ (t w).val) := by
      intro i
      obtain ⟨x', hx', hmax, hmin⟩ := hconf i
      have hxx' : x' = x i := Finset.singleton_injective (hx'.symm.trans (hx_spec i))
      subst hxx'
      exact ⟨hmax, hmin⟩
    -- Non-shortness gives gap `≥ L` across every edge `s i`!
    have hgap0 : L ≤ (a ⟨0, by omega⟩).val := by
      have hns := hnotshort ⟨0, by omega⟩
      simp only [IsShortEdge] at hns
      push Not at hns
      obtain ⟨u, hu, w, hw, hL⟩ := hns
      have hmax := (hord ⟨0, by omega⟩).1 w hw
      omega
    have hgap_mid : ∀ j : Fin (r - 2), (a ⟨j.1, by omega⟩).val + L ≤ (a ⟨j.1 + 1, by omega⟩).val := by
      intro j
      have hns := hnotshort ⟨j.1 + 1, by omega⟩
      simp only [IsShortEdge] at hns
      push Not at hns
      obtain ⟨u, hu, w, hw, hL⟩ := hns
      have hmin := (hord ⟨j.1, by omega⟩).2 u hu
      have hmax_u := (hord ⟨j.1 + 1, by omega⟩).1 u hu
      have hmax := (hord ⟨j.1 + 1, by omega⟩).1 w hw
      omega
    have hgap_last : (a ⟨r - 2, by omega⟩).val + L ≤ M - 1 := by
      have hns := hnotshort ⟨r - 1, by omega⟩
      simp only [IsShortEdge] at hns
      push Not at hns
      obtain ⟨u, hu, w, hw, hL⟩ := hns
      have hmin_raw := (hord ⟨r - 2, by omega⟩).2 u
      have hidx : (⟨r - 2 + 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hmin : (a ⟨r - 2, by omega⟩).val ≤ (t u).val := hmin_raw (hidx ▸ hu)
      have hltM := (t w).isLt
      have hltA := (a ⟨r - 2, by omega⟩).isLt
      omega
    -- Derive `(j + 1) * L ≤ a j` and `a j + (r - 1 - j) * L ≤ M - 1` by induction.
    have hlo_bound : ∀ k : ℕ, (hk : k < r - 1) → (k + 1) * L ≤ (a ⟨k, hk⟩).val := by
      intro k
      induction k with
      | zero => intro _; simpa using hgap0
      | succ m ih =>
          intro hms
          have h1 := ih (by omega)
          have h2 := hgap_mid ⟨m, by omega⟩
          dsimp only at h2
          have : (m + 1 + 1) * L = (m + 1) * L + L := by ring
          omega
    have hhi_bound : ∀ d : ℕ, (hd : d < r - 1) →
        (a ⟨r - 2 - d, by omega⟩).val + (d + 1) * L ≤ M - 1 := by
      intro d
      induction d with
      | zero => intro _; simpa using hgap_last
      | succ m ih =>
          intro hms
          have h1 := ih (by omega)
          have h2 := hgap_mid ⟨r - 2 - (m + 1), by omega⟩
          dsimp only at h2
          have hidx : (⟨r - 2 - (m + 1) + 1, by omega⟩ : Fin (r - 1)) = ⟨r - 2 - m, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx] at h2
          have : (m + 1 + 1) * L = (m + 1) * L + L := by ring
          omega
    have ha_mem : a ∈ validA := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j => ⟨hlo_bound j.1 j.isLt, ?_⟩, hgap_mid⟩⟩
      have h2 := hhi_bound (r - 2 - j.1) (by omega)
      have hidx1 : (⟨r - 2 - (r - 2 - j.1), by omega⟩ : Fin (r - 1)) = j :=
        Fin.ext (by dsimp only; omega)
      have hidx2 : r - 2 - j.1 + 1 = r - 1 - j.1 := by omega
      rw [hidx1, hidx2] at h2
      exact h2
    exact Finset.mem_biUnion.mpr ⟨a, ha_mem, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  -- Bound each fiber cardinality using AM–GM on the `r` gaps `d_i`.
  have hfiber_card : ∀ a ∈ validA,
      ((fiber a).card : ℝ) ≤
        (M : ℝ) ^ 2 * (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) *
          (M : ℝ) ^ (v - (r * n - (r - 1))) := by
    intro a ha
    obtain ⟨ha_bounds, ha_step⟩ := (Finset.mem_filter.mp ha).2
    let lo : Fin r → ℕ := fun i => if h : 0 < i.1 then (a ⟨i.1 - 1, by omega⟩).val else 0
    let hi : Fin r → ℕ := fun i => if h : i.1 + 1 < r then (a ⟨i.1, by omega⟩).val else M - 1
    let d : Fin r → ℕ := fun i => hi i - lo i + 1
    have hd_pos : ∀ i : Fin r, 0 < d i := fun i => Nat.succ_pos _
    have hd_le_M : ∀ i : Fin r, d i ≤ M := by
      intro i
      have hhi_lt : hi i < M := by
        by_cases h1 : i.1 + 1 < r
        · simp only [hi, h1, ↓reduceDIte]; exact (a ⟨i.1, by omega⟩).isLt
        · simp only [hi, h1, ↓reduceDIte]; omega
      dsimp only [d]; omega
    -- Inject `fiber a` into `(∀ i : Fin r, ↥(I i) → Fin (d i)) × ({z : Fin v // z ∉ U} → Fin M)`.
    let enc : (Fin v → Fin M) →
        (∀ i : Fin r, ↥(I i) → Fin (d i)) × ({z : Fin v // z ∉ U} → Fin M) :=
      fun t =>
        (fun i u => if h : (t u.1).val - lo i < d i then ⟨(t u.1).val - lo i, h⟩ else ⟨0, hd_pos i⟩,
         fun z => t z.1)
    have hbounds_t : ∀ t ∈ fiber a, ∀ (i : Fin r) (u : Fin v), u ∈ s i →
        lo i ≤ (t u).val ∧ (t u).val ≤ hi i := by
      intro t ht i u hui
      obtain ⟨htC, hta⟩ := Finset.mem_filter.mp ht
      have hconf := (mem_chainEvent.mp htC).1
      constructor
      · by_cases h0 : 0 < i.1
        · simp only [lo, h0, ↓reduceDIte]
          obtain ⟨x', hx', -, hmin⟩ := hconf ⟨i.1 - 1, by omega⟩
          have hxx' : x' = x ⟨i.1 - 1, by omega⟩ :=
            Finset.singleton_injective (hx'.symm.trans (hx_spec _))
          subst hxx'
          have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
          have h1 := hmin u (hidx.symm ▸ hui)
          have htx : t (x ⟨i.1 - 1, by omega⟩) = a ⟨i.1 - 1, by omega⟩ := congr_fun hta _
          rwa [htx] at h1
        · simp only [lo, h0, ↓reduceDIte]; exact Nat.zero_le _
      · by_cases h1 : i.1 + 1 < r
        · simp only [hi, h1, ↓reduceDIte]
          obtain ⟨x', hx', hmax, -⟩ := hconf ⟨i.1, by omega⟩
          have hxx' : x' = x ⟨i.1, by omega⟩ :=
            Finset.singleton_injective (hx'.symm.trans (hx_spec _))
          subst hxx'
          have h2 := hmax u hui
          have htx : t (x ⟨i.1, by omega⟩) = a ⟨i.1, by omega⟩ := congr_fun hta _
          rwa [htx] at h2
        · simp only [hi, h1, ↓reduceDIte]
          have := (t u).isLt; omega
    have hinj : Set.InjOn enc (fiber a : Set (Fin v → Fin M)) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have hta₁ := (Finset.mem_filter.mp ht₁).2
      have hta₂ := (Finset.mem_filter.mp ht₂).2
      funext u
      by_cases huU : u ∈ U
      · rw [hU_eq, Finset.mem_union] at huU
        rcases huU with huX | huI
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp huX
          exact (congr_fun hta₁ j).trans (congr_fun hta₂ j).symm
        · obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp huI
          have husi : u ∈ s i := (Finset.mem_sdiff.mp hui).1
          have hb1 := hbounds_t t₁ ht₁ i u husi
          have hb2 := hbounds_t t₂ ht₂ i u husi
          have hlt1 : (t₁ u).val - lo i < d i := by dsimp only [d]; omega
          have hlt2 : (t₂ u).val - lo i < d i := by dsimp only [d]; omega
          have h1 := congr_fun (congr_fun (congr_arg Prod.fst hEq) i) ⟨u, hui⟩
          simp only [enc, hlt1, hlt2, ↓reduceDIte] at h1
          have hval := congr_arg (Fin.val : Fin (d i) → ℕ) h1
          dsimp only at hval
          exact Fin.ext (by omega)
      · exact congr_fun (congr_arg Prod.snd hEq) ⟨u, huU⟩
    have hle_nat := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
    have hcard_compl : Fintype.card {z : Fin v // z ∉ U} = v - (r * n - (r - 1)) := by
      let Ψ : {z : Fin v // z ∉ U} ≃ ↥(Finset.univ \ U) :=
        { toFun := fun z => ⟨z.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, z.2⟩⟩
          invFun := fun z => ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr Ψ, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hU_card]
    have hcard_cod :
        (Finset.univ : Finset ((∀ i : Fin r, ↥(I i) → Fin (d i)) ×
          ({z : Fin v // z ∉ U} → Fin M))).card =
          (∏ i : Fin r, d i ^ (I i).card) * M ^ (v - (r * n - (r - 1))) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun,
        Fintype.card_fin, hcard_compl]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [hcard_cod] at hle_nat
    -- Pull out `M ^ 2` for `i = 0` and `i = r - 1` (which have `n - 1 = (n - 2) + 1` vertices).
    let extra : Fin r → ℕ := fun i => if i.1 = 0 ∨ i.1 = r - 1 then M else 1
    have hprod_extra : ∏ i : Fin r, d i ^ (I i).card ≤ M ^ 2 * ∏ i : Fin r, d i ^ (n - 2) := by
      have hterm : ∀ i : Fin r, d i ^ (I i).card ≤ extra i * d i ^ (n - 2) := by
        intro i
        rw [hI_card i]
        by_cases hbd : i.1 = 0 ∨ i.1 = r - 1
        · simp only [extra, hbd, ↓reduceIte]
          have hsub : n - 1 = (n - 2) + 1 := by omega
          rw [hsub, pow_succ, mul_comm]
          exact Nat.mul_le_mul_right _ (hd_le_M i)
        · simp [extra, hbd]
      have hprod_ex : ∏ i : Fin r, extra i = M ^ 2 := by
        have hS : (Finset.univ.filter fun i : Fin r => i.1 = 0 ∨ i.1 = r - 1) =
            {⟨0, by omega⟩, ⟨r - 1, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
        calc ∏ i : Fin r, extra i
            = ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 = 0 ∨ i.1 = r - 1), M := by
                rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          _ = M ^ 2 := by
                rw [hS, Finset.prod_const,
                  Finset.card_pair (by intro h; have := congr_arg Fin.val h; dsimp only at this; omega)]
      calc ∏ i : Fin r, d i ^ (I i).card
          ≤ ∏ i : Fin r, (extra i * d i ^ (n - 2)) :=
              Finset.prod_le_prod fun i _ => hterm i
        _ = (∏ i : Fin r, extra i) * ∏ i : Fin r, d i ^ (n - 2) := Finset.prod_mul_distrib
        _ = M ^ 2 * ∏ i : Fin r, d i ^ (n - 2) := by rw [hprod_ex]
    have hsum_d : ∑ i : Fin r, d i = M + r - 1 := by
      refine sum_chain_gaps hr hM (fun j => (a j).val)
        (fun j => by have := ha_step j; omega) ?_
      have hlast_b := (ha_bounds ⟨r - 2, by omega⟩).2
      omega
    have hamgm : (∏ i : Fin r, (d i : ℝ)) ≤ (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ r := by
      have h := am_gm_fin (by omega : 1 ≤ r) (d := fun i : Fin r => (d i : ℝ))
        (fun i => by positivity)
      have hsumR : (∑ i : Fin r, (d i : ℝ)) = (M : ℝ) + (r : ℝ) - 1 := by
        have h1 : (∑ i : Fin r, (d i : ℝ)) = ((M + r - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_d
        rw [h1, Nat.cast_sub (by omega : 1 ≤ M + r), Nat.cast_add, Nat.cast_one]
      rwa [hsumR] at h
    have hamgm_pow : (∏ i : Fin r, (d i : ℝ) ^ (n - 2)) ≤
        (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) := by
      rw [Finset.prod_pow, pow_mul]
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => by positivity) hamgm (n - 2)
    have hnat_bound : (fiber a).card ≤
        M ^ 2 * (∏ i : Fin r, d i ^ (n - 2)) * M ^ (v - (r * n - (r - 1))) :=
      le_trans hle_nat (Nat.mul_le_mul_right _ hprod_extra)
    have hreal_bound : ((fiber a).card : ℝ) ≤
        (M : ℝ) ^ 2 * (∏ i : Fin r, (d i : ℝ) ^ (n - 2)) *
          (M : ℝ) ^ (v - (r * n - (r - 1))) := by
      exact_mod_cast hnat_bound
    calc ((fiber a).card : ℝ)
        ≤ (M : ℝ) ^ 2 * (∏ i : Fin r, (d i : ℝ) ^ (n - 2)) *
            (M : ℝ) ^ (v - (r * n - (r - 1))) := hreal_bound
      _ ≤ (M : ℝ) ^ 2 * (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) *
            (M : ℝ) ^ (v - (r * n - (r - 1))) := by gcongr
  -- Sum over `a ∈ validA` and divide by `M ^ v`.
  have hchain_card : ((chainEvent (M := M) L s).card : ℝ) ≤
      ((M - r * L : ℕ) : ℝ) ^ (r - 1) * (M : ℝ) ^ 2 *
        (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) *
          (M : ℝ) ^ (v - (r * n - (r - 1))) := by
    calc ((chainEvent (M := M) L s).card : ℝ)
        ≤ ((validA.biUnion fiber).card : ℝ) := by exact_mod_cast Finset.card_le_card hchain_sub
      _ ≤ (∑ a ∈ validA, (fiber a).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ a ∈ validA, ((fiber a).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _a ∈ validA, ((M : ℝ) ^ 2 * (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) *
            (M : ℝ) ^ (v - (r * n - (r - 1)))) := Finset.sum_le_sum hfiber_card
      _ = (validA.card : ℝ) * ((M : ℝ) ^ 2 * (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) *
            (M : ℝ) ^ (v - (r * n - (r - 1)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M - r * L : ℕ) : ℝ) ^ (r - 1) *
            ((M : ℝ) ^ 2 * (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) *
              (M : ℝ) ^ (v - (r * n - (r - 1)))) := by
            have hvA : (validA.card : ℝ) ≤ ((M - r * L : ℕ) : ℝ) ^ (r - 1) := by
              exact_mod_cast hvalidA_card
            have hnonneg : 0 ≤ (M : ℝ) ^ 2 * (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) *
                (M : ℝ) ^ (v - (r * n - (r - 1))) := by
              have hnum : 0 ≤ (M : ℝ) + (r : ℝ) - 1 := by
                have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
                linarith
              positivity
            exact mul_le_mul_of_nonneg_right hvA hnonneg
      _ = ((M - r * L : ℕ) : ℝ) ^ (r - 1) * (M : ℝ) ^ 2 *
            (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) *
              (M : ℝ) ^ (v - (r * n - (r - 1))) := by ring
  rw [fprob_uniformProb]
  have huniv : (Fintype.card (Fin v → Fin M) : ℝ) = (M : ℝ) ^ v := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_cast
  rw [huniv, div_le_iff₀ (pow_pos hM_pos v)]
  have hexp_sum : (r - 1) + 2 + r * (n - 2) + (v - (r * n - (r - 1))) = v := by
    have hmul : r * (n - 2) + 2 * r = r * n := by
      calc r * (n - 2) + 2 * r = r * ((n - 2) + 2) := by ring
        _ = r * n := by rw [Nat.sub_add_cancel hn]
    omega
  have hrew : (((M - r * L : ℕ) : ℝ) / (M : ℝ)) ^ (r - 1) *
        ((((M : ℝ) + (r : ℝ) - 1) / (M : ℝ)) / (r : ℝ)) ^ (r * (n - 2)) * (M : ℝ) ^ v =
      ((M - r * L : ℕ) : ℝ) ^ (r - 1) * (M : ℝ) ^ 2 *
        (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) ^ (r * (n - 2)) *
          (M : ℝ) ^ (v - (r * n - (r - 1))) := by
    conv_lhs => rw [← hexp_sum, pow_add, pow_add, pow_add]
    have hdiv_rew : (((M : ℝ) + (r : ℝ) - 1) / (M : ℝ)) / (r : ℝ) =
        (((M : ℝ) + (r : ℝ) - 1) / (r : ℝ)) / (M : ℝ) := by ring
    rw [hdiv_rew, div_pow, div_pow]
    field_simp [ne_of_gt hM_pos]
  linarith

/-- Choice of explicit finite discretization size `M ≥ 1` and threshold `L` yielding clean
`M`-independent probability bounds for both `shortEvent` and `chainEvent`:
- `Pr(shortEvent L f) ≤ n · ((1 - p) / r) ^ (n - 1)`,
- `Pr(chainEvent L s) ≤ 2 ^ r · p ^ (r - 1) / r ^ (r · (n - 2))`. -/
theorem exists_discretization_short_chain {v n r : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {F : Finset (Finset (Fin v))} (hunif : ∀ e ∈ F, e.card = n) :
    ∃ (M L : ℕ), 1 ≤ M ∧
      (∀ f ∈ F, fprob (uniformProb (Fin v → Fin M)) (shortEvent (M := M) L f) ≤
        (n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1)) ∧
      (∀ s : Fin r → Finset (Fin v), IsRChain F s →
        fprob (uniformProb (Fin v → Fin M)) (chainEvent (M := M) L s) ≤
          (2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  set M : ℕ := max (Nat.ceil ((r : ℝ) / p)) (2 * r * r * n + 1)
  have hM1 : 1 ≤ M := le_trans (by omega : 1 ≤ 2 * r * r * n + 1) (le_max_right _ _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set L : ℕ := Nat.floor ((M : ℝ) * (1 - p) / (r : ℝ))
  have hL_le : (L : ℝ) ≤ (M : ℝ) * (1 - p) / (r : ℝ) := Nat.floor_le (by positivity)
  have hL_gt : (M : ℝ) * (1 - p) / (r : ℝ) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
  refine ⟨M, L, hM1, ?_, ?_⟩
  · intro f hf
    have h1 := fprob_shortEvent_le (v := v) (M := M) (L := L) hM1 (by omega) (hunif f hf)
    have hLM : (L : ℝ) / (M : ℝ) ≤ (1 - p) / (r : ℝ) := by
      rw [div_le_iff₀ hM_pos]
      have : (1 - p) / (r : ℝ) * (M : ℝ) = (M : ℝ) * (1 - p) / (r : ℝ) := by ring
      linarith
    have hpow : ((L : ℝ) / (M : ℝ)) ^ (n - 1) ≤ ((1 - p) / (r : ℝ)) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hLM (n - 1)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpow (by positivity))
  · intro s hs
    have h1 := fprob_chainEvent_le (v := v) (M := M) (L := L) hr hn hM1 hs
      (fun i => hunif (s i) (hs.1 i))
    -- Factor 1: `(M - r * L) / M ≤ p + r / M ≤ 2 * p`.
    have hrM_le_p : (r : ℝ) / (M : ℝ) ≤ p := by
      have hceil : (r : ℝ) / p ≤ (M : ℝ) :=
        le_trans (Nat.le_ceil ((r : ℝ) / p)) (by exact_mod_cast le_max_left _ _)
      rw [div_le_iff₀ hM_pos]
      have := (div_le_iff₀ hp0).mp hceil
      linarith
    have hfac1 : ((M - r * L : ℕ) : ℝ) / (M : ℝ) ≤ 2 * p := by
      have hrL_le_M : r * L ≤ M := by
        have hR : ((r * L : ℕ) : ℝ) ≤ (M : ℝ) := by
          push_cast
          have : (r : ℝ) * ((M : ℝ) * (1 - p) / (r : ℝ)) = (M : ℝ) * (1 - p) := by
            field_simp [ne_of_gt hr_pos]
          nlinarith
        exact_mod_cast hR
      have hsub : ((M - r * L : ℕ) : ℝ) = (M : ℝ) - (r : ℝ) * (L : ℝ) := by
        rw [Nat.cast_sub hrL_le_M, Nat.cast_mul]
      rw [hsub, div_le_iff₀ hM_pos]
      have hrL_gt : (M : ℝ) * (1 - p) - (r : ℝ) < (r : ℝ) * (L : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hL_gt hr_pos
        have hEq : (r : ℝ) * ((M : ℝ) * (1 - p) / (r : ℝ) - 1) = (M : ℝ) * (1 - p) - (r : ℝ) := by
          field_simp [ne_of_gt hr_pos]
        linarith
      have hr_le_Mp : (r : ℝ) ≤ p * (M : ℝ) := (div_le_iff₀ hM_pos).mp hrM_le_p
      linarith
    have hfac1_pow : (((M - r * L : ℕ) : ℝ) / (M : ℝ)) ^ (r - 1) ≤ (2 : ℝ) ^ (r - 1) * p ^ (r - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hfac1 (r - 1)
    -- Factor 2: `((M + r - 1) / M) ^ (r * (n - 2)) ≤ exp (1 / 2) ≤ 2`.
    have hfac2_pow : (((M : ℝ) + (r : ℝ) - 1) / (M : ℝ)) ^ (r * (n - 2)) ≤ 2 := by
      have hstep : ((M : ℝ) + (r : ℝ) - 1) / (M : ℝ) ≤ Real.exp (((r : ℝ) - 1) / (M : ℝ)) := by
        have hEq : ((M : ℝ) + (r : ℝ) - 1) / (M : ℝ) = ((r : ℝ) - 1) / (M : ℝ) + 1 := by
          field_simp [ne_of_gt hM_pos]; ring
        rw [hEq]
        exact Real.add_one_le_exp _
      have hexp_arg : ((r * (n - 2) : ℕ) : ℝ) * (((r : ℝ) - 1) / (M : ℝ)) ≤ 1 / 2 := by
        have hM_ge : (2 * r * r * n : ℝ) ≤ (M : ℝ) := by
          have : 2 * r * r * n ≤ M := le_trans (by omega : 2 * r * r * n ≤ 2 * r * r * n + 1)
            (le_max_right _ _)
          exact_mod_cast this
        have hn2 : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
        have hnum : ((r * (n - 2) : ℕ) : ℝ) * ((r : ℝ) - 1) ≤ (r : ℝ) * (r : ℝ) * (n : ℝ) := by
          push_cast
          have hr1 : (r : ℝ) - 1 ≤ (r : ℝ) := by linarith
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by positivity
          have hn2_nn : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by positivity
          nlinarith
        rw [mul_div_assoc', div_le_iff₀ hM_pos]
        linarith
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]
          norm_num
        have he_lt : Real.exp 1 < 4 := by
          have := Real.exp_one_lt_d9
          linarith
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (((M : ℝ) + (r : ℝ) - 1) / (M : ℝ)) ^ (r * (n - 2))
          ≤ (Real.exp (((r : ℝ) - 1) / (M : ℝ))) ^ (r * (n - 2)) := by
              have hnn : 0 ≤ ((M : ℝ) + (r : ℝ) - 1) / (M : ℝ) := by
                have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
                have : (0 : ℝ) ≤ (r : ℝ) := by positivity
                exact div_nonneg (by linarith) (le_of_lt hM_pos)
              exact pow_le_pow_left₀ hnn hstep (r * (n - 2))
        _ = Real.exp (((r * (n - 2) : ℕ) : ℝ) * (((r : ℝ) - 1) / (M : ℝ))) :=
              (Real.exp_natCast_mul (r * (n - 2)) _).symm
        _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hexp_arg
        _ ≤ 2 := hexp_half
    -- Combine factors 1 and 2.
    have h2r : (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ r := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
    have hMr1_nn : 0 ≤ ((M : ℝ) + (r : ℝ) - 1) / (M : ℝ) := by
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      exact div_nonneg (by linarith) (le_of_lt hM_pos)
    calc fprob (uniformProb (Fin v → Fin M)) (chainEvent (M := M) L s)
        ≤ (((M - r * L : ℕ) : ℝ) / (M : ℝ)) ^ (r - 1) *
            ((((M : ℝ) + (r : ℝ) - 1) / (M : ℝ)) ^ (r * (n - 2)) / (r : ℝ) ^ (r * (n - 2))) := by
              simpa [div_pow] using h1
      _ ≤ ((2 : ℝ) ^ (r - 1) * p ^ (r - 1)) * (2 / (r : ℝ) ^ (r * (n - 2))) := by
            gcongr
      _ = (2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2)) := by
            rw [← h2r]; ring

/-! ### Shared Analytic Parameter Bounds for `n ≥ 37` and `p = 3 · ln n / n` -/

/-- For `n ≥ 37` and `p = 3 · ln n / n`, we have `0 < p < 1` and `(1 - p) ^ (n - 1) ≤ 1 / n ^ 2`. -/
private theorem ck_param_bounds {n : ℕ} (hn : 37 ≤ n) :
    let p : ℝ := 3 * Real.log (n : ℝ) / (n : ℝ)
    0 < p ∧ p < 1 ∧ (1 - p) ^ (n - 1) ≤ ((n : ℝ) ^ 2)⁻¹ ∧ 1 ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he_lt_n : Real.exp 1 < (n : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have h2 : (37 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_of_lt he_lt_n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsq_gt6 : (6 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (37 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h3log_lt : 3 * Real.log (n : ℝ) < (n : ℝ) := by
    have h1 := log_le_two_mul_sqrt hn_pos
    have h2 := Real.mul_self_sqrt (le_of_lt hn_pos)
    nlinarith
  set p : ℝ := 3 * Real.log (n : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos (by linarith) hn_pos
  have hp1 : p < 1 := (div_lt_one hn_pos).mpr h3log_lt
  have hpow : (1 - p) ^ (n - 1) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    have h1 : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p); linarith
    have hexp_le : -((n - 1 : ℕ) : ℝ) * p ≤ -(2 * Real.log (n : ℝ)) := by
      have hn1 : (2 : ℝ) * (n : ℝ) ≤ 3 * ((n - 1 : ℕ) : ℝ) := by
        have : 2 * n ≤ 3 * (n - 1) := by omega
        exact_mod_cast this
      have hmul : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ 3 * ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hn1 (le_of_lt hlog_pos)
      have hdiv : 2 * Real.log (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p := by
        simp only [p]
        rw [← mul_div_assoc, le_div_iff₀ hn_pos]
        linarith
      linarith
    calc (1 - p) ^ (n - 1)
        ≤ (Real.exp (-p)) ^ (n - 1) := pow_le_pow_left₀ (by linarith) h1 (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (-p)) := (Real.exp_natCast_mul (n - 1) (-p)).symm
      _ = Real.exp (-((n - 1 : ℕ) : ℝ) * p) := by ring_nf
      _ ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hexp_le
      _ = ((n : ℝ) ^ 2)⁻¹ := by
            rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by
              norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
  exact ⟨hp0, hp1, hpow, hlog_ge1⟩

/-- Helper identities for `K = (n / ln n) ^ ((r - 1) / r)` when `n ≥ 37` and `r ≥ 2`:
`K ^ r = (n / ln n) ^ (r - 1)` and `K ≤ n`. -/
private theorem ck_K_props {n r : ℕ} (hr : 2 ≤ r) (hn : 37 ≤ n) :
    let K : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ))
    K ^ r = ((n : ℝ) / Real.log (n : ℝ)) ^ (r - 1) ∧ K ≤ (n : ℝ) := by
  obtain ⟨hp0, hp1, -, hlog_ge1⟩ := ck_param_bounds hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hbase_ge1 : 1 ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [one_le_div hlog_pos]
    have h3 : 3 * Real.log (n : ℝ) < (n : ℝ) := (div_lt_one hn_pos).mp hp1
    linarith
  have hbase_nn : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by linarith
  set K : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ))
  constructor
  · rw [← Real.rpow_natCast K r]
    simp only [K]
    rw [← Real.rpow_mul hbase_nn]
    have hexp : (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) = ((r - 1 : ℕ) : ℝ) := by
      rw [div_mul_cancel₀ _ (ne_of_gt hr_pos), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hexp, Real.rpow_natCast]
  · have hexp_le1 : ((r : ℝ) - 1) / (r : ℝ) ≤ 1 := by
      rw [div_le_one hr_pos]; linarith
    calc K ≤ ((n : ℝ) / Real.log (n : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
      _ = (n : ℝ) / Real.log (n : ℝ) := Real.rpow_one _
      _ ≤ (n : ℝ) := div_le_self (le_of_lt hn_pos) hlog_ge1

/-! ### Cherkashin–Kozik (2015) Theorem 2: Global $r$-Colourability -/

/-- `Fin v` core of Cherkashin–Kozik Theorem 2. -/
private theorem hypergraphColorable_of_ck_global_fin {v n r : ℕ} (hr : 2 ≤ r) (hn : 37 ≤ n)
    {F : Finset (Finset (Fin v))} (hunif : ∀ e ∈ F, e.card = n)
    (hcard : (F.card : ℝ) ≤
      (12 * (r : ℝ) ^ 2)⁻¹ * ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) *
        (r : ℝ) ^ n) :
    F.HypergraphColorable r := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hp0, hp1, h1p_pow, hlog_ge1⟩ := ck_param_bounds hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set p : ℝ := 3 * Real.log (n : ℝ) / (n : ℝ)
  set K : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ))
  obtain ⟨hKr, hKn⟩ := ck_K_props hr hn
  obtain ⟨M, L, hM1, hshort, hchain⟩ :=
    exists_discretization_short_chain hr (by omega) hp0 hp1 hunif
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  -- Enumerate all `r`-chains in `F` inside `Fintype` of `Fin r → ↥F`.
  let allChains : Finset (Fin r → Finset (Fin v)) :=
    (Finset.univ.image fun g : Fin r → ↥F => (fun i => (g i).1)).filter (IsRChain F)
  have hallChains_mem : ∀ s : Fin r → Finset (Fin v), IsRChain F s → s ∈ allChains := by
    intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hs⟩
    exact ⟨fun i => ⟨s i, hs.1 i⟩, Finset.mem_univ _, rfl⟩
  have hallChains_card : allChains.card ≤ F.card ^ r := by
    calc allChains.card
        ≤ (Finset.univ.image fun g : Fin r → ↥F => (fun i => (g i).1)).card :=
            Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin r → ↥F)).card := Finset.card_image_le
      _ = F.card ^ r := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  let badAll : Finset (Fin v → Fin M) :=
    F.biUnion (shortEvent (M := M) L) ∪ allChains.biUnion (chainEvent (M := M) L)
  -- Show `fprob (uniformProb _) badAll < 1`.
  have hshort_tot : fprob (uniformProb (Fin v → Fin M)) (F.biUnion (shortEvent (M := M) L)) ≤
      (1 / 24 : ℝ) := by
    have hunion : fprob (uniformProb (Fin v → Fin M)) (F.biUnion (shortEvent (M := M) L)) ≤
        ∑ f ∈ F, fprob (uniformProb (Fin v → Fin M)) (shortEvent (M := M) L f) := by
      simp_rw [fprob_uniformProb, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have hcard_le : ((F.biUnion (shortEvent (M := M) L)).card : ℝ) ≤
          ∑ f ∈ F, ((shortEvent (M := M) L f).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le (s := F) (t := shortEvent (M := M) L)
      exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have hsum_le : ∑ f ∈ F, fprob (uniformProb (Fin v → Fin M)) (shortEvent (M := M) L f) ≤
        (F.card : ℝ) * ((n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1)) := by
      calc ∑ f ∈ F, fprob (uniformProb (Fin v → Fin M)) (shortEvent (M := M) L f)
          ≤ ∑ _f ∈ F, ((n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1)) := Finset.sum_le_sum hshort
        _ = (F.card : ℝ) * ((n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hm_le : (F.card : ℝ) ≤ (12 * (r : ℝ) ^ 2)⁻¹ * (n : ℝ) * (r : ℝ) ^ n := by
      calc (F.card : ℝ) ≤ (12 * (r : ℝ) ^ 2)⁻¹ * K * (r : ℝ) ^ n := hcard
        _ ≤ (12 * (r : ℝ) ^ 2)⁻¹ * (n : ℝ) * (r : ℝ) ^ n := by gcongr
    have hbound : (F.card : ℝ) * ((n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1)) ≤ 1 / 24 := by
      have hrn : (r : ℝ) ^ n = (r : ℝ) * (r : ℝ) ^ (n - 1) := by
        have : n = 1 + (n - 1) := by omega
        conv_lhs => rw [this, pow_add, pow_one]
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      calc (F.card : ℝ) * ((n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1))
          ≤ ((12 * (r : ℝ) ^ 2)⁻¹ * (n : ℝ) * (r : ℝ) ^ n) *
              ((n : ℝ) * (((n : ℝ) ^ 2)⁻¹ / (r : ℝ) ^ (n - 1))) := by
                rw [div_pow]
                gcongr
        _ = (12 * (r : ℝ))⁻¹ := by
              rw [hrn]
              field_simp [ne_of_gt hr_pos, ne_of_gt hn_pos]
        _ ≤ 1 / 24 := by
              rw [one_div]
              exact inv_anti₀ (by norm_num) (by linarith)
    exact le_trans hunion (le_trans hsum_le hbound)
  have hchain_tot : fprob (uniformProb (Fin v → Fin M)) (allChains.biUnion (chainEvent (M := M) L)) ≤
      (1 / 4 : ℝ) := by
    have hunion : fprob (uniformProb (Fin v → Fin M)) (allChains.biUnion (chainEvent (M := M) L)) ≤
        ∑ s ∈ allChains, fprob (uniformProb (Fin v → Fin M)) (chainEvent (M := M) L s) := by
      simp_rw [fprob_uniformProb, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have hcard_le : ((allChains.biUnion (chainEvent (M := M) L)).card : ℝ) ≤
          ∑ s ∈ allChains, ((chainEvent (M := M) L s).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le (s := allChains) (t := chainEvent (M := M) L)
      exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have hsum_le : ∑ s ∈ allChains, fprob (uniformProb (Fin v → Fin M)) (chainEvent (M := M) L s) ≤
        (F.card : ℝ) ^ r * ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) := by
      calc ∑ s ∈ allChains, fprob (uniformProb (Fin v → Fin M)) (chainEvent (M := M) L s)
          ≤ ∑ _s ∈ allChains, ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) :=
              Finset.sum_le_sum fun s hs => hchain s (Finset.mem_filter.mp hs).2
        _ = (allChains.card : ℝ) * ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (F.card : ℝ) ^ r * ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) := by
              have hC : (allChains.card : ℝ) ≤ (F.card : ℝ) ^ r := by exact_mod_cast hallChains_card
              gcongr
    have hm_pow : (F.card : ℝ) ^ r ≤
        ((12 * (r : ℝ) ^ 2)⁻¹) ^ r * ((n : ℝ) / Real.log (n : ℝ)) ^ (r - 1) * (r : ℝ) ^ (r * n) := by
      have h1 := pow_le_pow_left₀ (by positivity) hcard r
      rw [mul_pow, mul_pow, hKr, ← pow_mul, mul_comm n r] at h1
      exact h1
    have hpow_r_cancel : (r : ℝ) ^ (r * n) / (r : ℝ) ^ (r * (n - 2)) = ((r : ℝ) ^ 2) ^ r := by
      have hmul : r * n = r * (n - 2) + 2 * r := by
        calc r * n = r * ((n - 2) + 2) := by rw [Nat.sub_add_cancel (by omega)]
          _ = r * (n - 2) + 2 * r := by ring
      rw [hmul, pow_add, mul_div_cancel_left₀ _ (by positivity), pow_mul]
    have hlog_cancel : ((n : ℝ) / Real.log (n : ℝ)) ^ (r - 1) * p ^ (r - 1) = (3 : ℝ) ^ (r - 1) := by
      rw [← mul_pow]
      congr 1
      simp only [p]
      field_simp [ne_of_gt hn_pos, ne_of_gt hlog_pos]
    have h23 : (2 : ℝ) ^ r * (3 : ℝ) ^ (r - 1) ≤ (6 : ℝ) ^ r := by
      have h3le : (3 : ℝ) ^ (r - 1) ≤ (3 : ℝ) ^ r :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
      calc (2 : ℝ) ^ r * (3 : ℝ) ^ (r - 1)
          ≤ (2 : ℝ) ^ r * (3 : ℝ) ^ r := by gcongr
        _ = (6 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    have hhalf_r : (1 / 2 : ℝ) ^ r ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
        _ = 1 / 4 := by norm_num
    have hbound : (F.card : ℝ) ^ r * ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) ≤ 1 / 4 := by
      calc (F.card : ℝ) ^ r * ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2)))
          ≤ (((12 * (r : ℝ) ^ 2)⁻¹) ^ r * ((n : ℝ) / Real.log (n : ℝ)) ^ (r - 1) * (r : ℝ) ^ (r * n)) *
              ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) := by gcongr
        _ = ((12 * (r : ℝ) ^ 2)⁻¹) ^ r * ((r : ℝ) ^ (r * n) / (r : ℝ) ^ (r * (n - 2))) *
              ((2 : ℝ) ^ r * (((n : ℝ) / Real.log (n : ℝ)) ^ (r - 1) * p ^ (r - 1))) := by ring
        _ = ((12 * (r : ℝ) ^ 2)⁻¹) ^ r * ((r : ℝ) ^ 2) ^ r * ((2 : ℝ) ^ r * (3 : ℝ) ^ (r - 1)) := by
              rw [hpow_r_cancel, hlog_cancel]
        _ ≤ ((12 * (r : ℝ) ^ 2)⁻¹) ^ r * ((r : ℝ) ^ 2) ^ r * (6 : ℝ) ^ r := by gcongr
        _ = ((12 * (r : ℝ) ^ 2)⁻¹ * (r : ℝ) ^ 2 * 6) ^ r := by rw [mul_pow, mul_pow]
        _ = (1 / 2 : ℝ) ^ r := by
              congr 1; field_simp [ne_of_gt hr_pos]; ring
        _ ≤ 1 / 4 := hhalf_r
    exact le_trans hunion (le_trans hsum_le hbound)
  have hbad_lt1 : fprob (uniformProb (Fin v → Fin M)) badAll < 1 := by
    have hunion : fprob (uniformProb (Fin v → Fin M)) badAll ≤
        fprob (uniformProb (Fin v → Fin M)) (F.biUnion (shortEvent (M := M) L)) +
        fprob (uniformProb (Fin v → Fin M)) (allChains.biUnion (chainEvent (M := M) L)) := by
      simp_rw [fprob_uniformProb]
      rw [← add_div]
      gcongr
      exact_mod_cast Finset.card_union_le _ _
    linarith
  have hbad_lt_univ : badAll.card < (Finset.univ : Finset (Fin v → Fin M)).card := by
    rw [fprob_uniformProb] at hbad_lt1
    have hpos : (0 : ℝ) < (Fintype.card (Fin v → Fin M) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin v → Fin M)
    have hltR : (badAll.card : ℝ) < (Fintype.card (Fin v → Fin M) : ℝ) :=
      (div_lt_one hpos).mp hbad_lt1
    rw [Finset.card_univ]
    exact_mod_cast hltR
  obtain ⟨t, -, ht_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt_univ
  refine ⟨greedyColorR F (by omega) t, ?_⟩
  by_contra hnot_proper
  obtain ⟨s, hsR, hsconf⟩ :=
    exists_conflicting_rChain_of_not_proper (by omega) (fun e he => by rw [hunif e he]; omega)
      t hnot_proper
  have hno_short : ∀ i : Fin r, ¬ IsShortEdge L t (s i) := fun i hsh =>
    ht_good (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨s i, hsR.1 i, mem_shortEvent.mpr hsh⟩))
  have hs_chain : t ∈ chainEvent (M := M) L s := by
    refine mem_chainEvent.mpr ⟨fun i => ?_, hno_short⟩
    obtain ⟨x, hinter, hmax, hmin⟩ := hsconf i
    exact ⟨x, hinter, fun u hu => birthTime_le_of_lexRank_le (hmax u hu),
      fun w hw => birthTime_le_of_lexRank_le (hmin w hw)⟩
  exact ht_good (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨s, hallChains_mem s hsR, hs_chain⟩))

/-- **Cherkashin–Kozik (2015) Theorem 2 (explicit finite bound):**
for all `r ≥ 2` and `n ≥ 37`, every `n`-uniform hypergraph `F` with at most
`(12 · r ^ 2)⁻¹ · (n / ln n) ^ ((r - 1) / r) · r ^ n` edges is `r`-colourable. -/
theorem hypergraphColorable_of_ck_global {α : Type*} [DecidableEq α]
    {n r : ℕ} (hr : 2 ≤ r) (hn : 37 ≤ n)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hcard : (F.card : ℝ) ≤
      (12 * (r : ℝ) ^ 2)⁻¹ * ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) *
        (r : ℝ) ^ n) :
    F.HypergraphColorable r := by
  classical
  by_cases hFempty : F = ∅
  · subst hFempty
    exact ⟨fun _ => ⟨0, by omega⟩, by simp [Finset.IsProperHypergraphColoring]⟩
  have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
  let V : Finset α := F.biUnion id
  let eV : ↥V ≃ Fin V.card := Fintype.equivFinOfCardEq (Fintype.card_coe V)
  obtain ⟨e₀, he₀⟩ := hFne
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hunif e₀ he₀]; omega : 0 < e₀.card)
  have hx₀V : x₀ ∈ V := Finset.mem_biUnion.mpr ⟨e₀, he₀, hx₀⟩
  let toFin : α → Fin V.card := fun x =>
    if hx : x ∈ V then eV ⟨x, hx⟩ else eV ⟨x₀, hx₀V⟩
  let F' : Finset (Finset (Fin V.card)) := F.image (Finset.image toFin)
  have hunif' : ∀ e' ∈ F', e'.card = n := fun e' he' => by
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp he'
    have hinj : Set.InjOn toFin (e : Set α) := fun x hx y hy hxy => by
      have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e, heF, hx⟩
      have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨e, heF, hy⟩
      simp only [toFin, hxV, hyV, ↓reduceDIte] at hxy
      exact congr_arg Subtype.val (eV.injective hxy)
    rw [Finset.card_image_of_injOn hinj]
    exact hunif e heF
  have hcard' : (F'.card : ℝ) ≤
      (12 * (r : ℝ) ^ 2)⁻¹ * ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) *
        (r : ℝ) ^ n :=
    le_trans (by exact_mod_cast (Finset.card_image_le : F'.card ≤ F.card)) hcard
  obtain ⟨c, hc⟩ := hypergraphColorable_of_ck_global_fin hr hn hunif' hcard'
  refine ⟨c ∘ toFin, fun e he => ?_⟩
  obtain ⟨u, hu, w, hw, huw⟩ := hc (e.image toFin) (Finset.mem_image_of_mem _ he)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨x, hx, y, hy, huw⟩

/-- **Cherkashin–Kozik (2015) Theorem 2 lower bound on `m(n, r)`:**
for all `r ≥ 2` and `n ≥ 37`,
$$(12 r^2)^{-1} \left(\frac{n}{\ln n}\right)^{\frac{r - 1}{r}} r^n < m(n, r).$$ -/
theorem cherkashin_kozik_rColor_lower {n r : ℕ} (hr : 2 ≤ r) (hn : 37 ≤ n) :
    (12 * (r : ℝ) ^ 2)⁻¹ * ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n <
      (propertyBNumberR n r : ℝ) := by
  by_contra hle
  push Not at hle
  have hmem : propertyBNumberR n r ∈ counterexampleSizesR n r :=
    Nat.sInf_mem (counterexampleSizesR_nonempty (by omega) (by omega))
  obtain ⟨v, H, hunif, hcard, hno⟩ := hmem
  exact hno (hypergraphColorable_of_ck_global hr hn hunif (hcard ▸ hle))

/-- **Cherkashin–Kozik (2015) Theorem 2 (asymptotic form):**
for every fixed `r ≥ 2`,
$$m(n, r) = \Omega\!\left(\left(\frac{n}{\ln n}\right)^{\frac{r - 1}{r}} r^n\right).$$ -/
theorem cherkashin_kozik_rColor_isBigO {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n)
      =O[atTop] (fun n : ℕ => (propertyBNumberR n r : ℝ)) := by
  refine IsBigO.of_bound (12 * (r : ℝ) ^ 2) ?_
  refine eventually_atTop.mpr ⟨37, fun n hn => ?_⟩
  have hlt := cherkashin_kozik_rColor_lower hr hn
  obtain ⟨-, -, -, hlog1⟩ := ck_param_bounds hn
  have hpos_lhs : 0 ≤ ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n := by
    have : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
    positivity
  have hpos_rhs : 0 ≤ (propertyBNumberR n r : ℝ) := by positivity
  rw [Real.norm_of_nonneg hpos_lhs, Real.norm_of_nonneg hpos_rhs]
  have h12_pos : (0 : ℝ) < 12 * (r : ℝ) ^ 2 := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    positivity
  have hmul := mul_lt_mul_of_pos_left hlt h12_pos
  have hcancel : (12 * (r : ℝ) ^ 2) *
      ((12 * (r : ℝ) ^ 2)⁻¹ * ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) *
        (r : ℝ) ^ n) =
      ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n := by
    field_simp [ne_of_gt h12_pos]
  linarith

/-- Direct corollary for `formal-conjectures`'s `Hypergraph.minChromaticEdges n (r + 1)`:
for every fixed `r ≥ 2`,
$$\text{minChromaticEdges}(n, r + 1) = \Omega\!\left(\left(\frac{n}{\ln n}\right)^{\frac{r - 1}{r}} r^n\right).$$ -/
theorem cherkashin_kozik_minChromaticEdges_isBigO {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n)
      =O[atTop] (fun n : ℕ => ((Hypergraph.minChromaticEdges n (r + 1)).toNat : ℝ)) := by
  have h := cherkashin_kozik_rColor_isBigO hr
  refine h.congr' EventuallyEq.rfl ?_
  refine eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
  dsimp only
  rw [minChromaticEdges_succ_eq_propertyBNumberR hn (by omega), ENat.toNat_natCast]

/-! ### Cherkashin–Kozik (2015) Theorem 3: Local $r$-Colourability via Asymmetric LLL -/

/-- Auxiliary walk-counting lemma: if every edge of `F` intersects at most `D` edges of `F`
(including itself), then for any fixed edge `a ∈ F`, there are at most `D ^ k` sequences
`w : Fin k → Finset (Fin v)` in `F` where `w 0` meets `a` and each `w (i + 1)` meets `w i`. -/
private theorem card_adjacent_walks_le {v D : ℕ} {F : Finset (Finset (Fin v))}
    (hdeg : ∀ e ∈ F, (F.filter fun e' => ¬ Disjoint e e').card ≤ D) :
    ∀ (k : ℕ) (a : Finset (Fin v)), a ∈ F →
      ((Finset.univ.image fun g : Fin k → ↥F => (fun i => (g i).1)).filter fun w =>
        (∀ hk : 0 < k, ¬ Disjoint a (w ⟨0, hk⟩)) ∧
        (∀ i : Fin (k - 1), ¬ Disjoint (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))).card ≤
        D ^ k := by
  classical
  intro k
  induction k with
  | zero =>
      intro a _
      refine le_trans (Finset.card_filter_le _ _) ?_
      have hle : (Finset.univ.image fun g : Fin 0 → ↥F => (fun i => (g i).1)).card ≤
          (Finset.univ : Finset (Fin 0 → ↥F)).card := Finset.card_image_le
      calc (Finset.univ.image fun g : Fin 0 → ↥F => (fun i => (g i).1)).card
          ≤ (Finset.univ : Finset (Fin 0 → ↥F)).card := hle
        _ = D ^ 0 := by simp
  | succ m ih =>
      intro a haF
      set W : Finset (Fin (m + 1) → Finset (Fin v)) :=
        (Finset.univ.image fun g : Fin (m + 1) → ↥F => (fun i => (g i).1)).filter fun w =>
          (∀ hk : 0 < m + 1, ¬ Disjoint a (w ⟨0, hk⟩)) ∧
          (∀ i : Fin ((m + 1) - 1), ¬ Disjoint (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))
      set N : Finset (Finset (Fin v)) := F.filter fun e' => ¬ Disjoint a e'
      let fiber (b : Finset (Fin v)) : Finset (Fin (m + 1) → Finset (Fin v)) :=
        W.filter fun w => w ⟨0, Nat.succ_pos m⟩ = b
      have hW_sub : W ⊆ N.biUnion fiber := by
        intro w hw
        obtain ⟨hw_img, hw0, -⟩ := Finset.mem_filter.mp hw
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hw_img
        refine Finset.mem_biUnion.mpr ⟨(g ⟨0, Nat.succ_pos m⟩).1,
          Finset.mem_filter.mpr ⟨(g ⟨0, Nat.succ_pos m⟩).2, hw0 (Nat.succ_pos m)⟩,
          Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
      have hfiber_le : ∀ b ∈ N, (fiber b).card ≤ D ^ m := by
        intro b hbN
        have hbF : b ∈ F := (Finset.mem_filter.mp hbN).1
        let tail : (Fin (m + 1) → Finset (Fin v)) → (Fin m → Finset (Fin v)) :=
          fun w i => w ⟨i.1 + 1, by omega⟩
        set Wm : Finset (Fin m → Finset (Fin v)) :=
          (Finset.univ.image fun g : Fin m → ↥F => (fun i => (g i).1)).filter fun w =>
            (∀ hk : 0 < m, ¬ Disjoint b (w ⟨0, hk⟩)) ∧
            (∀ i : Fin (m - 1), ¬ Disjoint (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))
        have hmaps : Set.MapsTo tail (fiber b : Set (Fin (m + 1) → Finset (Fin v)))
            (Wm : Set (Fin m → Finset (Fin v))) := by
          intro w hw
          obtain ⟨hwW, hw0eq⟩ := Finset.mem_filter.mp hw
          obtain ⟨hw_img, -, hwstep⟩ := Finset.mem_filter.mp hwW
          obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hw_img
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i => g ⟨i.1 + 1, by omega⟩,
            Finset.mem_univ _, rfl⟩, ⟨fun hm => ?_, fun i => ?_⟩⟩
          · have hs0 := hwstep ⟨0, by omega⟩
            dsimp only at hw0eq
            have h0eq : (g 0).1 = b := hw0eq
            simpa [tail, h0eq] using hs0
          · have hsi := hwstep ⟨i.1 + 1, by omega⟩
            simpa [tail] using hsi
        have hinj : Set.InjOn tail (fiber b : Set (Fin (m + 1) → Finset (Fin v))) := by
          intro w₁ hw₁ w₂ hw₂ hEq
          have h0₁ := (Finset.mem_filter.mp hw₁).2
          have h0₂ := (Finset.mem_filter.mp hw₂).2
          funext i
          cases i using Fin.cases with
          | zero => exact h0₁.trans h0₂.symm
          | succ j => exact congr_fun hEq j
        exact le_trans (Finset.card_le_card_of_injOn tail hmaps hinj) (ih b hbF)
      calc W.card
          ≤ (N.biUnion fiber).card := Finset.card_le_card hW_sub
        _ ≤ ∑ b ∈ N, (fiber b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ N, D ^ m := Finset.sum_le_sum hfiber_le
        _ = N.card * D ^ m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ D * D ^ m := Nat.mul_le_mul_right _ (hdeg a haF)
        _ = D ^ (m + 1) := by rw [pow_succ, mul_comm]

section
open scoped Classical

/-- Counting `r`-chains intersecting a fixed edge `e₀ ∈ F`: at most `r * D ^ r`. -/
private theorem card_chains_intersecting_edge_le {v r D : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset (Fin v))}
    (hdeg : ∀ e ∈ F, (F.filter fun e' => ¬ Disjoint e e').card ≤ D)
    {e₀ : Finset (Fin v)} (he₀ : e₀ ∈ F) :
    let allChains : Finset (Fin r → Finset (Fin v)) :=
      (Finset.univ.image fun g : Fin r → ↥F => (fun i => (g i).1)).filter (IsRChain F)
    (allChains.filter fun s => ¬ Disjoint e₀ (chainSupport s)).card ≤ r * D ^ r := by
  set allChains : Finset (Fin r → Finset (Fin v)) :=
    (Finset.univ.image fun g : Fin r → ↥F => (fun i => (g i).1)).filter (IsRChain F)
  let hitAt (j : Fin r) : Finset (Fin r → Finset (Fin v)) :=
    allChains.filter fun s => ¬ Disjoint e₀ (s j)
  have hsub : (allChains.filter fun s => ¬ Disjoint e₀ (chainSupport s)) ⊆
      Finset.univ.biUnion hitAt := by
    intro s hs
    obtain ⟨hsC, hnd⟩ := Finset.mem_filter.mp hs
    obtain ⟨u, hue₀, huU⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨j, -, huj⟩ := Finset.mem_biUnion.mp huU
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨hsC, Finset.not_disjoint_iff.mpr ⟨u, hue₀, huj⟩⟩⟩
  have hhit_le : ∀ j : Fin r, (hitAt j).card ≤ D ^ r := by
    intro j
    set N : Finset (Finset (Fin v)) := F.filter fun e' => ¬ Disjoint e₀ e'
    let fiber (b : Finset (Fin v)) : Finset (Fin r → Finset (Fin v)) :=
      (hitAt j).filter fun s => s j = b
    have hhit_sub : hitAt j ⊆ N.biUnion fiber := by
      intro s hs
      obtain ⟨hsC, hnd⟩ := Finset.mem_filter.mp hs
      have hsF : s j ∈ F := (Finset.mem_filter.mp hsC).2.1 j
      exact Finset.mem_biUnion.mpr ⟨s j, Finset.mem_filter.mpr ⟨hsF, hnd⟩,
        Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
    have hfib_le : ∀ b ∈ N, (fiber b).card ≤ D ^ (r - 1) := by
      intro b hbN
      have hbF : b ∈ F := (Finset.mem_filter.mp hbN).1
      set WLeft : Finset (Fin j.1 → Finset (Fin v)) :=
        (Finset.univ.image fun g : Fin j.1 → ↥F => (fun i => (g i).1)).filter fun w =>
          (∀ hk : 0 < j.1, ¬ Disjoint b (w ⟨0, hk⟩)) ∧
          (∀ i : Fin (j.1 - 1), ¬ Disjoint (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))
      set WRight : Finset (Fin (r - 1 - j.1) → Finset (Fin v)) :=
        (Finset.univ.image fun g : Fin (r - 1 - j.1) → ↥F => (fun i => (g i).1)).filter fun w =>
          (∀ hk : 0 < r - 1 - j.1, ¬ Disjoint b (w ⟨0, hk⟩)) ∧
          (∀ i : Fin ((r - 1 - j.1) - 1), ¬ Disjoint (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩))
      let split : (Fin r → Finset (Fin v)) →
          (Fin j.1 → Finset (Fin v)) × (Fin (r - 1 - j.1) → Finset (Fin v)) :=
        fun s => (fun i => s ⟨j.1 - 1 - i.1, by omega⟩, fun i => s ⟨j.1 + 1 + i.1, by omega⟩)
      have hmaps : Set.MapsTo split (fiber b : Set (Fin r → Finset (Fin v)))
          ((WLeft ×ˢ WRight : Finset _) : Set _) := by
        intro s hs
        obtain ⟨hsH, hsb⟩ := Finset.mem_filter.mp hs
        have hsR : IsRChain F s := (Finset.mem_filter.mp (Finset.mem_filter.mp hsH).1).2
        have hadj : ∀ k : ℕ, (hk : k + 1 < r) → ¬ Disjoint (s ⟨k, by omega⟩) (s ⟨k + 1, hk⟩) := by
          intro k hk
          have h1 := hsR.2.1 ⟨k, by omega⟩
          dsimp only at h1
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (s ⟨k, by omega⟩ ∩ s ⟨k + 1, hk⟩).card)
          exact Finset.not_disjoint_iff.mpr ⟨u, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩
        rw [Finset.mem_coe]
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨fun i => ⟨s ⟨j.1 - 1 - i.1, by omega⟩, hsR.1 _⟩, Finset.mem_univ _, rfl⟩,
            ⟨fun hpos => ?_, fun i => ?_⟩⟩
          · have ha := hadj (j.1 - 1) (by omega)
            have hidx1 : (⟨j.1 - 1 + 1, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
            rw [hidx1, hsb] at ha
            exact fun hd => ha hd.symm
          · have ha := hadj (j.1 - 1 - (i.1 + 1)) (by omega)
            have hidx1 : (⟨j.1 - 1 - (i.1 + 1) + 1, by omega⟩ : Fin r) = ⟨j.1 - 1 - i.1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx1] at ha
            exact fun hd => ha hd.symm
        · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨fun i => ⟨s ⟨j.1 + 1 + i.1, by omega⟩, hsR.1 _⟩, Finset.mem_univ _, rfl⟩,
            ⟨fun hpos => ?_, fun i => ?_⟩⟩
          · have ha := hadj j.1 (by omega)
            have hidx0 : (⟨j.1, by omega⟩ : Fin r) = j := rfl
            rw [hidx0, hsb] at ha
            exact ha
          · have ha := hadj (j.1 + 1 + i.1) (by omega)
            have hidx1 : (⟨j.1 + 1 + i.1 + 1, by omega⟩ : Fin r) = ⟨j.1 + 1 + (i.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx1] at ha
            exact ha
      have hinj : Set.InjOn split (fiber b : Set (Fin r → Finset (Fin v))) := by
        intro s₁ hs₁ s₂ hs₂ hEq
        have h1 := (Finset.mem_filter.mp hs₁).2
        have h2 := (Finset.mem_filter.mp hs₂).2
        funext i
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · have hL := congr_fun (congr_arg Prod.fst hEq) ⟨j.1 - 1 - i.1, by omega⟩
          have hidx : (⟨j.1 - 1 - (j.1 - 1 - i.1), by omega⟩ : Fin r) = i :=
            Fin.ext (by dsimp only; omega)
          simpa [split, hidx] using hL
        · have hi : i = j := Fin.ext heq
          rw [hi, h1, h2]
        · have hR := congr_fun (congr_arg Prod.snd hEq) ⟨i.1 - (j.1 + 1), by omega⟩
          have hidx : (⟨j.1 + 1 + (i.1 - (j.1 + 1)), by omega⟩ : Fin r) = i :=
            Fin.ext (by dsimp only; omega)
          simpa [split, hidx] using hR
      calc (fiber b).card
          ≤ (WLeft ×ˢ WRight).card := Finset.card_le_card_of_injOn split hmaps hinj
        _ = WLeft.card * WRight.card := Finset.card_product _ _
        _ ≤ D ^ j.1 * D ^ (r - 1 - j.1) :=
              Nat.mul_le_mul (card_adjacent_walks_le hdeg j.1 b hbF)
                (card_adjacent_walks_le hdeg (r - 1 - j.1) b hbF)
        _ = D ^ (r - 1) := by rw [← pow_add]; congr 1; omega
    calc (hitAt j).card
        ≤ (N.biUnion fiber).card := Finset.card_le_card hhit_sub
      _ ≤ ∑ b ∈ N, (fiber b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ N, D ^ (r - 1) := Finset.sum_le_sum hfib_le
      _ = N.card * D ^ (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D * D ^ (r - 1) := Nat.mul_le_mul_right _ (hdeg e₀ he₀)
      _ = D ^ r := by
            have : r = (r - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ, mul_comm]
  calc (allChains.filter fun s => ¬ Disjoint e₀ (chainSupport s)).card
      ≤ (Finset.univ.biUnion hitAt).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin r, (hitAt j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin r, D ^ r := Finset.sum_le_sum fun j _ => hhit_le j
    _ = r * D ^ r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end

/-- Elementary lower bound `t / 2 ≤ 1 - Real.exp (-t)` for `0 ≤ t ≤ 1`. -/
private theorem half_mul_le_one_sub_exp_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  have h1 : 1 + t ≤ Real.exp t := by
    have := Real.add_one_le_exp t; linarith
  have hinv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h2 : t / 2 ≤ 1 - (1 + t)⁻¹ := by
    have hpos : 0 < 1 + t := by linarith
    have hEq : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
    rw [hEq, div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  linarith

/-- `Fin v` core of Cherkashin–Kozik Theorem 3 (Local `r`-colourability via Asymmetric LLL). -/
private theorem hypergraphColorable_of_ck_local_fin {v n r d : ℕ} (hr : 2 ≤ r) (hn : 37 ≤ n)
    {F : Finset (Finset (Fin v))} (hunif : ∀ e ∈ F, e.card = n)
    (hdeg : ∀ e ∈ F, ((F.erase e).filter fun e' => ¬ Disjoint e e').card ≤ d)
    (hcond : ((d : ℝ) + 1) ≤
      (24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ *
        ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n) :
    F.HypergraphColorable r := by
  classical
  set D : ℕ := d + 1
  have hD_pos : 1 ≤ D := Nat.succ_pos d
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hDR_eq : (D : ℝ) = (d : ℝ) + 1 := by simp [D]
  have hD_bound : (D : ℝ) ≤
      (24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ *
        ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n := by
    rwa [hDR_eq]
  have hdeg_incl : ∀ e ∈ F, (F.filter fun e' => ¬ Disjoint e e').card ≤ D := by
    intro e he
    have hsub : (F.filter fun e' => ¬ Disjoint e e') ⊆
        insert e ((F.erase e).filter fun e' => ¬ Disjoint e e') := by
      intro e' he'
      by_cases hee' : e' = e
      · subst hee'; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hee', (Finset.mem_filter.mp he').1⟩,
           (Finset.mem_filter.mp he').2⟩)
    calc (F.filter fun e' => ¬ Disjoint e e').card
        ≤ (insert e ((F.erase e).filter fun e' => ¬ Disjoint e e')).card := Finset.card_le_card hsub
      _ ≤ ((F.erase e).filter fun e' => ¬ Disjoint e e').card + 1 := Finset.card_insert_le _ _
      _ ≤ D := by have := hdeg e he; omega
  obtain ⟨hp0, hp1, h1p_pow, hlog_ge1⟩ := ck_param_bounds hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set p : ℝ := 3 * Real.log (n : ℝ) / (n : ℝ)
  set K : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ))
  obtain ⟨hKr, hKn⟩ := ck_K_props hr hn
  obtain ⟨M, L, hM1, hshort, hchain⟩ :=
    exists_discretization_short_chain hr (by omega) hp0 hp1 hunif
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  -- Build the combined index set `I = F ⊕ allChains`.
  let allChains : Finset (Fin r → Finset (Fin v)) :=
    (Finset.univ.image fun g : Fin r → ↥F => (fun i => (g i).1)).filter (IsRChain F)
  have hallChains_mem : ∀ s : Fin r → Finset (Fin v), IsRChain F s → s ∈ allChains := fun s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i => ⟨s i, hs.1 i⟩, Finset.mem_univ _, rfl⟩, hs⟩
  let ι := Finset (Fin v) ⊕ (Fin r → Finset (Fin v))
  let I : Finset ι :=
    F.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ allChains.map ⟨Sum.inr, Sum.inr_injective⟩
  let A : ι → Finset (Fin v → Fin M) := fun idx =>
    match idx with
    | Sum.inl f => shortEvent (M := M) L f
    | Sum.inr s => chainEvent (M := M) L s
  let supp : ι → Finset (Fin v) := fun idx =>
    match idx with
    | Sum.inl f => f
    | Sum.inr s => chainSupport s
  let Γ : ι → Finset ι := fun idx =>
    (I.erase idx).filter fun idx' => ¬ Disjoint (supp idx) (supp idx')
  -- Asymmetric LLL weights `x = 1 - exp(-1 / (2 D))` and `y = 1 - exp(-1 / (2 r D^r))`.
  set t₁ : ℝ := 1 / (2 * (D : ℝ))
  set t₂ : ℝ := 1 / (2 * (r : ℝ) * (D : ℝ) ^ r)
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₁_le1 : t₁ ≤ 1 := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    simp only [t₁]; rw [div_le_one (by positivity)]; linarith
  have ht₂_pos : 0 < t₂ := by positivity
  have ht₂_le1 : t₂ ≤ 1 := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hD_pos)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    simp only [t₂]; rw [div_le_one (by positivity)]; nlinarith
  set x : ℝ := 1 - Real.exp (-t₁)
  set y : ℝ := 1 - Real.exp (-t₂)
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hx1 : x < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hy1 : y < 1 := sub_lt_self 1 (Real.exp_pos _)
  have h1x : 1 - x = Real.exp (-t₁) := by simp [x]
  have h1y : 1 - y = Real.exp (-t₂) := by simp [y]
  have hx_ge : t₁ / 2 ≤ x := half_mul_le_one_sub_exp_neg (le_of_lt ht₁_pos) ht₁_le1
  have hy_ge : t₂ / 2 ≤ y := half_mul_le_one_sub_exp_neg (le_of_lt ht₂_pos) ht₂_le1
  let w : ι → ℝ := fun idx => match idx with | Sum.inl _ => x | Sum.inr _ => y
  -- Neighborhood cardinality bounds in `Γ idx`.
  have hΓ_prod_ge : ∀ idx ∈ I, ∀ aE aC : ℕ,
      (F.filter fun e => ¬ Disjoint (supp idx) e).card ≤ aE →
      (allChains.filter fun s => ¬ Disjoint (supp idx) (chainSupport s)).card ≤ aC →
      (1 - x) ^ aE * (1 - y) ^ aC ≤ ∏ j ∈ Γ idx, (1 - w j) := by
    intro idx _ aE aC hE hC
    let ΓE : Finset ι := (Γ idx).filter fun j => j.isLeft = true
    let ΓC : Finset ι := (Γ idx).filter fun j => j.isRight = true
    have hdisj : Disjoint ΓE ΓC := by
      rw [Finset.disjoint_filter]
      intro j _ hL hR
      cases j <;> simp at hL hR
    have hunion : ΓE ∪ ΓC = Γ idx := by
      ext j
      simp only [ΓE, ΓC, Finset.mem_union, Finset.mem_filter]
      cases j <;> simp
    have hΓE_le : ΓE.card ≤ aE := by
      have hsub : ΓE ⊆ (F.filter fun e => ¬ Disjoint (supp idx) e).map
          ⟨Sum.inl, Sum.inl_injective⟩ := by
        intro j hj
        obtain ⟨hjΓ, hjL⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjEr, hnd⟩ := Finset.mem_filter.mp hjΓ
        have hjI : j ∈ I := Finset.mem_of_mem_erase hjEr
        cases j with
        | inl e =>
            have heF : e ∈ F := by
              rcases Finset.mem_union.mp hjI with h1 | h2
              · simpa using h1
              · simp at h2
            exact Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hnd⟩, rfl⟩
        | inr _ => simp at hjL
      calc ΓE.card
          ≤ ((F.filter fun e => ¬ Disjoint (supp idx) e).map ⟨Sum.inl, Sum.inl_injective⟩).card :=
              Finset.card_le_card hsub
        _ = (F.filter fun e => ¬ Disjoint (supp idx) e).card := Finset.card_map _
        _ ≤ aE := hE
    have hΓC_le : ΓC.card ≤ aC := by
      have hsub : ΓC ⊆ (allChains.filter fun s => ¬ Disjoint (supp idx) (chainSupport s)).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro j hj
        obtain ⟨hjΓ, hjR⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjEr, hnd⟩ := Finset.mem_filter.mp hjΓ
        have hjI : j ∈ I := Finset.mem_of_mem_erase hjEr
        cases j with
        | inl _ => simp at hjR
        | inr s =>
            have hsC : s ∈ allChains := by
              rcases Finset.mem_union.mp hjI with h1 | h2
              · simp at h1
              · simpa using h2
            exact Finset.mem_map.mpr ⟨s, Finset.mem_filter.mpr ⟨hsC, hnd⟩, rfl⟩
      calc ΓC.card
          ≤ ((allChains.filter fun s => ¬ Disjoint (supp idx) (chainSupport s)).map
              ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_le_card hsub
        _ = (allChains.filter fun s => ¬ Disjoint (supp idx) (chainSupport s)).card :=
              Finset.card_map _
        _ ≤ aC := hC
    rw [← hunion, Finset.prod_union hdisj]
    have hprodE : ∏ j ∈ ΓE, (1 - w j) = (1 - x) ^ ΓE.card := by
      have hcongr : ∏ j ∈ ΓE, (1 - w j) = ∏ _j ∈ ΓE, (1 - x) :=
        Finset.prod_congr rfl fun j hj => by
          have hL := (Finset.mem_filter.mp hj).2
          cases j <;> simp [w] at hL ⊢
      rw [hcongr, Finset.prod_const]
    have hprodC : ∏ j ∈ ΓC, (1 - w j) = (1 - y) ^ ΓC.card := by
      have hcongr : ∏ j ∈ ΓC, (1 - w j) = ∏ _j ∈ ΓC, (1 - y) :=
        Finset.prod_congr rfl fun j hj => by
          have hR := (Finset.mem_filter.mp hj).2
          cases j <;> simp [w] at hR ⊢
      rw [hcongr, Finset.prod_const]
    rw [hprodE, hprodC]
    have hp1 : (1 - x) ^ aE ≤ (1 - x) ^ ΓE.card :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hΓE_le
    have hp2 : (1 - y) ^ aC ≤ (1 - y) ^ ΓC.card :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hΓC_le
    exact mul_le_mul hp1 hp2 (pow_nonneg (by linarith) aC) (pow_nonneg (by linarith) ΓE.card)
  -- Check the two asymmetric LLL inequalities!
  have hLLL_bound : ∀ idx ∈ I,
      fprob (uniformProb (Fin v → Fin M)) (A idx) ≤ w idx * ∏ j ∈ Γ idx, (1 - w j) := by
    intro idx hidx
    cases idx with
    | inl f =>
        have hfF : f ∈ F := by
          rcases Finset.mem_union.mp hidx with h1 | h2
          · simpa using h1
          · simp at h2
        have hprod_ge := hΓ_prod_ge (Sum.inl f) hidx D (r * D ^ r) (hdeg_incl f hfF)
          (card_chains_intersecting_edge_le hr hdeg_incl hfF)
        have h1xD : (1 - x) ^ D = Real.exp (-(1 / 2 : ℝ)) := by
          rw [h1x, ← Real.exp_natCast_mul]
          congr 1; simp only [t₁]; field_simp [ne_of_gt hDR_pos]
        have h1yR : (1 - y) ^ (r * D ^ r) = Real.exp (-(1 / 2 : ℝ)) := by
          rw [h1y, ← Real.exp_natCast_mul]
          congr 1; simp only [t₂]; push_cast; field_simp [ne_of_gt hr_pos, ne_of_gt hDR_pos]
        have hrhs_ge : (4 * Real.exp 1 * (D : ℝ))⁻¹ ≤ x * ((1 - x) ^ D * (1 - y) ^ (r * D ^ r)) := by
          rw [h1xD, h1yR, ← Real.exp_add]
          have hadd : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
          rw [hadd, Real.exp_neg]
          have htx : (4 * (D : ℝ))⁻¹ = t₁ / 2 := by simp only [t₁]; ring
          calc (4 * Real.exp 1 * (D : ℝ))⁻¹
              = (t₁ / 2) * (Real.exp 1)⁻¹ := by
                  rw [← htx]; field_simp [ne_of_gt hDR_pos, ne_of_gt (Real.exp_pos 1)]
            _ ≤ x * (Real.exp 1)⁻¹ :=
                  mul_le_mul_of_nonneg_right hx_ge (by positivity)
        have hP1_le : (n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1) ≤ (4 * Real.exp 1 * (D : ℝ))⁻¹ := by
          have hrn : (r : ℝ) ^ n = (r : ℝ) * (r : ℝ) ^ (n - 1) := by
            have : n = 1 + (n - 1) := by omega
            conv_lhs => rw [this, pow_add, pow_one]
          have hD_le_n : (D : ℝ) ≤ (24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ * (n : ℝ) * (r : ℝ) ^ n := by
            calc (D : ℝ) ≤ (24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ * K * (r : ℝ) ^ n := hD_bound
              _ ≤ (24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ * (n : ℝ) * (r : ℝ) ^ n := by gcongr
          have hprod_le1 :
              ((n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1)) * (4 * Real.exp 1 * (D : ℝ)) ≤ 1 := by
            have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            calc ((n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1)) * (4 * Real.exp 1 * (D : ℝ))
                ≤ ((n : ℝ) * (((n : ℝ) ^ 2)⁻¹ / (r : ℝ) ^ (n - 1))) *
                    (4 * Real.exp 1 * ((24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ * (n : ℝ) * (r : ℝ) ^ n)) := by
                      rw [div_pow]; gcongr
              _ = (6 * (r : ℝ) ^ 2)⁻¹ := by
                    rw [hrn]
                    field_simp [ne_of_gt hr_pos, ne_of_gt hn_pos, ne_of_gt (Real.exp_pos 1)]
                    ring
              _ ≤ 1 := by
                    rw [inv_le_one_iff₀]; right; nlinarith
          have hden_pos : (0 : ℝ) < 4 * Real.exp 1 * (D : ℝ) := by positivity
          exact (le_div_iff₀ hden_pos).mpr hprod_le1 |> fun h => by rwa [one_div] at h
        calc fprob (uniformProb (Fin v → Fin M)) (A (Sum.inl f))
            ≤ (n : ℝ) * ((1 - p) / (r : ℝ)) ^ (n - 1) := hshort f hfF
          _ ≤ (4 * Real.exp 1 * (D : ℝ))⁻¹ := hP1_le
          _ ≤ x * ((1 - x) ^ D * (1 - y) ^ (r * D ^ r)) := hrhs_ge
          _ ≤ x * ∏ j ∈ Γ (Sum.inl f), (1 - w j) := mul_le_mul_of_nonneg_left hprod_ge hx0
    | inr s =>
        have hsC : s ∈ allChains := by
          rcases Finset.mem_union.mp hidx with h1 | h2
          · simp at h1
          · simpa using h2
        have hsR : IsRChain F s := (Finset.mem_filter.mp hsC).2
        have hE_s : (F.filter fun e => ¬ Disjoint (chainSupport s) e).card ≤ r * D := by
          have hsub : (F.filter fun e => ¬ Disjoint (chainSupport s) e) ⊆
              Finset.univ.biUnion fun i : Fin r => F.filter fun e => ¬ Disjoint (s i) e := by
            intro e he
            obtain ⟨heF, hnd⟩ := Finset.mem_filter.mp he
            obtain ⟨u, huU, hue⟩ := Finset.not_disjoint_iff.mp hnd
            obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp huU
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_filter.mpr ⟨heF, Finset.not_disjoint_iff.mpr ⟨u, hui, hue⟩⟩⟩
          calc (F.filter fun e => ¬ Disjoint (chainSupport s) e).card
              ≤ (Finset.univ.biUnion fun i : Fin r => F.filter fun e => ¬ Disjoint (s i) e).card :=
                  Finset.card_le_card hsub
            _ ≤ ∑ i : Fin r, (F.filter fun e => ¬ Disjoint (s i) e).card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin r, D := Finset.sum_le_sum fun i _ => hdeg_incl (s i) (hsR.1 i)
            _ = r * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hC_s : (allChains.filter fun s' => ¬ Disjoint (chainSupport s) (chainSupport s')).card ≤
            r ^ 2 * D ^ r := by
          have hsub : (allChains.filter fun s' => ¬ Disjoint (chainSupport s) (chainSupport s')) ⊆
              Finset.univ.biUnion fun i : Fin r =>
                allChains.filter fun s' => ¬ Disjoint (s i) (chainSupport s') := by
            intro s' hs'
            obtain ⟨hs'C, hnd⟩ := Finset.mem_filter.mp hs'
            obtain ⟨u, huU, huU'⟩ := Finset.not_disjoint_iff.mp hnd
            obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp huU
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_filter.mpr ⟨hs'C, Finset.not_disjoint_iff.mpr ⟨u, hui, huU'⟩⟩⟩
          calc (allChains.filter fun s' => ¬ Disjoint (chainSupport s) (chainSupport s')).card
              ≤ (Finset.univ.biUnion fun i : Fin r =>
                  allChains.filter fun s' => ¬ Disjoint (s i) (chainSupport s')).card :=
                  Finset.card_le_card hsub
            _ ≤ ∑ i : Fin r, (allChains.filter fun s' => ¬ Disjoint (s i) (chainSupport s')).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin r, (r * D ^ r) :=
                  Finset.sum_le_sum fun i _ =>
                    card_chains_intersecting_edge_le hr hdeg_incl (hsR.1 i)
            _ = r ^ 2 * D ^ r := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        have hprod_ge := hΓ_prod_ge (Sum.inr s) hidx (r * D) (r ^ 2 * D ^ r) hE_s hC_s
        have h1xrD : (1 - x) ^ (r * D) = Real.exp (-((r : ℝ) / 2)) := by
          rw [h1x, ← Real.exp_natCast_mul]
          congr 1; simp only [t₁]; push_cast; field_simp [ne_of_gt hDR_pos]
        have h1yr2D : (1 - y) ^ (r ^ 2 * D ^ r) = Real.exp (-((r : ℝ) / 2)) := by
          rw [h1y, ← Real.exp_natCast_mul]
          congr 1; simp only [t₂]; push_cast; field_simp [ne_of_gt hr_pos, ne_of_gt hDR_pos]
        have hrhs_ge : (4 * (r : ℝ) * (Real.exp 1) ^ r * (D : ℝ) ^ r)⁻¹ ≤
            y * ((1 - x) ^ (r * D) * (1 - y) ^ (r ^ 2 * D ^ r)) := by
          rw [h1xrD, h1yr2D, ← Real.exp_add]
          have hadd : -((r : ℝ) / 2) + -((r : ℝ) / 2) = -(r : ℝ) := by ring
          have hexp_r : Real.exp (-(r : ℝ)) = ((Real.exp 1) ^ r)⁻¹ := by
            rw [Real.exp_neg, ← Real.exp_natCast_mul, mul_one]
          rw [hadd, hexp_r]
          have hty : (4 * (r : ℝ) * (D : ℝ) ^ r)⁻¹ = t₂ / 2 := by simp only [t₂]; ring
          calc (4 * (r : ℝ) * (Real.exp 1) ^ r * (D : ℝ) ^ r)⁻¹
              = (t₂ / 2) * ((Real.exp 1) ^ r)⁻¹ := by
                  rw [← hty]
                  field_simp [ne_of_gt hr_pos, ne_of_gt hDR_pos, ne_of_gt (Real.exp_pos 1)]
            _ ≤ y * ((Real.exp 1) ^ r)⁻¹ := mul_le_mul_of_nonneg_right hy_ge (by positivity)
        have hP2_le : (2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2)) ≤
            (4 * (r : ℝ) * (Real.exp 1) ^ r * (D : ℝ) ^ r)⁻¹ := by
          have hDr : (D : ℝ) ^ r ≤
              ((24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹) ^ r * ((n : ℝ) / Real.log (n : ℝ)) ^ (r - 1) *
                (r : ℝ) ^ (r * n) := by
            have h1 := pow_le_pow_left₀ (by positivity) hD_bound r
            rw [mul_pow, mul_pow, hKr, ← pow_mul, mul_comm n r] at h1
            exact h1
          have hpow_r_cancel : (r : ℝ) ^ (r * n) / (r : ℝ) ^ (r * (n - 2)) = ((r : ℝ) ^ 2) ^ r := by
            have hmul : r * n = r * (n - 2) + 2 * r := by
              calc r * n = r * ((n - 2) + 2) := by rw [Nat.sub_add_cancel (by omega)]
                _ = r * (n - 2) + 2 * r := by ring
            rw [hmul, pow_add, mul_div_cancel_left₀ _ (by positivity), pow_mul]
          have hlog_cancel : ((n : ℝ) / Real.log (n : ℝ)) ^ (r - 1) * p ^ (r - 1) = (3 : ℝ) ^ (r - 1) := by
            rw [← mul_pow]
            congr 1; simp only [p]; field_simp [ne_of_gt hn_pos, ne_of_gt hlog_pos]
          have h4r_le : 4 * (r : ℝ) ≤ (4 * (r : ℝ)) ^ r := by
            have hge1 : (1 : ℝ) ≤ 4 * (r : ℝ) := by
              have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
              linarith
            simpa using pow_le_pow_right₀ hge1 (by omega : 1 ≤ r)
          have h23 : (2 : ℝ) ^ r * (3 : ℝ) ^ (r - 1) ≤ (6 : ℝ) ^ r := by
            have h3le : (3 : ℝ) ^ (r - 1) ≤ (3 : ℝ) ^ r :=
              pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
            calc (2 : ℝ) ^ r * (3 : ℝ) ^ (r - 1)
                ≤ (2 : ℝ) ^ r * (3 : ℝ) ^ r := by gcongr
              _ = (6 : ℝ) ^ r := by rw [← mul_pow]; norm_num
          have hprod_le1 :
              ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) *
                (4 * (r : ℝ) * (Real.exp 1) ^ r * (D : ℝ) ^ r) ≤ 1 := by
            calc ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) *
                  (4 * (r : ℝ) * (Real.exp 1) ^ r * (D : ℝ) ^ r)
                ≤ ((2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2))) *
                    (4 * (r : ℝ) * (Real.exp 1) ^ r *
                      (((24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹) ^ r *
                        ((n : ℝ) / Real.log (n : ℝ)) ^ (r - 1) * (r : ℝ) ^ (r * n))) := by gcongr
              _ = (4 * (r : ℝ)) * (Real.exp 1) ^ r * ((24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹) ^ r *
                    ((r : ℝ) ^ (r * n) / (r : ℝ) ^ (r * (n - 2))) *
                    ((2 : ℝ) ^ r * (((n : ℝ) / Real.log (n : ℝ)) ^ (r - 1) * p ^ (r - 1))) := by ring
              _ = (4 * (r : ℝ)) * (Real.exp 1) ^ r * ((24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹) ^ r *
                    ((r : ℝ) ^ 2) ^ r * ((2 : ℝ) ^ r * (3 : ℝ) ^ (r - 1)) := by
                      rw [hpow_r_cancel, hlog_cancel]
              _ ≤ (4 * (r : ℝ)) ^ r * (Real.exp 1) ^ r * ((24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹) ^ r *
                    ((r : ℝ) ^ 2) ^ r * (6 : ℝ) ^ r := by gcongr
              _ = (4 * (r : ℝ) * Real.exp 1 * (24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ * (r : ℝ) ^ 2 * 6) ^ r := by
                    rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
              _ = (1 : ℝ) ^ r := by
                    congr 1; field_simp [ne_of_gt hr_pos, ne_of_gt (Real.exp_pos 1)]; ring
              _ = 1 := one_pow r
          have hden_pos : (0 : ℝ) < 4 * (r : ℝ) * (Real.exp 1) ^ r * (D : ℝ) ^ r := by positivity
          exact (le_div_iff₀ hden_pos).mpr hprod_le1 |> fun h => by rwa [one_div] at h
        calc fprob (uniformProb (Fin v → Fin M)) (A (Sum.inr s))
            ≤ (2 : ℝ) ^ r * p ^ (r - 1) / (r : ℝ) ^ (r * (n - 2)) := hchain s hsR
          _ ≤ (4 * (r : ℝ) * (Real.exp 1) ^ r * (D : ℝ) ^ r)⁻¹ := hP2_le
          _ ≤ y * ((1 - x) ^ (r * D) * (1 - y) ^ (r ^ 2 * D ^ r)) := hrhs_ge
          _ ≤ y * ∏ j ∈ Γ (Sum.inr s), (1 - w j) := mul_le_mul_of_nonneg_left hprod_ge hy0
  -- Apply the product-space Asymmetric Lovász Local Lemma!
  obtain ⟨t, ht_good⟩ := lovasz_local_lemma_product_asymmetric (V := Fin v) (α := Fin M)
    (I := I) (A := A) (supp := supp) (Γ := Γ) (x := w)
    (fun idx _ => by cases idx <;> simpa [w] using (by first | exact hx0 | exact hy0))
    (fun idx _ => by cases idx <;> simpa [w] using (by first | exact hx1 | exact hy1))
    (fun idx _ => by
      cases idx with
      | inl f => exact dependsOnlyOn_shortEvent L f
      | inr s => exact dependsOnlyOn_chainEvent L s)
    (fun idx _ => (Finset.filter_subset _ _).trans (Finset.erase_subset idx I))
    (fun idx _ j hj hji hnd => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, hj⟩, hnd⟩)
    hLLL_bound
  refine ⟨greedyColorR F (by omega) t, ?_⟩
  by_contra hnot_proper
  obtain ⟨s, hsR, hsconf⟩ :=
    exists_conflicting_rChain_of_not_proper (by omega) (fun e he => by rw [hunif e he]; omega)
      t hnot_proper
  have hno_short : ∀ i : Fin r, ¬ IsShortEdge L t (s i) := fun i hsh => by
    have hmemI : Sum.inl (s i) ∈ I :=
      Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s i, hsR.1 i, rfl⟩)
    exact ht_good (Sum.inl (s i)) hmemI (mem_shortEvent.mpr hsh)
  have hs_chain : t ∈ chainEvent (M := M) L s := by
    refine mem_chainEvent.mpr ⟨fun i => ?_, hno_short⟩
    obtain ⟨x', hinter, hmax, hmin⟩ := hsconf i
    exact ⟨x', hinter, fun u hu => birthTime_le_of_lexRank_le (hmax u hu),
      fun w hw => birthTime_le_of_lexRank_le (hmin w hw)⟩
  have hmemI : Sum.inr s ∈ I :=
    Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s, hallChains_mem s hsR, rfl⟩)
  exact ht_good (Sum.inr s) hmemI hs_chain

/-- **Cherkashin–Kozik (2015) Theorem 3 (local $r$-colourability):**
for all `r ≥ 2`, `n ≥ 37`, and `d : ℕ`, if every edge of an `n`-uniform hypergraph `F`
intersects at most `d` other edges of `F` and
$$d + 1 \le \frac{1}{24 e r^3} \left(\frac{n}{\ln n}\right)^{\frac{r - 1}{r}} r^n,$$
then `F` is `r`-colourable. -/
theorem hypergraphColorable_of_ck_local {α : Type*} [DecidableEq α]
    {n r d : ℕ} (hr : 2 ≤ r) (hn : 37 ≤ n)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hdeg : ∀ e ∈ F, ((F.erase e).filter fun e' => ¬ Disjoint e e').card ≤ d)
    (hcond : ((d : ℝ) + 1) ≤
      (24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ *
        ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n) :
    F.HypergraphColorable r := by
  classical
  by_cases hFempty : F = ∅
  · subst hFempty
    exact ⟨fun _ => ⟨0, by omega⟩, by simp [Finset.IsProperHypergraphColoring]⟩
  have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
  let V : Finset α := F.biUnion id
  let eV : ↥V ≃ Fin V.card := Fintype.equivFinOfCardEq (Fintype.card_coe V)
  obtain ⟨e₀, he₀⟩ := hFne
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hunif e₀ he₀]; omega : 0 < e₀.card)
  have hx₀V : x₀ ∈ V := Finset.mem_biUnion.mpr ⟨e₀, he₀, hx₀⟩
  let toFin : α → Fin V.card := fun x =>
    if hx : x ∈ V then eV ⟨x, hx⟩ else eV ⟨x₀, hx₀V⟩
  let F' : Finset (Finset (Fin V.card)) := F.image (Finset.image toFin)
  have htoFin_inj : Set.InjOn toFin (V : Set α) := fun x hx y hy hxy => by
    rw [Finset.mem_coe] at hx hy
    simp only [toFin, hx, hy, ↓reduceDIte] at hxy
    exact congr_arg Subtype.val (eV.injective hxy)
  have hunif' : ∀ e' ∈ F', e'.card = n := fun e' he' => by
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp he'
    have heV : (e : Set α) ⊆ V := fun x hx => Finset.mem_biUnion.mpr ⟨e, heF, hx⟩
    rw [Finset.card_image_of_injOn (htoFin_inj.mono heV)]
    exact hunif e heF
  have hdeg' : ∀ e' ∈ F', ((F'.erase e').filter fun e'' => ¬ Disjoint e' e'').card ≤ d := by
    intro e' he'
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp he'
    have hsub : ((F'.erase (e.image toFin)).filter fun e'' => ¬ Disjoint (e.image toFin) e'') ⊆
        ((F.erase e).filter fun e₁ => ¬ Disjoint e e₁).image (Finset.image toFin) := by
      intro e'' he''
      obtain ⟨he''_er, hnd⟩ := Finset.mem_filter.mp he''
      obtain ⟨hne, he''F'⟩ := Finset.mem_erase.mp he''_er
      obtain ⟨e₁, he₁F, rfl⟩ := Finset.mem_image.mp he''F'
      have hne1 : e₁ ≠ e := fun h => hne (h ▸ rfl)
      obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨x, hxe, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨y, hye₁, hxy⟩ := Finset.mem_image.mp hu2
      have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e, heF, hxe⟩
      have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨e₁, he₁F, hye₁⟩
      have hxy' : y = x := htoFin_inj hyV hxV hxy
      exact Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hne1, he₁F⟩,
         Finset.not_disjoint_iff.mpr ⟨x, hxe, hxy' ▸ hye₁⟩⟩, rfl⟩
    calc ((F'.erase (e.image toFin)).filter fun e'' => ¬ Disjoint (e.image toFin) e'').card
        ≤ (((F.erase e).filter fun e₁ => ¬ Disjoint e e₁).image (Finset.image toFin)).card :=
            Finset.card_le_card hsub
      _ ≤ ((F.erase e).filter fun e₁ => ¬ Disjoint e e₁).card := Finset.card_image_le
      _ ≤ d := hdeg e heF
  obtain ⟨c, hc⟩ := hypergraphColorable_of_ck_local_fin hr hn hunif' hdeg' hcond
  refine ⟨c ∘ toFin, fun e he => ?_⟩
  obtain ⟨u, hu, w, hw, huw⟩ := hc (e.image toFin) (Finset.mem_image_of_mem _ he)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨x, hx, y, hy, huw⟩

/-- **Local Radhakrishnan–Srinivasan / Cherkashin–Kozik theorem (`r = 2`, Property B):**
for all `n ≥ 37` and `d : ℕ`, if every edge of an `n`-uniform hypergraph `F` intersects at most
`d` other edges and `d + 1 ≤ (192 · e)⁻¹ · √(n / ln n) · 2 ^ n`, then `F` has Property B. -/
theorem hasPropertyB_of_ck_local {α : Type*} [DecidableEq α]
    {n d : ℕ} (hn : 37 ≤ n)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hdeg : ∀ e ∈ F, ((F.erase e).filter fun e' => ¬ Disjoint e e').card ≤ d)
    (hcond : ((d : ℝ) + 1) ≤
      (192 * Real.exp 1)⁻¹ * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * (2 : ℝ) ^ n) :
    F.HasPropertyB := by
  refine (Finset.hypergraphColorable_two_iff F).mp ?_
  refine hypergraphColorable_of_ck_local (r := 2) (by decide) hn hunif hdeg ?_
  have hsqrt : ((n : ℝ) / Real.log (n : ℝ)) ^ (((2 : ℝ) - 1) / (2 : ℝ)) =
      Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hconst : (24 * Real.exp 1 * (2 : ℝ) ^ 3)⁻¹ = (192 * Real.exp 1)⁻¹ := by
    congr 1; ring
  simpa [hsqrt, hconst] using hcond

/-- Local edge-degree threshold `D(n, r)` of Cherkashin–Kozik (2015): the smallest `d` such that
there exists a finite `n`-uniform non-`r`-colourable hypergraph in which every edge intersects at
most `d` other edges. -/
def localCounterexampleDegrees (n r : ℕ) : Set ℕ :=
  {d : ℕ | ∃ (v : ℕ) (H : Finset (Finset (Fin v))),
    H.IsUniform n ∧ ¬ H.HypergraphColorable r ∧
    ∀ e ∈ H, ((H.erase e).filter fun e' => ¬ Disjoint e e').card ≤ d}

/-- `D(n, r)`: minimum maximum edge-intersection degree of a non-`r`-colourable `n`-uniform
hypergraph (so every `n`-uniform hypergraph with edge degrees `< D(n, r)` is `r`-colourable). -/
noncomputable def localColorabilityNumber (n r : ℕ) : ℕ :=
  sInf (localCounterexampleDegrees n r)

theorem localCounterexampleDegrees_nonempty {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (localCounterexampleDegrees n r).Nonempty := by
  let H := (Finset.univ : Finset (Fin (r * (n - 1) + 1))).powersetCard n
  refine ⟨H.card, r * (n - 1) + 1, H, fun e he => (Finset.mem_powersetCard.mp he).2,
    not_hypergraphColorable_complete hn hr, fun e _ => ?_⟩
  exact le_trans (Finset.card_filter_le _ _) (Finset.card_erase_le)

/-- **Cherkashin–Kozik (2015) Theorem 3 (asymptotic form):**
for every fixed `r ≥ 2`,
$$D(n, r) = \Omega\!\left(\left(\frac{n}{\ln n}\right)^{\frac{r - 1}{r}} r^n\right).$$ -/
theorem cherkashin_kozik_local_isBigO {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n)
      =O[atTop] (fun n : ℕ => (localColorabilityNumber n r : ℝ)) := by
  -- For `n ≥ 37`, `D(n, r) + 1 > (24 * e * r^3)⁻¹ * K * r^n`; since `D(n, r) ≥ 1`, `2 * D(n, r) ≥ D(n, r) + 1`.
  refine IsBigO.of_bound (48 * Real.exp 1 * (r : ℝ) ^ 3) ?_
  refine eventually_atTop.mpr ⟨37, fun n hn => ?_⟩
  have hmem : localColorabilityNumber n r ∈ localCounterexampleDegrees n r :=
    Nat.sInf_mem (localCounterexampleDegrees_nonempty (by omega) (by omega))
  obtain ⟨v, H, hunif, hno, hdeg⟩ := hmem
  have hgt : (24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ *
      ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n <
      (localColorabilityNumber n r : ℝ) + 1 := by
    by_contra hle
    push Not at hle
    exact hno (hypergraphColorable_of_ck_local hr hn hunif hdeg hle)
  have hD_pos : 1 ≤ localColorabilityNumber n r := by
    by_contra h0
    have hD0 : localColorabilityNumber n r = 0 := by omega
    rw [hD0] at hdeg
    have hlll := hypergraphColorable_of_edge_inter_le_exp (by omega : 1 ≤ n) (by omega : 1 ≤ r)
      hunif hdeg (by
        simp only [Nat.cast_zero, zero_add, mul_one]
        have h1 := Real.exp_one_lt_d9
        have h2 : (2 : ℝ) ^ 36 ≤ (r : ℝ) ^ (n - 1) := by
          have hnat : 2 ^ 36 ≤ r ^ (n - 1) :=
            le_trans (Nat.pow_le_pow_left hr 36) (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast hnat
        norm_num at h2
        linarith)
    exact hno hlll
  have hD_add : (localColorabilityNumber n r : ℝ) + 1 ≤ 2 * (localColorabilityNumber n r : ℝ) := by
    have : (1 : ℝ) ≤ (localColorabilityNumber n r : ℝ) := by exact_mod_cast hD_pos
    linarith
  obtain ⟨-, -, -, hlog1⟩ := ck_param_bounds hn
  have hpos_lhs : 0 ≤ ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n := by
    have : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
    positivity
  have hpos_rhs : 0 ≤ (localColorabilityNumber n r : ℝ) := by positivity
  rw [Real.norm_of_nonneg hpos_lhs, Real.norm_of_nonneg hpos_rhs]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h24_pos : (0 : ℝ) < 24 * Real.exp 1 * (r : ℝ) ^ 3 := by positivity
  have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hgt hD_add) h24_pos
  have hcancel : (24 * Real.exp 1 * (r : ℝ) ^ 3) *
      ((24 * Real.exp 1 * (r : ℝ) ^ 3)⁻¹ *
        ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n) =
      ((n : ℝ) / Real.log (n : ℝ)) ^ (((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ) ^ n := by
    field_simp [ne_of_gt h24_pos]
  have hrhs_eq : (24 * Real.exp 1 * (r : ℝ) ^ 3) * (2 * (localColorabilityNumber n r : ℝ)) =
      48 * Real.exp 1 * (r : ℝ) ^ 3 * (localColorabilityNumber n r : ℝ) := by ring
  linarith

end PropertyBNumber
