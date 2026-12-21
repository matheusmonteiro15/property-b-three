module

public import PropertyBThree.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Basic Property B Bounds and Erdős (1963)

This module formalizes the foundational theorems on Property B and the Property B number `m(n)`:
- **Non-uniform Erdős (1963):** if `∑ e ∈ F, (2 : ℝ) ^ (1 - (e.card : ℤ)) < 1`, then `F` has
  Property B.
- **Uniform Erdős (1963):** every `n`-uniform family with fewer than `2 ^ (n - 1)` edges has
  Property B, hence `2 ^ (n - 1) ≤ propertyBNumber n` for all `n ≥ 1`.
- **Small support bound:** every `n`-uniform family supported on at most `2 * n - 2` vertices has
  Property B, so every counterexample requires at least `2 * n - 1` vertices.
- **Trivial binomial upper bound:** the complete `n`-uniform hypergraph on `2 * n - 1` vertices
  has no Property B, yielding `propertyBNumber n ≤ (2 * n - 1).choose n` for all `n ≥ 1`.
- **Strict monotonicity:** `propertyBNumber n < propertyBNumber (n + 1)` for all `n ≥ 1`.
-/

@[expose] public section

namespace PropertyBNumber

/-- Any `n`-uniform family without Property B witnesses `F.card ∈ counterexampleSizes n`. -/
theorem card_mem_counterexampleSizes_of_not_hasPropertyB {α : Type*} [DecidableEq α]
    {n : ℕ} {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n) (hB : ¬ F.HasPropertyB) :
    F.card ∈ counterexampleSizes n := by
  classical
  let V : Finset α := F.biUnion id
  let eV : V ≃ Fin V.card := Fintype.equivFinOfCardEq (Fintype.card_coe V)
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let A : Fin F.card → Finset (Fin V.card) := fun i =>
    (eF i).1.attach.image fun x =>
      eV ⟨x.1, Finset.mem_biUnion.mpr ⟨(eF i).1, (eF i).2, x.2⟩⟩
  refine ⟨V.card, A, ?_, ?_⟩
  · intro i
    have hinj : Function.Injective (fun x : {x // x ∈ (eF i).1} =>
        eV ⟨x.1, Finset.mem_biUnion.mpr ⟨(eF i).1, (eF i).2, x.2⟩⟩) := by
      intro x y hxy
      have := congr_arg Subtype.val (eV.injective hxy)
      exact Subtype.ext this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    exact hunif (eF i).1 (eF i).2
  · rintro ⟨f, hf⟩
    refine hB ⟨fun x => if hx : x ∈ V then f (eV ⟨x, hx⟩) else 0, fun e he => ?_⟩
    let i : Fin F.card := eF.symm ⟨e, he⟩
    have hi : (eF i).1 = e := by simp [i]
    obtain ⟨u, hu, w, hw, huw⟩ := hf (A i) (Finset.mem_image_of_mem A (Finset.mem_univ i))
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_image.mp hw
    have hx' : x ∈ e := hi ▸ hx
    have hy' : y ∈ e := hi ▸ hy
    have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨e, he, hx'⟩
    have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨e, he, hy'⟩
    refine ⟨x, hx', y, hy', ?_⟩
    simpa [hxV, hyV] using huw

/-- Counting lemma for Erdős (1963): on a finite ground set `V`, a nonempty subset `e ⊆ V` is
monochromatic under exactly `2 ^ (V.card + 1 - e.card)` two-colourings, expressed multiplicatively
as `2 ^ (e.card - 1) * |bad e| = 2 ^ V.card`. -/
theorem two_pow_mul_card_monochromatic {α : Type*} [DecidableEq α]
    (V e : Finset α) (heV : e ⊆ V) (hne : e.Nonempty) :
    2 ^ (e.card - 1) *
      (Finset.univ.filter (fun f : V → Fin 2 =>
        ∀ x : V, x.1 ∈ e → ∀ y : V, y.1 ∈ e → f x = f y)).card =
      2 ^ V.card := by
  classical
  let bad : Finset (V → Fin 2) :=
    Finset.univ.filter (fun f : V → Fin 2 =>
      ∀ x : V, x.1 ∈ e → ∀ y : V, y.1 ∈ e → f x = f y)
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀V : x₀ ∈ V := heV hx₀
  let Φ : {f : V → Fin 2 // f ∈ bad} ≃ Fin 2 × ({x : V // x.1 ∉ e} → Fin 2) :=
    { toFun := fun ⟨f, _⟩ => (f ⟨x₀, hx₀V⟩, fun y => f y.1)
      invFun := fun ⟨c, g⟩ =>
        ⟨fun x => if hx : x.1 ∈ e then c else g ⟨x, hx⟩, by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx y hy
          simp [hx, hy]⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        funext x
        have hmono := (Finset.mem_filter.mp hf).2
        by_cases hx : x.1 ∈ e
        · simp only [hx, ↓reduceDIte]
          exact (hmono x hx ⟨x₀, hx₀V⟩ hx₀).symm
        · simp [hx]
      right_inv := by
        rintro ⟨c, g⟩
        apply Prod.ext
        · simp [hx₀]
        · funext y
          simp [y.2] }
  let Ψ : {x : V // x.1 ∉ e} ≃ ↥(V \ e) :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, (Finset.mem_sdiff.mp y.2).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcard_bad : bad.card = 2 * 2 ^ (V \ e).card := by
    have h1 : bad.card = Fintype.card {f : V → Fin 2 // f ∈ bad} := (Fintype.card_coe bad).symm
    rw [h1, Fintype.card_congr Φ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_congr Ψ, Fintype.card_coe]
  have hpos : 1 ≤ e.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hsum_card : (V \ e).card + e.card = V.card := Finset.card_sdiff_add_card_eq_card heV
  calc 2 ^ (e.card - 1) * bad.card
      = 2 ^ (e.card - 1) * (2 ^ 1 * 2 ^ (V \ e).card) := by rw [hcard_bad, pow_one]
    _ = 2 ^ (e.card - 1 + 1 + (V \ e).card) := by rw [← mul_assoc, ← pow_add, ← pow_add]
    _ = 2 ^ V.card := by congr 1; omega

/-- **Erdős (1963), non-uniform version:** any finite set family `F` satisfying
`∑ e ∈ F, 2 ^ (1 - |e|) < 1` has Property B. Note that the condition automatically excludes
empty and singleton edges since `2 ^ (1 - 0) = 2` and `2 ^ (1 - 1) = 1`. -/
theorem hasPropertyB_of_sum_lt_one {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)}
    (hsum : ∑ e ∈ F, (2 : ℝ) ^ (1 - (e.card : ℤ)) < 1) : F.HasPropertyB := by
  classical
  have hne : ∀ e ∈ F, e.Nonempty := by
    intro e he
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hterm : (2 : ℝ) ^ (1 - (e.card : ℤ)) ≤ ∑ a ∈ F, (2 : ℝ) ^ (1 - (a.card : ℤ)) :=
      Finset.single_le_sum (f := fun a : Finset α => (2 : ℝ) ^ (1 - (a.card : ℤ)))
        (fun a _ => by positivity) he
    rw [hempty, Finset.card_empty] at hterm
    norm_num at hterm
    linarith
  let V : Finset α := F.biUnion id
  let bad (e : Finset α) : Finset (V → Fin 2) :=
    Finset.univ.filter (fun f : V → Fin 2 =>
      ∀ x : V, x.1 ∈ e → ∀ y : V, y.1 ∈ e → f x = f y)
  have hbad_eq : ∀ e ∈ F,
      ((bad e).card : ℝ) = (2 : ℝ) ^ V.card * (2 : ℝ) ^ (1 - (e.card : ℤ)) := by
    intro e he
    have heV : e ⊆ V := fun x hx => Finset.mem_biUnion.mpr ⟨e, he, hx⟩
    have hmul := two_pow_mul_card_monochromatic V e heV (hne e he)
    have hmulR : ((2 : ℝ) ^ (e.card - 1)) * ((bad e).card : ℝ) = (2 : ℝ) ^ V.card := by
      exact_mod_cast hmul
    have hpos : 1 ≤ e.card := Finset.card_pos.mpr (hne e he)
    have hz : (1 - (e.card : ℤ)) = -((e.card - 1 : ℕ) : ℤ) := by omega
    rw [hz, zpow_neg, zpow_natCast]
    have h2ne : (2 : ℝ) ^ (e.card - 1) ≠ 0 := by positivity
    rw [← hmulR, mul_assoc, mul_comm ((bad e).card : ℝ), ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  have hltR : ((F.biUnion bad).card : ℝ) < ((Finset.univ : Finset (V → Fin 2)).card : ℝ) := by
    have hcard_univ : ((Finset.univ : Finset (V → Fin 2)).card : ℝ) = (2 : ℝ) ^ V.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      norm_cast
    calc ((F.biUnion bad).card : ℝ)
        ≤ (∑ e ∈ F, (bad e).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ e ∈ F, ((bad e).card : ℝ) := by push_cast; rfl
      _ = ∑ e ∈ F, (2 : ℝ) ^ V.card * (2 : ℝ) ^ (1 - (e.card : ℤ)) :=
          Finset.sum_congr rfl hbad_eq
      _ = (2 : ℝ) ^ V.card * ∑ e ∈ F, (2 : ℝ) ^ (1 - (e.card : ℤ)) := by rw [← Finset.mul_sum]
      _ < (2 : ℝ) ^ V.card * 1 := mul_lt_mul_of_pos_left hsum (by positivity)
      _ = ((Finset.univ : Finset (V → Fin 2)).card : ℝ) := by rw [mul_one, hcard_univ]
  have hlt : (F.biUnion bad).card < (Finset.univ : Finset (V → Fin 2)).card := by
    exact_mod_cast hltR
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨fun x => if hx : x ∈ V then f ⟨x, hx⟩ else 0, fun e he => ?_⟩
  have hnotbad : f ∉ bad e := fun hb => hf (Finset.mem_biUnion.mpr ⟨e, he, hb⟩)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hnotbad
  push Not at hnotbad
  obtain ⟨⟨x, hxV⟩, hxe, ⟨y, hyV⟩, hye, hxy⟩ := hnotbad
  exact ⟨x, hxe, y, hye, by simpa [hxV, hyV] using hxy⟩

/-- **Erdős (1963), uniform version:** every `n`-uniform family with fewer than `2 ^ (n - 1)`
edges has Property B. -/
theorem hasPropertyB_of_card_lt_two_pow {α : Type*} [DecidableEq α]
    {n : ℕ} {F : Finset (Finset α)}
    (hunif : ∀ e ∈ F, e.card = n) (hcard : F.card < 2 ^ (n - 1)) : F.HasPropertyB := by
  by_cases hn : n = 0
  · subst hn
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hF0
    exact ⟨fun _ => 0, by simp⟩
  · apply hasPropertyB_of_sum_lt_one
    have hsum_eq : ∑ e ∈ F, (2 : ℝ) ^ (1 - (e.card : ℤ)) =
        (F.card : ℝ) * ((2 : ℝ) ^ (n - 1))⁻¹ := by
      have hterm : ∀ e ∈ F, (2 : ℝ) ^ (1 - (e.card : ℤ)) = ((2 : ℝ) ^ (n - 1))⁻¹ := by
        intro e he
        rw [hunif e he]
        have hz : (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) := by omega
        rw [hz, zpow_neg, zpow_natCast]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hcardR : (F.card : ℝ) < (2 : ℝ) ^ (n - 1) := by exact_mod_cast hcard
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    calc (F.card : ℝ) * ((2 : ℝ) ^ (n - 1))⁻¹
        < (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (n - 1))⁻¹ :=
          mul_lt_mul_of_pos_right hcardR (inv_pos.mpr hpos)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)

/-- Every `n`-uniform family supported on at most `2 * n - 2` vertices has Property B: colour
`min (n - 1) |V|` vertices of the support with `0` and the rest with `1`, so neither colour class
in the support can contain an edge of size `n`. -/
theorem hasPropertyB_of_support_card_le {α : Type*} [DecidableEq α]
    {n : ℕ} {F : Finset (Finset α)} (hn : 1 ≤ n)
    (hunif : ∀ e ∈ F, e.card = n) (hv : (F.biUnion id).card ≤ 2 * n - 2) :
    F.HasPropertyB := by
  classical
  set V : Finset α := F.biUnion id
  obtain ⟨S, hSV, hScard⟩ := Finset.exists_subset_card_eq (min_le_right (n - 1) V.card)
  refine ⟨fun x => if x ∈ S then 0 else 1, fun e he => ?_⟩
  have heV : e ⊆ V := fun x hx => Finset.mem_biUnion.mpr ⟨e, he, hx⟩
  have hS_lt : S.card < e.card := by
    rw [hunif e he, hScard]
    have := min_le_left (n - 1) V.card
    omega
  have hnot_sub_S : ¬ e ⊆ S := fun hsub => by
    have := Finset.card_le_card hsub
    omega
  obtain ⟨y, hye, hyS⟩ := Finset.not_subset.mp hnot_sub_S
  have hVS_lt : (V \ S).card < e.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card hSV
    rw [hunif e he]
    rcases le_total (n - 1) V.card with hle | hge
    · rw [min_eq_left hle] at hScard; omega
    · rw [min_eq_right hge] at hScard; omega
  have hnot_sub_VS : ¬ e ⊆ V \ S := fun hsub => by
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hxe, hxVS⟩ := Finset.not_subset.mp hnot_sub_VS
  have hxS : x ∈ S := by
    by_contra hxnot
    exact hxVS (Finset.mem_sdiff.mpr ⟨heV hxe, hxnot⟩)
  exact ⟨x, hxe, y, hye, by simp [hxS, hyS]⟩

/-- Every `n`-uniform counterexample without Property B requires at least `2 * n - 1` vertices. -/
theorem two_mul_sub_one_le_of_isCounterexample {n m v : ℕ} {A : Fin m → Finset (Fin v)}
    (hn : 1 ≤ n) (hA : IsCounterexample n A) : 2 * n - 1 ≤ v := by
  by_contra hlt
  have hv : ((Finset.univ.image A).biUnion id).card ≤ 2 * n - 2 := by
    calc ((Finset.univ.image A).biUnion id).card
        ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_le_univ _
      _ = v := Fintype.card_fin v
      _ ≤ 2 * n - 2 := by omega
  refine hA.2 (hasPropertyB_of_support_card_le hn (fun e he => ?_) hv)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
  exact hA.1 i

/-- The complete `n`-uniform hypergraph on `2 * n - 1` vertices does not have Property B. -/
theorem not_hasPropertyB_complete {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((Finset.univ : Finset (Fin (2 * n - 1))).powersetCard n).HasPropertyB := by
  rintro ⟨f, hf⟩
  let S₀ : Finset (Fin (2 * n - 1)) := Finset.univ.filter (fun x => f x = 0)
  let S₁ : Finset (Fin (2 * n - 1)) := Finset.univ.filter (fun x => f x = 1)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_filter]
    intro x _ h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
    exact hfin2 (f x)
  have hsum : S₀.card + S₁.card = 2 * n - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rcases (by omega : n ≤ S₀.card ∨ n ≤ S₁.card) with h0 | h1
  · obtain ⟨e, heS, hecard⟩ := Finset.exists_subset_card_eq h0
    have hemem : e ∈ (Finset.univ : Finset (Fin (2 * n - 1))).powersetCard n :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hf e hemem
    have hfx : f x = 0 := (Finset.mem_filter.mp (heS hx)).2
    have hfy : f y = 0 := (Finset.mem_filter.mp (heS hy)).2
    exact hxy (hfx.trans hfy.symm)
  · obtain ⟨e, heS, hecard⟩ := Finset.exists_subset_card_eq h1
    have hemem : e ∈ (Finset.univ : Finset (Fin (2 * n - 1))).powersetCard n :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hf e hemem
    have hfx : f x = 1 := (Finset.mem_filter.mp (heS hx)).2
    have hfy : f y = 1 := (Finset.mem_filter.mp (heS hy)).2
    exact hxy (hfx.trans hfy.symm)

/-- The complete `n`-uniform hypergraph on `2 * n - 1` vertices witnesses
`(2 * n - 1).choose n ∈ counterexampleSizes n`. -/
theorem choose_mem_counterexampleSizes {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1).choose n ∈ counterexampleSizes n := by
  let F := (Finset.univ : Finset (Fin (2 * n - 1))).powersetCard n
  have hcard : F.card = (2 * n - 1).choose n := by
    simp [F, Finset.card_powersetCard]
  rw [← hcard]
  exact card_mem_counterexampleSizes_of_not_hasPropertyB
    (fun e he => (Finset.mem_powersetCard.mp he).2) (not_hasPropertyB_complete hn)

/-- For every `n ≥ 1`, there exists a finite `n`-uniform hypergraph without Property B. -/
theorem counterexampleSizes_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (counterexampleSizes n).Nonempty :=
  ⟨(2 * n - 1).choose n, choose_mem_counterexampleSizes hn⟩

/-- **Trivial binomial upper bound:** `m(n) ≤ C(2n - 1, n)` for all `n ≥ 1`. -/
theorem propertyBNumber_le_choose {n : ℕ} (hn : 1 ≤ n) :
    propertyBNumber n ≤ (2 * n - 1).choose n :=
  Nat.sInf_le (choose_mem_counterexampleSizes hn)

/-- **Erdős (1963) lower bound:** `2 ^ (n - 1) ≤ m(n)` for all `n ≥ 1`. -/
theorem two_pow_pred_le_propertyBNumber {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ propertyBNumber n := by
  refine le_csInf (counterexampleSizes_nonempty hn) ?_
  rintro m ⟨v, A, hc, hB⟩
  by_contra hlt
  have hcard : (Finset.univ.image A).card < 2 ^ (n - 1) := by
    calc (Finset.univ.image A).card
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
      _ < 2 ^ (n - 1) := by omega
  refine hB (hasPropertyB_of_card_lt_two_pow (fun e he => ?_) hcard)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
  exact hc i

/-- **Strict monotonicity:** `m(n) < m(n + 1)` for all `n ≥ 1`. Given an `(n + 1)`-uniform
counterexample `F`, delete one edge `e₀`, pick `x ∈ e₀`, and shrink every remaining edge to an
`n`-subset avoiding `x`; any proper `2`-colouring of the shrunk family extends to `e₀` by giving
`x` the opposite colour to another vertex of `e₀`. -/
theorem propertyBNumber_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    propertyBNumber n < propertyBNumber (n + 1) := by
  classical
  have hmem : propertyBNumber (n + 1) ∈ counterexampleSizes (n + 1) :=
    Nat.sInf_mem (counterexampleSizes_nonempty (by omega))
  obtain ⟨v, A, hc, hB⟩ := hmem
  set F : Finset (Finset (Fin v)) := Finset.univ.image A
  have hunifF : ∀ e ∈ F, e.card = n + 1 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    exact hc i
  have hFne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hB (by rw [hempty]; exact ⟨fun _ => 0, by simp⟩)
  obtain ⟨e₀, he₀⟩ := hFne
  have he₀_card : e₀.card = n + 1 := hunifF e₀ he₀
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e₀.card)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx, he₀_card]; omega :
    0 < (e₀.erase x).card)
  have hzx : z ≠ x := Finset.ne_of_mem_erase hz
  have hze₀ : z ∈ e₀ := Finset.mem_of_mem_erase hz
  let shrink : Finset (Fin v) → Finset (Fin v) := fun e =>
    if x ∈ e then e.erase x
    else if h : e.Nonempty then e.erase h.choose else e
  let F' : Finset (Finset (Fin v)) := (F.erase e₀).image shrink
  have hshrink_card : ∀ e ∈ F, (shrink e).card = n := by
    intro e he
    have hec : e.card = n + 1 := hunifF e he
    by_cases hxe : x ∈ e
    · simp only [shrink, hxe, ↓reduceIte, Finset.card_erase_of_mem hxe, hec]; omega
    · have hne : e.Nonempty := Finset.card_pos.mp (by omega)
      simp only [shrink, hxe, ↓reduceIte, hne, ↓reduceDIte,
        Finset.card_erase_of_mem hne.choose_spec, hec]
      omega
  have hshrink_notMem : ∀ e ∈ F, x ∉ shrink e := by
    intro e he
    by_cases hxe : x ∈ e
    · simp [shrink, hxe]
    · have hne : e.Nonempty := Finset.card_pos.mp (by rw [hunifF e he]; omega)
      simp only [shrink, hxe, ↓reduceIte, hne, ↓reduceDIte]
      exact fun hx' => hxe (Finset.mem_of_mem_erase hx')
  have hshrink_sub : ∀ e : Finset (Fin v), shrink e ⊆ e := by
    intro e
    by_cases hxe : x ∈ e
    · simp [shrink, hxe, Finset.erase_subset]
    · by_cases hne : e.Nonempty
      · simp [shrink, hxe, hne, Finset.erase_subset]
      · simp [shrink, hxe, hne]
  have hB' : ¬ F'.HasPropertyB := by
    rintro ⟨f, hf⟩
    refine hB ⟨fun y => if y = x then f z + 1 else f y, fun e he => ?_⟩
    by_cases hee₀ : e = e₀
    · subst hee₀
      refine ⟨x, hx, z, hze₀, ?_⟩
      simp only [↓reduceIte, hzx]
      intro hEq
      have := add_left_cancel (hEq.trans (add_zero (f z)).symm)
      exact absurd this (by decide)
    · have he_er : e ∈ F.erase e₀ := Finset.mem_erase.mpr ⟨hee₀, he⟩
      obtain ⟨u, hu, w, hw, huw⟩ := hf (shrink e) (Finset.mem_image_of_mem shrink he_er)
      have hux : u ≠ x := fun h => hshrink_notMem e he (h ▸ hu)
      have hwx : w ≠ x := fun h => hshrink_notMem e he (h ▸ hw)
      exact ⟨u, hshrink_sub e hu, w, hshrink_sub e hw, by simpa [hux, hwx] using huw⟩
  have hmem' : F'.card ∈ counterexampleSizes n :=
    card_mem_counterexampleSizes_of_not_hasPropertyB
      (fun e' he' => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
        exact hshrink_card e (Finset.mem_of_mem_erase he))
      hB'
  have hF_le : F.card ≤ propertyBNumber (n + 1) := by
    simpa [F] using (Finset.card_image_le
      (s := (Finset.univ : Finset (Fin (propertyBNumber (n + 1))))) (f := A))
  have hF'_lt : F'.card < F.card := by
    calc F'.card ≤ (F.erase e₀).card := Finset.card_image_le
      _ = F.card - 1 := Finset.card_erase_of_mem he₀
      _ < F.card := by
          have := Finset.card_pos.mpr ⟨e₀, he₀⟩
          omega
  exact lt_of_le_of_lt (Nat.sInf_le hmem') (lt_of_lt_of_le hF'_lt hF_le)

/-- `propertyBNumber` is strictly monotone on `{n | 1 ≤ n}`. -/
theorem propertyBNumber_strictMonoOn :
    StrictMonoOn propertyBNumber {n : ℕ | 1 ≤ n} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  induction b, hab using Nat.le_induction with
  | base => exact propertyBNumber_lt_succ ha
  | succ k hk ih =>
      exact lt_trans (ih (by omega)) (propertyBNumber_lt_succ (by omega))

/-- Weak monotonicity of `propertyBNumber` for `n ≥ 1`. -/
theorem propertyBNumber_le_succ {n : ℕ} (hn : 1 ≤ n) :
    propertyBNumber n ≤ propertyBNumber (n + 1) :=
  le_of_lt (propertyBNumber_lt_succ hn)

end PropertyBNumber
