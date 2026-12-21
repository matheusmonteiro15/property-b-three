module

public import PropertyBThree.ChromaticBridge
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Lovász Local Lemma and Erdős–Lovász (1975)

This module formalizes the Lovász Local Lemma on arbitrary finite probability spaces (without
measure-theoretic overhead), derives product-space mutual independence, and proves the classic
local Property B (and `r`-colourability) theorems of Erdős and Lovász (1975):

- **Lopsided Asymmetric Lovász Local Lemma (`prod_one_sub_le_prob_avoidAll`,
  `exists_avoidAll_of_lopsided`):** division-free strong induction on subset cardinality.
- **Standard Asymmetric & Symmetric LLL (`lovasz_local_lemma_asymmetric`,
  `lovasz_local_lemma_symmetric`, `lovasz_local_lemma_four`):** both the `e · p · (d + 1) ≤ 1`
  and `4 · p · d ≤ 1` symmetric versions.
- **Product-Space Independence & LLL (`prob_inter_eq_mul_of_dependsOnlyOn_disjoint`,
  `lovasz_local_lemma_product_asymmetric`, `lovasz_local_lemma_product_symmetric`):** events on
  `V → α` supported on disjoint coordinate sets are independent under the uniform distribution.
- **Erdős–Lovász (1975) local theorems:**
  - `hypergraphColorable_of_edge_inter_le_exp`: if every edge of an `n`-uniform hypergraph meets at
    most `d` other edges and `e · (d + 1) ≤ r ^ (n - 1)`, then `F.HypergraphColorable r`.
  - `hasPropertyB_of_edge_inter_le_exp`: the `r = 2` case (`e · (d + 1) ≤ 2 ^ (n - 1)`).
  - `hasPropertyB_of_edge_inter_le_four`: the original `4 · d ≤ 2 ^ (n - 1)` condition in `ℕ`.
  - `hasPropertyB_of_max_degree_le_exp`: vertex-degree corollary
    (`e · (n · (Δ - 1) + 1) ≤ 2 ^ (n - 1)`).
-/

@[expose] public section

namespace PropertyBNumber

/-! ### Finite probability spaces -/

/-- Probability of a finite event `E` under a real-valued weight function `μ`. -/
def fprob {Ω : Type*} (μ : Ω → ℝ) (E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, μ ω

/-- Uniform probability weights on a finite sample space `Ω`. -/
noncomputable def uniformProb (Ω : Type*) [Fintype Ω] : Ω → ℝ :=
  fun _ => (Fintype.card Ω : ℝ)⁻¹

/-- The event that none of the bad events `A j` (`j ∈ S`) occurs. -/
noncomputable def avoidAll {Ω ι : Type*} [Fintype Ω]
    (A : ι → Finset Ω) (S : Finset ι) : Finset Ω := by
  classical
  exact Finset.univ.filter fun ω => ∀ j ∈ S, ω ∉ A j

theorem uniformProb_nonneg (Ω : Type*) [Fintype Ω] (ω : Ω) :
    0 ≤ uniformProb Ω ω := by
  unfold uniformProb
  positivity

theorem sum_uniformProb (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    ∑ ω : Ω, uniformProb Ω ω = 1 := by
  unfold uniformProb
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  exact mul_inv_cancel₀ (ne_of_gt hpos)

theorem fprob_uniformProb {Ω : Type*} [Fintype Ω] (E : Finset Ω) :
    fprob (uniformProb Ω) E = (E.card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold fprob uniformProb
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem fprob_nonneg {Ω : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Finset Ω) :
    0 ≤ fprob μ E :=
  Finset.sum_nonneg fun ω _ => hμ ω

theorem fprob_mono {Ω : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {E₁ E₂ : Finset Ω}
    (hsub : E₁ ⊆ E₂) : fprob μ E₁ ≤ fprob μ E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hμ ω

theorem fprob_empty {Ω : Type*} (μ : Ω → ℝ) : fprob μ ∅ = 0 := by
  simp [fprob]

theorem avoidAll_empty {Ω ι : Type*} [Fintype Ω] (A : ι → Finset Ω) :
    avoidAll A ∅ = Finset.univ := by
  classical
  ext ω
  simp [avoidAll]

theorem avoidAll_mono {Ω ι : Type*} [Fintype Ω] (A : ι → Finset Ω) {S T : Finset ι}
    (hST : S ⊆ T) : avoidAll A T ⊆ avoidAll A S := by
  classical
  intro ω hω
  simp only [avoidAll, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact fun j hj => hω j (hST hj)

theorem fprob_avoidAll_insert_add {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (μ : Ω → ℝ) (A : ι → Finset Ω) (S : Finset ι) (i : ι) :
    fprob μ (A i ∩ avoidAll A S) + fprob μ (avoidAll A (insert i S)) = fprob μ (avoidAll A S) := by
  classical
  unfold fprob
  rw [← Finset.sum_union]
  · congr 1
    ext ω
    simp only [avoidAll, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert]
    constructor
    · rintro (⟨_, hS⟩ | h)
      · exact hS
      · exact fun j hj => h j (Or.inr hj)
    · intro hS
      by_cases hAi : ω ∈ A i
      · exact Or.inl ⟨hAi, hS⟩
      · refine Or.inr fun j hj => ?_
        rcases hj with rfl | hjS
        · exact hAi
        · exact hS j hjS
  · rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [avoidAll, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert] at h1 h2
    exact h2 i (Or.inl rfl) h1.1

private theorem prod_nonneg_of_mem {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i :=
  Finset.prod_nonneg hf

private theorem prod_le_one_of_mem {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∏ i ∈ s, f i ≤ 1 :=
        ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
           (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private theorem prod_le_prod_of_subset_le_one {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} {f : ι → ℝ} (hst : s ⊆ t)
    (hf0 : ∀ i ∈ t, 0 ≤ f i) (hf1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : ∏ i ∈ t \ s, f i ≤ 1 :=
    prod_le_one_of_mem (fun i hi => hf0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1)
  have h2 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg_of_mem fun i hi => hf0 i (hst hi)
  nlinarith

/-! ### Lopsided and Asymmetric Lovász Local Lemma -/

/-- Core conditional-probability inductive bound of the Lopsided Lovász Local Lemma:
without dividing by any probabilities, `Pr(A_i ∩ avoidAll S) ≤ x_i · Pr(avoidAll S)` for every
`S ⊆ I` and `i ∈ I \ S`. -/
theorem fprob_inter_avoidAll_le {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {I : Finset ι} {A : ι → Finset Ω} {Γ : ι → Finset ι} {x : ι → ℝ}
    (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i ≤ 1)
    (hΓ : ∀ i ∈ I, Γ i ⊆ I)
    (hlop : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      fprob μ (A i ∩ avoidAll A T) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * fprob μ (avoidAll A T)) :
    ∀ S ⊆ I, ∀ i ∈ I, i ∉ S →
      fprob μ (A i ∩ avoidAll A S) ≤ x i * fprob μ (avoidAll A S) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hSI i hiI hiS
    set S₁ : Finset ι := S ∩ Γ i
    set S₂ : Finset ι := S \ Γ i
    have hS₁_sub_S : S₁ ⊆ S := Finset.inter_subset_left
    have hS₁_sub_Γ : S₁ ⊆ Γ i := Finset.inter_subset_right
    have hS₂_sub_S : S₂ ⊆ S := Finset.sdiff_subset
    have hS₂_sub_I : S₂ ⊆ I := hS₂_sub_S.trans hSI
    have hiS₂ : i ∉ S₂ := fun h => hiS (hS₂_sub_S h)
    have hdisj_S₂ : Disjoint S₂ (Γ i) := Finset.sdiff_disjoint
    have hdisj_12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_sdiff.mp hj2).2 (hS₁_sub_Γ hj1)
    have hunion : S₁ ∪ S₂ = S := by
      ext j
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    -- Step 1: By induction on `U ⊆ S₁`, adding back `S₁` loses at most a factor `∏_{S₁} (1 - x j)`.
    have hchain : ∀ U ⊆ S₁,
        (∏ j ∈ U, (1 - x j)) * fprob μ (avoidAll A S₂) ≤ fprob μ (avoidAll A (U ∪ S₂)) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
          intro _
          simp
      | @insert u U huU ihU =>
          intro hsub
          have huS₁ : u ∈ S₁ := hsub (Finset.mem_insert_self u U)
          have hUS₁ : U ⊆ S₁ := (Finset.subset_insert u U).trans hsub
          have huS : u ∈ S := hS₁_sub_S huS₁
          have huI : u ∈ I := hSI huS
          have huS₂ : u ∉ S₂ := Finset.disjoint_left.mp hdisj_12 huS₁
          have huT : u ∉ U ∪ S₂ := by
            simp only [Finset.mem_union, not_or]
            exact ⟨huU, huS₂⟩
          have hT_sub_S : U ∪ S₂ ⊆ S :=
            Finset.union_subset (hUS₁.trans hS₁_sub_S) hS₂_sub_S
          have hT_ssub_S : U ∪ S₂ ⊂ S :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub_S, fun hEq => huT (hEq.symm ▸ huS)⟩
          have hT_card_lt : (U ∪ S₂).card < k := hn ▸ Finset.card_lt_card hT_ssub_S
          have hih := ih (U ∪ S₂).card hT_card_lt (U ∪ S₂) rfl (hT_sub_S.trans hSI) u huI huT
          have hadd := fprob_avoidAll_insert_add μ A (U ∪ S₂) u
          have hstep : (1 - x u) * fprob μ (avoidAll A (U ∪ S₂)) ≤
              fprob μ (avoidAll A (insert u (U ∪ S₂))) := by
            linarith
          have h1xu : 0 ≤ 1 - x u := sub_nonneg.mpr (hx1 u huI)
          rw [Finset.prod_insert huU, Finset.insert_union, mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left (ihU hUS₁) h1xu) hstep
    have hS_bound :
        (∏ j ∈ S₁, (1 - x j)) * fprob μ (avoidAll A S₂) ≤ fprob μ (avoidAll A S) := by
      simpa [hunion] using hchain S₁ (Finset.Subset.refl S₁)
    -- Step 2: Combine monotonicity, lopsided bound on `S₂`, and `S₁ ⊆ Γ i`.
    have hmono : fprob μ (A i ∩ avoidAll A S) ≤ fprob μ (A i ∩ avoidAll A S₂) :=
      fprob_mono hμ (Finset.inter_subset_inter_left (avoidAll_mono A hS₂_sub_S))
    have hlop_S₂ := hlop i hiI S₂ hS₂_sub_I hiS₂ hdisj_S₂
    have hprod_le : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) :=
      prod_le_prod_of_subset_le_one hS₁_sub_Γ
        (fun j hj => sub_nonneg.mpr (hx1 j (hΓ i hiI hj)))
        (fun j hj => sub_le_self 1 (hx0 j (hΓ i hiI hj)))
    have hxi : 0 ≤ x i := hx0 i hiI
    have hprob_S₂ : 0 ≤ fprob μ (avoidAll A S₂) := fprob_nonneg hμ _
    calc fprob μ (A i ∩ avoidAll A S)
        ≤ fprob μ (A i ∩ avoidAll A S₂) := hmono
      _ ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * fprob μ (avoidAll A S₂) := hlop_S₂
      _ ≤ x i * (∏ j ∈ S₁, (1 - x j)) * fprob μ (avoidAll A S₂) := by
            gcongr
      _ = x i * ((∏ j ∈ S₁, (1 - x j)) * fprob μ (avoidAll A S₂)) := by ring
      _ ≤ x i * fprob μ (avoidAll A S) := mul_le_mul_of_nonneg_left hS_bound hxi

/-- **Lopsided Asymmetric Lovász Local Lemma (quantitative form):**
`∏ i ∈ I, (1 - x i) ≤ Pr(avoidAll A I)`. -/
theorem prod_one_sub_le_fprob_avoidAll {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {I : Finset ι} {A : ι → Finset Ω} {Γ : ι → Finset ι} {x : ι → ℝ}
    (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i ≤ 1)
    (hΓ : ∀ i ∈ I, Γ i ⊆ I)
    (hlop : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      fprob μ (A i ∩ avoidAll A T) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * fprob μ (avoidAll A T)) :
    ∏ i ∈ I, (1 - x i) ≤ fprob μ (avoidAll A I) := by
  have hcond := fprob_inter_avoidAll_le hμ hx0 hx1 hΓ hlop
  suffices hsub : ∀ S ⊆ I, ∏ i ∈ S, (1 - x i) ≤ fprob μ (avoidAll A S) from
    hsub I (Finset.Subset.refl I)
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.prod_empty, avoidAll_empty]
      exact le_of_eq hμ1.symm
  | @insert i S hiS ih =>
      intro hsub
      have hiI : i ∈ I := hsub (Finset.mem_insert_self i S)
      have hSI : S ⊆ I := (Finset.subset_insert i S).trans hsub
      have hci := hcond S hSI i hiI hiS
      have hadd := fprob_avoidAll_insert_add μ A S i
      have hstep : (1 - x i) * fprob μ (avoidAll A S) ≤ fprob μ (avoidAll A (insert i S)) := by
        linarith
      rw [Finset.prod_insert hiS]
      exact le_trans (mul_le_mul_of_nonneg_left (ih hSI) (sub_nonneg.mpr (hx1 i hiI))) hstep

/-- **Lopsided Asymmetric Lovász Local Lemma (existence form):** if `x i < 1` for all `i ∈ I`,
there exists an outcome `ω : Ω` avoiding every bad event `A i` (`i ∈ I`). -/
theorem exists_avoidAll_of_lopsided {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {I : Finset ι} {A : ι → Finset Ω} {Γ : ι → Finset ι} {x : ι → ℝ}
    (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i < 1)
    (hΓ : ∀ i ∈ I, Γ i ⊆ I)
    (hlop : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      fprob μ (A i ∩ avoidAll A T) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * fprob μ (avoidAll A T)) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ A i := by
  have hprod_pos : 0 < ∏ i ∈ I, (1 - x i) :=
    Finset.prod_pos fun i hi => sub_pos.mpr (hx1 i hi)
  have hle := prod_one_sub_le_fprob_avoidAll hμ hμ1 hx0 (fun i hi => le_of_lt (hx1 i hi)) hΓ hlop
  have hpos : 0 < fprob μ (avoidAll A I) := lt_of_lt_of_le hprod_pos hle
  have hne : (avoidAll A I).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, fprob_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨ω, hω⟩ := hne
  classical
  simp only [avoidAll, Finset.mem_filter, Finset.mem_univ, true_and] at hω
  exact ⟨ω, hω⟩

/-- **Standard Asymmetric Lovász Local Lemma:** if each `A i` is mutually independent of
`{A j | j ∈ I \ ({i} ∪ Γ i)}` and `Pr(A i) ≤ x i · ∏_{j ∈ Γ i} (1 - x j)`, then some `ω`
avoids all `A i` (`i ∈ I`). -/
theorem lovasz_local_lemma_asymmetric {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {I : Finset ι} {A : ι → Finset Ω} {Γ : ι → Finset ι} {x : ι → ℝ}
    (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i < 1)
    (hΓ : ∀ i ∈ I, Γ i ⊆ I)
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      fprob μ (A i ∩ avoidAll A T) = fprob μ (A i) * fprob μ (avoidAll A T))
    (hbound : ∀ i ∈ I, fprob μ (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ A i := by
  refine exists_avoidAll_of_lopsided hμ hμ1 hx0 hx1 hΓ ?_
  intro i hiI T hTI hiT hdisj
  rw [hind i hiI T hTI hiT hdisj]
  exact mul_le_mul_of_nonneg_right (hbound i hiI) (fprob_nonneg hμ _)

/-! ### Symmetric Lovász Local Lemma (`e · p · (d + 1) ≤ 1` and `4 · p · d ≤ 1`) -/

/-- Auxiliary inequality: `(Real.exp 1)⁻¹ ≤ (1 - 1 / (d + 1)) ^ d` for every `d ≥ 1`. -/
theorem inv_exp_one_le_one_sub_inv_pow {d : ℕ} (hd : 1 ≤ d) :
    (Real.exp 1)⁻¹ ≤ (1 - ((d : ℝ) + 1)⁻¹) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have h1 : 1 + (d : ℝ)⁻¹ ≤ Real.exp (d : ℝ)⁻¹ := by
    have := Real.add_one_le_exp (d : ℝ)⁻¹
    linarith
  have hpow : (1 + (d : ℝ)⁻¹) ^ d ≤ Real.exp 1 := by
    calc (1 + (d : ℝ)⁻¹) ^ d
        ≤ (Real.exp (d : ℝ)⁻¹) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = Real.exp ((d : ℝ) * (d : ℝ)⁻¹) := (Real.exp_natCast_mul d (d : ℝ)⁻¹).symm
      _ = Real.exp 1 := by rw [mul_inv_cancel₀ (ne_of_gt hd_pos)]
  have hinv_eq : (1 + (d : ℝ)⁻¹)⁻¹ = 1 - ((d : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  rw [← hinv_eq, inv_pow]
  exact inv_anti₀ (pow_pos (by positivity) d) hpow

/-- **Symmetric Lovász Local Lemma (Shearer / Spencer `e · p · (d + 1) ≤ 1` form):**
if every bad event has probability `≤ p`, dependency degree `≤ d`, and `e · p · (d + 1) ≤ 1`,
then some outcome avoids all bad events. -/
theorem lovasz_local_lemma_symmetric {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {I : Finset ι} {A : ι → Finset Ω} {Γ : ι → Finset ι}
    {p : ℝ} {d : ℕ}
    (hp0 : 0 ≤ p)
    (hΓ : ∀ i ∈ I, Γ i ⊆ I)
    (hdeg : ∀ i ∈ I, (Γ i).card ≤ d)
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      fprob μ (A i ∩ avoidAll A T) = fprob μ (A i) * fprob μ (avoidAll A T))
    (hp : ∀ i ∈ I, fprob μ (A i) ≤ p)
    (hcond : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ A i := by
  by_cases hd0 : d = 0
  · subst hd0
    have he_gt : (1 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hp_lt : p < 1 := by
      simp only [Nat.cast_zero, zero_add, mul_one] at hcond
      nlinarith
    refine lovasz_local_lemma_asymmetric hμ hμ1 (x := fun _ => p)
      (fun _ _ => hp0) (fun _ _ => hp_lt) hΓ hind ?_
    intro i hi
    have hΓe : Γ i = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hdeg i hi))
    rw [hΓe, Finset.prod_empty, mul_one]
    exact hp i hi
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    set x₀ : ℝ := ((d : ℝ) + 1)⁻¹
    have hd1_gt : (1 : ℝ) < (d : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      linarith
    have hx0_pos : 0 ≤ x₀ := by positivity
    have hx0_lt : x₀ < 1 := inv_lt_one_of_one_lt₀ hd1_gt
    refine lovasz_local_lemma_asymmetric hμ hμ1 (x := fun _ => x₀)
      (fun _ _ => hx0_pos) (fun _ _ => hx0_lt) hΓ hind ?_
    intro i hi
    rw [Finset.prod_const]
    have h1x_nonneg : 0 ≤ 1 - x₀ := sub_nonneg.mpr (le_of_lt hx0_lt)
    have h1x_le1 : 1 - x₀ ≤ 1 := sub_le_self 1 hx0_pos
    have hpow_ge : (1 - x₀) ^ d ≤ (1 - x₀) ^ (Γ i).card :=
      pow_le_pow_of_le_one h1x_nonneg h1x_le1 (hdeg i hi)
    have hexp_le : (Real.exp 1)⁻¹ ≤ (1 - x₀) ^ d := inv_exp_one_le_one_sub_inv_pow hd1
    calc fprob μ (A i)
        ≤ p := hp i hi
      _ ≤ x₀ * (Real.exp 1)⁻¹ := by
            have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
            have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
            have hmul : (Real.exp 1 * ((d : ℝ) + 1)) * p ≤
                (Real.exp 1 * ((d : ℝ) + 1)) * (x₀ * (Real.exp 1)⁻¹) := by
              have hrhs : (Real.exp 1 * ((d : ℝ) + 1)) * (x₀ * (Real.exp 1)⁻¹) = 1 := by
                simp only [x₀]
                field_simp
              rw [hrhs]
              linarith
            exact le_of_mul_le_mul_left hmul (by positivity)
      _ ≤ x₀ * (1 - x₀) ^ d := mul_le_mul_of_nonneg_left hexp_le hx0_pos
      _ ≤ x₀ * (1 - x₀) ^ (Γ i).card := mul_le_mul_of_nonneg_left hpow_ge hx0_pos

/-- **Symmetric Lovász Local Lemma (original Erdős–Lovász `4 · p · d ≤ 1` form):**
if `p < 1` (needed only when `d = 0`), every bad event has probability `≤ p`, dependency degree
`≤ d`, and `4 · p · d ≤ 1`, then some outcome avoids all bad events. -/
theorem lovasz_local_lemma_four {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {I : Finset ι} {A : ι → Finset Ω} {Γ : ι → Finset ι}
    {p : ℝ} {d : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hΓ : ∀ i ∈ I, Γ i ⊆ I)
    (hdeg : ∀ i ∈ I, (Γ i).card ≤ d)
    (hind : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      fprob μ (A i ∩ avoidAll A T) = fprob μ (A i) * fprob μ (avoidAll A T))
    (hp : ∀ i ∈ I, fprob μ (A i) ≤ p)
    (hcond : 4 * p * (d : ℝ) ≤ 1) :
    ∃ ω : Ω, ∀ i ∈ I, ω ∉ A i := by
  by_cases hd0 : d = 0
  · subst hd0
    refine lovasz_local_lemma_asymmetric hμ hμ1 (x := fun _ => p)
      (fun _ _ => hp0) (fun _ _ => hp1) hΓ hind ?_
    intro i hi
    have hΓe : Γ i = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hdeg i hi))
    rw [hΓe, Finset.prod_empty, mul_one]
    exact hp i hi
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    set x₀ : ℝ := (2 * (d : ℝ))⁻¹
    have h2d_ge : (2 : ℝ) ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      linarith
    have hx0_pos : 0 ≤ x₀ := by positivity
    have hx0_le_half : x₀ ≤ 1 / 2 := by
      rw [show x₀ = (2 * (d : ℝ))⁻¹ from rfl, one_div]
      exact inv_anti₀ (by norm_num) h2d_ge
    have hx0_lt : x₀ < 1 := by linarith
    refine lovasz_local_lemma_asymmetric hμ hμ1 (x := fun _ => x₀)
      (fun _ _ => hx0_pos) (fun _ _ => hx0_lt) hΓ hind ?_
    intro i hi
    rw [Finset.prod_const]
    have h1x_nonneg : 0 ≤ 1 - x₀ := sub_nonneg.mpr (le_of_lt hx0_lt)
    have h1x_le1 : 1 - x₀ ≤ 1 := sub_le_self 1 hx0_pos
    have hpow_ge : (1 - x₀) ^ d ≤ (1 - x₀) ^ (Γ i).card :=
      pow_le_pow_of_le_one h1x_nonneg h1x_le1 (hdeg i hi)
    have hbern : (1 / 2 : ℝ) ≤ (1 - x₀) ^ d := by
      have h1 : (1 : ℝ) + (d : ℝ) * (-x₀) ≤ (1 + (-x₀)) ^ d :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x₀) d
      have hdx : (d : ℝ) * (-x₀) = -(1 / 2 : ℝ) := by
        simp only [x₀]
        field_simp
      rw [← sub_eq_add_neg] at h1
      linarith
    have hp_le : p ≤ x₀ * (1 / 2 : ℝ) := by
      have hmul : (4 * (d : ℝ)) * p ≤ (4 * (d : ℝ)) * (x₀ * (1 / 2 : ℝ)) := by
        have hrhs : (4 * (d : ℝ)) * (x₀ * (1 / 2 : ℝ)) = 1 := by
          simp only [x₀]
          field_simp
          ring
        rw [hrhs]
        linarith
      exact le_of_mul_le_mul_left hmul (by positivity)
    calc fprob μ (A i)
        ≤ p := hp i hi
      _ ≤ x₀ * (1 / 2 : ℝ) := hp_le
      _ ≤ x₀ * (1 - x₀) ^ d := mul_le_mul_of_nonneg_left hbern hx0_pos
      _ ≤ x₀ * (1 - x₀) ^ (Γ i).card := mul_le_mul_of_nonneg_left hpow_ge hx0_pos

/-! ### Product-Space Mutual Independence and Product-Space LLL -/

/-- An event `E` on a product space `V → α` depends only on the coordinates in `S : Finset V`. -/
def DependsOnlyOn {V α : Type*} (E : Finset (V → α)) (S : Finset V) : Prop :=
  ∀ f g : V → α, (∀ x ∈ S, f x = g x) → (f ∈ E ↔ g ∈ E)

theorem DependsOnlyOn.mono {V α : Type*} {E : Finset (V → α)} {S T : Finset V}
    (hE : DependsOnlyOn E S) (hST : S ⊆ T) : DependsOnlyOn E T :=
  fun f g hfg => hE f g fun x hx => hfg x (hST hx)

theorem dependsOnlyOn_avoidAll {V α ι : Type*} [Fintype V] [Fintype α] [DecidableEq V]
    {A : ι → Finset (V → α)} {supp : ι → Finset V} {T : Finset ι}
    (hA : ∀ j ∈ T, DependsOnlyOn (A j) (supp j)) :
    DependsOnlyOn (avoidAll A T) (T.biUnion supp) := by
  classical
  intro f g hfg
  simp only [avoidAll, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hf j hj hgj
    have heq : f ∈ A j ↔ g ∈ A j :=
      hA j hj f g fun x hx => hfg x (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩)
    exact hf j hj (heq.mpr hgj)
  · intro hg j hj hfj
    have heq : f ∈ A j ↔ g ∈ A j :=
      hA j hj f g fun x hx => hfg x (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩)
    exact hg j hj (heq.mp hfj)

/-- **Product-space independence:** under the uniform distribution on `V → α`, any two events
depending on disjoint coordinate sets `S₁` and `S₂` are independent. -/
theorem fprob_inter_eq_mul_of_dependsOnlyOn_disjoint {V α : Type*}
    [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α] [DecidableEq α]
    {E₁ E₂ : Finset (V → α)} {S₁ S₂ : Finset V}
    (hE₁ : DependsOnlyOn E₁ S₁) (hE₂ : DependsOnlyOn E₂ S₂) (hdisj : Disjoint S₁ S₂) :
    fprob (uniformProb (V → α)) (E₁ ∩ E₂) =
      fprob (uniformProb (V → α)) E₁ * fprob (uniformProb (V → α)) E₂ := by
  classical
  let Φ : (V → α) ≃ (↥S₁ → α) × ({x : V // x ∉ S₁} → α) :=
    { toFun := fun f => (fun x => f x.1, fun y => f y.1)
      invFun := fun p x => if hx : x ∈ S₁ then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
      left_inv := fun f => by
        funext x
        by_cases hx : x ∈ S₁ <;> simp [hx]
      right_inv := fun ⟨f₁, f₂⟩ => by
        apply Prod.ext
        · funext ⟨x, hx⟩; simp [hx]
        · funext ⟨x, hx⟩; simp [hx] }
  let a₀ : α := Classical.arbitrary α
  let P₁ : Finset (↥S₁ → α) :=
    Finset.univ.filter fun f₁ => Φ.symm (f₁, fun _ => a₀) ∈ E₁
  let P₂ : Finset ({x : V // x ∉ S₁} → α) :=
    Finset.univ.filter fun f₂ => Φ.symm (fun _ => a₀, f₂) ∈ E₂
  have hmem₁ : ∀ f : V → α, f ∈ E₁ ↔ (Φ f).1 ∈ P₁ := by
    intro f
    simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hE₁ f (Φ.symm ((Φ f).1, fun _ => a₀)) fun x hx => by simp [Φ, hx]
  have hmem₂ : ∀ f : V → α, f ∈ E₂ ↔ (Φ f).2 ∈ P₂ := by
    intro f
    simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and]
    refine hE₂ f (Φ.symm (fun _ => a₀, (Φ f).2)) fun x hx => ?_
    have hx1 : x ∉ S₁ := Finset.disjoint_right.mp hdisj hx
    simp [Φ, hx1]
  have hcard_E₁ : E₁.card = P₁.card * Fintype.card ({x : V // x ∉ S₁} → α) := by
    let e₁ : {f : V → α // f ∈ E₁} ≃ ↥P₁ × ({x : V // x ∉ S₁} → α) :=
      { toFun := fun ⟨f, hf⟩ => (⟨(Φ f).1, (hmem₁ f).mp hf⟩, (Φ f).2)
        invFun := fun ⟨⟨f₁, hf₁⟩, f₂⟩ =>
          ⟨Φ.symm (f₁, f₂), (hmem₁ _).mpr (by
            convert hf₁ using 1
            funext ⟨x, hx⟩
            simp [Φ])⟩
        left_inv := fun ⟨f, _⟩ => Subtype.ext (Φ.left_inv f)
        right_inv := fun ⟨⟨f₁, _⟩, f₂⟩ => by
          apply Prod.ext
          · exact Subtype.ext (funext fun ⟨x, hx⟩ => by simp [Φ])
          · exact funext fun ⟨x, hx⟩ => by simp [Φ, hx] }
    calc E₁.card = Fintype.card {f : V → α // f ∈ E₁} := (Fintype.card_coe E₁).symm
      _ = Fintype.card (↥P₁ × ({x : V // x ∉ S₁} → α)) := Fintype.card_congr e₁
      _ = P₁.card * Fintype.card ({x : V // x ∉ S₁} → α) := by
            rw [Fintype.card_prod, Fintype.card_coe]
  have hcard_E₂ : E₂.card = Fintype.card (↥S₁ → α) * P₂.card := by
    let e₂ : {f : V → α // f ∈ E₂} ≃ (↥S₁ → α) × ↥P₂ :=
      { toFun := fun ⟨f, hf⟩ => ((Φ f).1, ⟨(Φ f).2, (hmem₂ f).mp hf⟩)
        invFun := fun ⟨f₁, ⟨f₂, hf₂⟩⟩ =>
          ⟨Φ.symm (f₁, f₂), (hmem₂ _).mpr (by
            convert hf₂ using 1
            funext ⟨x, hx⟩
            simp [Φ, hx])⟩
        left_inv := fun ⟨f, _⟩ => Subtype.ext (Φ.left_inv f)
        right_inv := fun ⟨f₁, ⟨f₂, _⟩⟩ => by
          apply Prod.ext
          · exact funext fun ⟨x, hx⟩ => by simp [Φ]
          · exact Subtype.ext (funext fun ⟨x, hx⟩ => by simp [Φ, hx]) }
    calc E₂.card = Fintype.card {f : V → α // f ∈ E₂} := (Fintype.card_coe E₂).symm
      _ = Fintype.card ((↥S₁ → α) × ↥P₂) := Fintype.card_congr e₂
      _ = Fintype.card (↥S₁ → α) * P₂.card := by
            rw [Fintype.card_prod, Fintype.card_coe]
  have hcard_inter : (E₁ ∩ E₂).card = P₁.card * P₂.card := by
    let e₁₂ : {f : V → α // f ∈ E₁ ∩ E₂} ≃ ↥P₁ × ↥P₂ :=
      { toFun := fun ⟨f, hf⟩ =>
          (⟨(Φ f).1, (hmem₁ f).mp (Finset.mem_inter.mp hf).1⟩,
           ⟨(Φ f).2, (hmem₂ f).mp (Finset.mem_inter.mp hf).2⟩)
        invFun := fun ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ =>
          ⟨Φ.symm (f₁, f₂), Finset.mem_inter.mpr
            ⟨(hmem₁ _).mpr (by
              convert hf₁ using 1
              funext ⟨x, hx⟩
              simp [Φ]),
             (hmem₂ _).mpr (by
              convert hf₂ using 1
              funext ⟨x, hx⟩
              simp [Φ, hx])⟩⟩
        left_inv := fun ⟨f, _⟩ => Subtype.ext (Φ.left_inv f)
        right_inv := fun ⟨⟨f₁, _⟩, ⟨f₂, _⟩⟩ => by
          apply Prod.ext
          · exact Subtype.ext (funext fun ⟨x, hx⟩ => by simp [Φ])
          · exact Subtype.ext (funext fun ⟨x, hx⟩ => by simp [Φ, hx]) }
    calc (E₁ ∩ E₂).card = Fintype.card {f : V → α // f ∈ E₁ ∩ E₂} := (Fintype.card_coe _).symm
      _ = Fintype.card (↥P₁ × ↥P₂) := Fintype.card_congr e₁₂
      _ = P₁.card * P₂.card := by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  have hcard_univ : Fintype.card (V → α) =
      Fintype.card (↥S₁ → α) * Fintype.card ({x : V // x ∉ S₁} → α) := by
    rw [Fintype.card_congr Φ, Fintype.card_prod]
  have hnat : (E₁ ∩ E₂).card * Fintype.card (V → α) = E₁.card * E₂.card := by
    rw [hcard_inter, hcard_univ, hcard_E₁, hcard_E₂]
    ring
  rw [fprob_uniformProb, fprob_uniformProb, fprob_uniformProb]
  have hpos : (0 : ℝ) < (Fintype.card (V → α) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V → α)
  have hreal : ((E₁ ∩ E₂).card : ℝ) * (Fintype.card (V → α) : ℝ) =
      (E₁.card : ℝ) * (E₂.card : ℝ) := by exact_mod_cast hnat
  field_simp [ne_of_gt hpos]
  linarith

/-- **Asymmetric Lovász Local Lemma on a uniform product space `V → α`:**
if each event `A i` depends only on coordinates in `supp i`, and every `j ∈ I \ ({i} ∪ Γ i)`
has `supp j` disjoint from `supp i`, then `Pr(A i) ≤ x i · ∏_{j ∈ Γ i} (1 - x j)` implies the
existence of `f : V → α` avoiding all `A i` (`i ∈ I`). -/
theorem lovasz_local_lemma_product_asymmetric {V α ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α] [DecidableEq α] [DecidableEq ι]
    {I : Finset ι} {A : ι → Finset (V → α)} {supp : ι → Finset V} {Γ : ι → Finset ι}
    {x : ι → ℝ}
    (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i < 1)
    (hdep : ∀ i ∈ I, DependsOnlyOn (A i) (supp i))
    (hΓ : ∀ i ∈ I, Γ i ⊆ I)
    (hΓ_cover : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ¬ Disjoint (supp i) (supp j) → j ∈ Γ i)
    (hbound : ∀ i ∈ I, fprob (uniformProb (V → α)) (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∃ f : V → α, ∀ i ∈ I, f ∉ A i := by
  classical
  refine lovasz_local_lemma_asymmetric (uniformProb_nonneg (V → α)) (sum_uniformProb (V → α))
    hx0 hx1 hΓ ?_ hbound
  intro i hiI T hTI hiT hdisjT
  refine fprob_inter_eq_mul_of_dependsOnlyOn_disjoint (hdep i hiI)
    (dependsOnlyOn_avoidAll fun j hj => hdep j (hTI hj)) ?_
  rw [Finset.disjoint_biUnion_right]
  intro j hjT
  by_contra hnotdisj
  have hji : j ≠ i := fun h => hiT (h ▸ hjT)
  have hjΓ : j ∈ Γ i := hΓ_cover i hiI j (hTI hjT) hji hnotdisj
  exact Finset.disjoint_left.mp hdisjT hjT hjΓ

/-- **Symmetric Lovász Local Lemma on a uniform product space `V → α`** (`e · p · (d + 1) ≤ 1`). -/
theorem lovasz_local_lemma_product_symmetric {V α ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α] [DecidableEq α] [DecidableEq ι]
    {I : Finset ι} {A : ι → Finset (V → α)} {supp : ι → Finset V}
    {p : ℝ} {d : ℕ}
    (hp0 : 0 ≤ p)
    (hdep : ∀ i ∈ I, DependsOnlyOn (A i) (supp i))
    (hdeg : ∀ i ∈ I,
      ((I.erase i).filter fun j => ¬ Disjoint (supp i) (supp j)).card ≤ d)
    (hp : ∀ i ∈ I, fprob (uniformProb (V → α)) (A i) ≤ p)
    (hcond : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    ∃ f : V → α, ∀ i ∈ I, f ∉ A i := by
  classical
  let Γ : ι → Finset ι := fun i => (I.erase i).filter fun j => ¬ Disjoint (supp i) (supp j)
  refine lovasz_local_lemma_symmetric (uniformProb_nonneg (V → α)) (sum_uniformProb (V → α))
    hp0 (fun i _ => (Finset.filter_subset _ _).trans (Finset.erase_subset i I)) hdeg ?_ hp hcond
  intro i hiI T hTI hiT hdisjT
  refine fprob_inter_eq_mul_of_dependsOnlyOn_disjoint (hdep i hiI)
    (dependsOnlyOn_avoidAll fun j hj => hdep j (hTI hj)) ?_
  rw [Finset.disjoint_biUnion_right]
  intro j hjT
  by_contra hnotdisj
  have hji : j ≠ i := fun h => hiT (h ▸ hjT)
  have hjΓ : j ∈ Γ i := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, hTI hjT⟩, hnotdisj⟩
  exact Finset.disjoint_left.mp hdisjT hjT hjΓ

/-! ### Erdős–Lovász (1975) Local Property B & `r`-Colourability Theorems -/

/-- Exact monochromatic-edge probability under a uniform random `r`-colouring of `V`:
for `e ⊆ V` nonempty and `r ≥ 1`, `Pr(e is monochromatic) = (r ^ (e.card - 1))⁻¹`. -/
theorem fprob_monochromatic_eq {α : Type*} [DecidableEq α]
    (V e : Finset α) {r : ℕ} (hr : 1 ≤ r) (heV : e ⊆ V) (hne : e.Nonempty) :
    fprob (uniformProb (↥V → Fin r))
      (Finset.univ.filter fun f : ↥V → Fin r =>
        ∀ x : ↥V, x.1 ∈ e → ∀ y : ↥V, y.1 ∈ e → f x = f y) =
      ((r : ℝ) ^ (e.card - 1))⁻¹ := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let bad : Finset (↥V → Fin r) :=
    Finset.univ.filter fun f : ↥V → Fin r =>
      ∀ x : ↥V, x.1 ∈ e → ∀ y : ↥V, y.1 ∈ e → f x = f y
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀V : x₀ ∈ V := heV hx₀
  let Φ : {f : ↥V → Fin r // f ∈ bad} ≃ Fin r × ({x : ↥V // x.1 ∉ e} → Fin r) :=
    { toFun := fun ⟨f, _⟩ => (f ⟨x₀, hx₀V⟩, fun y => f y.1)
      invFun := fun ⟨c, g⟩ =>
        ⟨fun x => if hx : x.1 ∈ e then c else g ⟨x, hx⟩, by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx y hy
          simp [hx, hy]⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext x
        have hmono := (Finset.mem_filter.mp hf).2
        by_cases hx : x.1 ∈ e
        · simp only [hx, ↓reduceDIte]
          exact (hmono x hx ⟨x₀, hx₀V⟩ hx₀).symm
        · simp [hx]
      right_inv := fun ⟨c, g⟩ => by
        apply Prod.ext
        · simp [hx₀]
        · funext y; simp [y.2] }
  let Ψ : {x : ↥V // x.1 ∉ e} ≃ ↥(V \ e) :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, (Finset.mem_sdiff.mp y.2).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcard_bad : bad.card = r * r ^ (V \ e).card := by
    calc bad.card = Fintype.card {f : ↥V → Fin r // f ∈ bad} := (Fintype.card_coe bad).symm
      _ = Fintype.card (Fin r × ({x : ↥V // x.1 ∉ e} → Fin r)) := Fintype.card_congr Φ
      _ = r * r ^ (V \ e).card := by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_congr Ψ, Fintype.card_coe]
  have hcard_univ : Fintype.card (↥V → Fin r) = r ^ V.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hpos : 1 ≤ e.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hsum_card : (V \ e).card + e.card = V.card := Finset.card_sdiff_add_card_eq_card heV
  have hmul : r ^ (e.card - 1) * bad.card = Fintype.card (↥V → Fin r) := by
    rw [hcard_bad, hcard_univ]
    calc r ^ (e.card - 1) * (r * r ^ (V \ e).card)
        = r ^ (e.card - 1) * (r ^ 1 * r ^ (V \ e).card) := by rw [pow_one]
      _ = r ^ (e.card - 1 + 1 + (V \ e).card) := by rw [← mul_assoc, ← pow_add, ← pow_add]
      _ = r ^ V.card := by congr 1; omega
  have hbad_eq : (Finset.univ.filter fun f : ↥V → Fin r =>
      ∀ x : ↥V, x.1 ∈ e → ∀ y : ↥V, y.1 ∈ e → f x = f y) = bad := by
    ext f
    simp [bad]
  rw [hbad_eq, fprob_uniformProb]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have huniv_pos : (0 : ℝ) < (Fintype.card (↥V → Fin r) : ℝ) := by
    rw [hcard_univ]; positivity
  have hmulR : (r : ℝ) ^ (e.card - 1) * (bad.card : ℝ) = (Fintype.card (↥V → Fin r) : ℝ) := by
    exact_mod_cast hmul
  rw [div_eq_iff (ne_of_gt huniv_pos), ← hmulR]
  field_simp [ne_of_gt hr_pos]

/-- **Erdős–Lovász (1975) local `r`-colourability theorem (`e · (d + 1) ≤ r ^ (n - 1)`):**
if every edge of an `n`-uniform hypergraph `F` (`n ≥ 1`, `r ≥ 1`) intersects at most `d` other
edges and `Real.exp 1 * (d + 1) ≤ r ^ (n - 1)`, then `F` admits a weak proper `r`-colouring. -/
theorem hypergraphColorable_of_edge_inter_le_exp {α : Type*} [DecidableEq α]
    {n r d : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hdeg : ∀ e ∈ F, ((F.erase e).filter fun e' => ¬ Disjoint e e').card ≤ d)
    (hcond : Real.exp 1 * ((d : ℝ) + 1) ≤ (r : ℝ) ^ (n - 1)) :
    F.HypergraphColorable r := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let V : Finset α := F.biUnion id
  let A : Finset α → Finset (↥V → Fin r) := fun e =>
    Finset.univ.filter fun f : ↥V → Fin r =>
      ∀ x : ↥V, x.1 ∈ e → ∀ y : ↥V, y.1 ∈ e → f x = f y
  let supp : Finset α → Finset ↥V := fun e =>
    Finset.univ.filter fun x : ↥V => x.1 ∈ e
  have hdep : ∀ e ∈ F, DependsOnlyOn (A e) (supp e) := by
    intro e _ f g hfg
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hf x hx y hy
      rw [← hfg x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩),
          ← hfg y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)]
      exact hf x hx y hy
    · intro hg x hx y hy
      rw [hfg x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩),
          hfg y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)]
      exact hg x hx y hy
  have hdisj_iff : ∀ e ∈ F, ∀ e' ∈ F, Disjoint (supp e) (supp e') ↔ Disjoint e e' := by
    intro e he e' he'
    simp only [Finset.disjoint_left, supp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h x hxe hxe'
      exact @h ⟨x, Finset.mem_biUnion.mpr ⟨e, he, hxe⟩⟩ hxe hxe'
    · intro h x hxe hxe'
      exact @h x.1 hxe hxe'
  have hdeg_supp : ∀ e ∈ F,
      ((F.erase e).filter fun e' => ¬ Disjoint (supp e) (supp e')).card ≤ d := by
    intro e he
    have hEq : ((F.erase e).filter fun e' => ¬ Disjoint (supp e) (supp e')) =
        ((F.erase e).filter fun e' => ¬ Disjoint e e') := by
      ext e'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨he', hnd⟩
        exact ⟨he', fun hd => hnd ((hdisj_iff e he e' (Finset.mem_of_mem_erase he')).mpr hd)⟩
      · rintro ⟨he', hnd⟩
        exact ⟨he', fun hd => hnd ((hdisj_iff e he e' (Finset.mem_of_mem_erase he')).mp hd)⟩
    rw [hEq]
    exact hdeg e he
  set p : ℝ := ((r : ℝ) ^ (n - 1))⁻¹
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp_bound : ∀ e ∈ F, fprob (uniformProb (↥V → Fin r)) (A e) ≤ p := by
    intro e he
    have heV : e ⊆ V := fun x hx => Finset.mem_biUnion.mpr ⟨e, he, hx⟩
    have hne : e.Nonempty := Finset.card_pos.mp (by rw [hunif e he]; omega)
    rw [fprob_monochromatic_eq V e hr heV hne, hunif e he]
  have hlll_cond : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1 := by
    have hpow_pos : (0 : ℝ) < (r : ℝ) ^ (n - 1) := by positivity
    calc Real.exp 1 * p * ((d : ℝ) + 1)
        = (Real.exp 1 * ((d : ℝ) + 1)) * ((r : ℝ) ^ (n - 1))⁻¹ := by simp only [p]; ring
      _ ≤ (r : ℝ) ^ (n - 1) * ((r : ℝ) ^ (n - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hcond (by positivity)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hpow_pos)
  obtain ⟨f, hf⟩ := lovasz_local_lemma_product_symmetric (I := F) (A := A) (supp := supp)
    (p := p) (d := d) (by positivity) hdep hdeg_supp hp_bound hlll_cond
  refine ⟨fun x => if hx : x ∈ V then f ⟨x, hx⟩ else ⟨0, by omega⟩, fun e he => ?_⟩
  have hnot := hf e he
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  push Not at hnot
  obtain ⟨⟨x, hxV⟩, hxe, ⟨y, hyV⟩, hye, hxy⟩ := hnot
  exact ⟨x, hxe, y, hye, by simpa [hxV, hyV] using hxy⟩

/-- **Erdős–Lovász (1975) local Property B theorem (`e · (d + 1) ≤ 2 ^ (n - 1)`):**
if every edge of an `n`-uniform hypergraph `F` (`n ≥ 1`) intersects at most `d` other edges and
`Real.exp 1 * (d + 1) ≤ 2 ^ (n - 1)`, then `F` has Property B. -/
theorem hasPropertyB_of_edge_inter_le_exp {α : Type*} [DecidableEq α]
    {n d : ℕ} (hn : 1 ≤ n)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hdeg : ∀ e ∈ F, ((F.erase e).filter fun e' => ¬ Disjoint e e').card ≤ d)
    (hcond : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ (n - 1)) :
    F.HasPropertyB :=
  (Finset.hypergraphColorable_two_iff F).mp <|
    hypergraphColorable_of_edge_inter_le_exp hn (by decide) hunif hdeg (by simpa using hcond)

/-- **Erdős–Lovász (1975) original `4 · d ≤ 2 ^ (n - 1)` theorem:**
if `n ≥ 2` and every edge of an `n`-uniform hypergraph `F` intersects at most `d` other edges with
`4 * d ≤ 2 ^ (n - 1)`, then `F` has Property B. -/
theorem hasPropertyB_of_edge_inter_le_four {α : Type*} [DecidableEq α]
    {n d : ℕ} (hn : 2 ≤ n)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hdeg : ∀ e ∈ F, ((F.erase e).filter fun e' => ¬ Disjoint e e').card ≤ d)
    (hcond : 4 * d ≤ 2 ^ (n - 1)) :
    F.HasPropertyB := by
  classical
  let V : Finset α := F.biUnion id
  let A : Finset α → Finset (↥V → Fin 2) := fun e =>
    Finset.univ.filter fun f : ↥V → Fin 2 =>
      ∀ x : ↥V, x.1 ∈ e → ∀ y : ↥V, y.1 ∈ e → f x = f y
  let supp : Finset α → Finset ↥V := fun e =>
    Finset.univ.filter fun x : ↥V => x.1 ∈ e
  let Γ : Finset α → Finset (Finset α) := fun e =>
    (F.erase e).filter fun e' => ¬ Disjoint e e'
  have hdep : ∀ e ∈ F, DependsOnlyOn (A e) (supp e) := by
    intro e _ f g hfg
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hf x hx y hy
      rw [← hfg x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩),
          ← hfg y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)]
      exact hf x hx y hy
    · intro hg x hx y hy
      rw [hfg x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩),
          hfg y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)]
      exact hg x hx y hy
  have hdisj_iff : ∀ e ∈ F, ∀ e' ∈ F, Disjoint (supp e) (supp e') ↔ Disjoint e e' := by
    intro e he e' he'
    simp only [Finset.disjoint_left, supp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h x hxe hxe'
      exact @h ⟨x, Finset.mem_biUnion.mpr ⟨e, he, hxe⟩⟩ hxe hxe'
    · intro h x hxe hxe'
      exact @h x.1 hxe hxe'
  set p : ℝ := ((2 : ℝ) ^ (n - 1))⁻¹
  have h2pow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have hnat : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hp1 : p < 1 := by
    rw [show p = ((2 : ℝ) ^ (n - 1))⁻¹ from rfl]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hlll_cond : 4 * p * (d : ℝ) ≤ 1 := by
    have hcondR : 4 * (d : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hcond
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    calc 4 * p * (d : ℝ)
        = (4 * (d : ℝ)) * ((2 : ℝ) ^ (n - 1))⁻¹ := by simp only [p]; ring
      _ ≤ (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (n - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hcondR (by positivity)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
  obtain ⟨f, hf⟩ := lovasz_local_lemma_four (uniformProb_nonneg (↥V → Fin 2))
    (sum_uniformProb (↥V → Fin 2)) (I := F) (A := A) (Γ := Γ) (p := p) (d := d)
    (by positivity) hp1
    (fun e _ => (Finset.filter_subset _ _).trans (Finset.erase_subset e F))
    hdeg
    (fun e he T hTF heT hdisjT => by
      refine fprob_inter_eq_mul_of_dependsOnlyOn_disjoint (hdep e he)
        (dependsOnlyOn_avoidAll fun e' he' => hdep e' (hTF he')) ?_
      rw [Finset.disjoint_biUnion_right]
      intro e' he'T
      rw [hdisj_iff e he e' (hTF he'T)]
      by_contra hnd
      have hne : e' ≠ e := fun h => heT (h ▸ he'T)
      have he'Γ : e' ∈ Γ e := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hTF he'T⟩, hnd⟩
      exact Finset.disjoint_left.mp hdisjT he'T he'Γ)
    (fun e he => by
      have heV : e ⊆ V := fun x hx => Finset.mem_biUnion.mpr ⟨e, he, hx⟩
      have hne : e.Nonempty := Finset.card_pos.mp (by rw [hunif e he]; omega)
      have h := fprob_monochromatic_eq V e (r := 2) (by decide) heV hne
      rw [hunif e he] at h
      exact le_of_eq (by simpa [A, p] using h))
    hlll_cond
  refine ⟨fun x => if hx : x ∈ V then f ⟨x, hx⟩ else 0, fun e he => ?_⟩
  have hnot := hf e he
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  push Not at hnot
  obtain ⟨⟨x, hxV⟩, hxe, ⟨y, hyV⟩, hye, hxy⟩ := hnot
  exact ⟨x, hxe, y, hye, by simpa [hxV, hyV] using hxy⟩

/-- **Erdős–Lovász (1975) maximum vertex-degree corollary:**
if every vertex of an `n`-uniform hypergraph `F` (`n ≥ 1`) belongs to at most `Δ` edges and
`Real.exp 1 * (n * (Δ - 1) + 1) ≤ 2 ^ (n - 1)`, then `F` has Property B. -/
theorem hasPropertyB_of_max_degree_le_exp {α : Type*} [DecidableEq α]
    {n Δ : ℕ} (hn : 1 ≤ n)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n)
    (hdegV : ∀ x, (F.filter fun e => x ∈ e).card ≤ Δ)
    (hcond : Real.exp 1 * ((n * (Δ - 1) : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ (n - 1)) :
    F.HasPropertyB := by
  refine hasPropertyB_of_edge_inter_le_exp hn hunif (d := n * (Δ - 1)) ?_ hcond
  intro e he
  have hsub : ((F.erase e).filter fun e' => ¬ Disjoint e e') ⊆
      e.biUnion fun x => (F.erase e).filter fun e' => x ∈ e' := by
    intro e' he'
    obtain ⟨he'1, he'2⟩ := Finset.mem_filter.mp he'
    obtain ⟨x, hxe, hxe'⟩ := Finset.not_disjoint_iff.mp he'2
    exact Finset.mem_biUnion.mpr ⟨x, hxe, Finset.mem_filter.mpr ⟨he'1, hxe'⟩⟩
  have hcard_x : ∀ x ∈ e, ((F.erase e).filter fun e' => x ∈ e').card ≤ Δ - 1 := by
    intro x hxe
    have hEq : ((F.erase e).filter fun e' => x ∈ e') = (F.filter fun e' => x ∈ e').erase e := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hxe⟩)]
    have hle := hdegV x
    omega
  calc ((F.erase e).filter fun e' => ¬ Disjoint e e').card
      ≤ (e.biUnion fun x => (F.erase e).filter fun e' => x ∈ e').card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ e, ((F.erase e).filter fun e' => x ∈ e').card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ e, (Δ - 1) := Finset.sum_le_sum hcard_x
    _ = e.card * (Δ - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = n * (Δ - 1) := by rw [hunif e he]

end PropertyBNumber
