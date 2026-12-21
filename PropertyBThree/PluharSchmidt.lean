module

public import PropertyBThree.Erdos1964
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm

/-!
# Pluhár (2009) and Schmidt (1964) Lower Bounds on $m(n)$

This module formalizes András Pluhár's (2009) random-order greedy colouring proof and derives
both Pluhár's $\Omega(n^{1/4} 2^n)$ bound and Wolfgang M. Schmidt's (1964) bound
$m(n) > \frac{n}{n + 4} 2^n$ as direct corollaries:

- **Exact finite Pluhár (2009) bound (`hasPropertyB_of_card_mul_pred_lt`, `pluhar_exact_bound`):**
  for every $n \ge 2$, any $n$-uniform hypergraph $F$ with
  $|F|(|F| - 1) < n \binom{2n - 1}{n}$ has Property B; consequently,
  $$n \binom{2n - 1}{n} \le m(n)(m(n) - 1) \qquad (n \ge 2),$$
  and $n \binom{2n - 1}{n} \le m(n)^2$ for all $n \ge 1$.
- **Pluhár (2009) real & asymptotic lower bound (`pluhar_lower_bound`, `pluhar_isBigO`):**
  $$\frac{1}{2} n^{1/4} 2^n \le m(n) \quad (\forall n \ge 1), \qquad m(n) = \Omega(n^{1/4} 2^n).$$
- **Schmidt (1964) lower bound (`schmidt_1964_lower_bound`):**
  $$\frac{n}{n + 4} 2^n < m(n) \qquad (\forall n \ge 1).$$
- **Concrete finite lower bounds (`thirteen_le_propertyBNumber_four`, `twenty_six_le_propertyBNumber_five`):**
  $m(4) \ge 13$ and $m(5) \ge 26$.
-/

@[expose] public section

open Filter Asymptotics

namespace PropertyBNumber

/-- Central binomial lower bound: `4 ^ (2 * n) ≤ 4 * n * ((2 * n).choose n) ^ 2` for all `n ≥ 1`. -/
theorem four_pow_le_four_mul_central_choose_sq {n : ℕ} (hn : 1 ≤ n) :
    4 ^ (2 * n) ≤ 4 * n * ((2 * n).choose n) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
        have h := (Nat.choose_symm (by omega : k ≤ 2 * k + 1)).symm
        have hsub : 2 * k + 1 - k = k + 1 := by omega
        rwa [hsub] at h
      have hpascal : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
        have hp := Nat.choose_succ_succ (2 * k + 1) k
        simp only [Nat.succ_eq_add_one] at hp
        have h22 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [h22, hsymm] at hp
        omega
      have hstep_choose : (2 * k + 1) * (2 * k).choose k = (k + 1) * (2 * k + 1).choose (k + 1) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
        have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * k + 1)
        have hsub1 : 2 * k - k = k := by omega
        have hsub2 : 2 * k + 1 - (k + 1) = k := by omega
        rw [hsub1] at h1
        rw [hsub2, Nat.factorial_succ k] at h2
        have hf : (2 * k + 1).factorial = (2 * k + 1) * (2 * k).factorial :=
          Nat.factorial_succ (2 * k)
        have heq : ((2 * k + 1) * (2 * k).choose k) * (k.factorial * k.factorial) =
            ((k + 1) * (2 * k + 1).choose (k + 1)) * (k.factorial * k.factorial) := by
          calc ((2 * k + 1) * (2 * k).choose k) * (k.factorial * k.factorial)
              = (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by ring
            _ = (2 * k + 1) * (2 * k).factorial := by rw [h1]
            _ = (2 * k + 1).factorial := hf.symm
            _ = (2 * k + 1).choose (k + 1) * ((k + 1) * k.factorial) * k.factorial := h2.symm
            _ = ((k + 1) * (2 * k + 1).choose (k + 1)) * (k.factorial * k.factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right
          (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)) heq
      have hrec : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h2, hpascal]
        linarith
      have hsq : (k + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1)) ^ 2 =
          4 * (2 * k + 1) ^ 2 * ((2 * k).choose k) ^ 2 := by
        calc (k + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1)) ^ 2
            = ((k + 1) * (2 * (k + 1)).choose (k + 1)) ^ 2 := (mul_pow _ _ 2).symm
          _ = (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 := by rw [hrec]
          _ = 4 * (2 * k + 1) ^ 2 * ((2 * k).choose k) ^ 2 := by ring
      have h4pow : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by
        have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h2, pow_add]
        norm_num
        ring
      have hmul : (k + 1) * 4 ^ (2 * (k + 1)) ≤
          (k + 1) * (4 * (k + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) := by
        calc (k + 1) * 4 ^ (2 * (k + 1))
            = 16 * (k + 1) * 4 ^ (2 * k) := by rw [h4pow]; ring
          _ ≤ 16 * (k + 1) * (4 * k * ((2 * k).choose k) ^ 2) :=
                Nat.mul_le_mul_left _ ih
          _ = 16 * (4 * k * (k + 1)) * ((2 * k).choose k) ^ 2 := by ring
          _ ≤ 16 * (2 * k + 1) ^ 2 * ((2 * k).choose k) ^ 2 := by
                have hq : 4 * k * (k + 1) ≤ (2 * k + 1) ^ 2 := by nlinarith
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hq)
          _ = 4 * (4 * (2 * k + 1) ^ 2 * ((2 * k).choose k) ^ 2) := by ring
          _ = 4 * ((k + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1)) ^ 2) := by rw [hsq]
          _ = (k + 1) * (4 * (k + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- Half-central binomial identity: `(2 * n).choose n = 2 * (2 * n - 1).choose n` for `n ≥ 1`. -/
theorem choose_two_mul_eq_two_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    (2 * n).choose n = 2 * (2 * n - 1).choose n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h2, h1]
  have hp := Nat.choose_succ_succ (2 * k + 1) k
  simp only [Nat.succ_eq_add_one] at hp
  have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    have h := (Nat.choose_symm (by omega : k ≤ 2 * k + 1)).symm
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rwa [hsub] at h
  omega

/-- Consequence for `(2 * n - 1).choose n`: `4 ^ (2 * n) ≤ 16 * n * ((2 * n - 1).choose n) ^ 2`. -/
theorem four_pow_le_sixteen_mul_choose_sq {n : ℕ} (hn : 1 ≤ n) :
    4 ^ (2 * n) ≤ 16 * n * ((2 * n - 1).choose n) ^ 2 := by
  have h := four_pow_le_four_mul_central_choose_sq hn
  rw [choose_two_mul_eq_two_mul_pred hn] at h
  calc 4 ^ (2 * n) ≤ 4 * n * (2 * (2 * n - 1).choose n) ^ 2 := h
    _ = 16 * n * ((2 * n - 1).choose n) ^ 2 := by ring

open scoped Classical in
/-- Auxiliary strong-recursion definition of Pluhár's greedy `2`-colouring along permutation `π`:
at rank `k < v`, colour vertex `π.symm ⟨k, hk⟩` with `1` iff it is the last vertex (under `π`)
of some edge `e ∈ F` whose earlier vertices were all coloured `0`; otherwise colour it `0`. -/
noncomputable def greedyAux {v : ℕ} (F : Finset (Finset (Fin v))) (π : Equiv.Perm (Fin v)) :
    ℕ → Fin 2 :=
  WellFounded.fix Nat.lt_wfRel.wf fun m rec =>
    if hm : m < v then
      if ∃ e ∈ F, π.symm ⟨m, hm⟩ ∈ e ∧
          (∀ u ∈ e, (π u).val ≤ m) ∧
          (∀ u ∈ e, (hu : (π u).val < m) → rec (π u).val hu = 0)
      then 1 else 0
    else 0

open scoped Classical in
/-- Unfolding equation for `greedyAux`. -/
theorem greedyAux_eq {v : ℕ} (F : Finset (Finset (Fin v))) (π : Equiv.Perm (Fin v)) (k : ℕ) :
    greedyAux F π k =
      if hk : k < v then
        if ∃ e ∈ F, π.symm ⟨k, hk⟩ ∈ e ∧
            (∀ u ∈ e, (π u).val ≤ k) ∧
            (∀ u ∈ e, (π u).val < k → greedyAux F π (π u).val = 0)
        then 1 else 0
      else 0 := by
  unfold greedyAux
  rw [WellFounded.fix_eq]

/-- Pluhár's greedy `2`-colouring of `Fin v` along vertex ordering `π`. -/
noncomputable def greedyColor {v : ℕ} (F : Finset (Finset (Fin v))) (π : Equiv.Perm (Fin v))
    (u : Fin v) : Fin 2 :=
  greedyAux F π (π u).val

/-- Under Pluhár's greedy colouring, no nonempty edge can be monochromatic of colour `0`. -/
theorem greedyColor_not_all_zero {v : ℕ} {F : Finset (Finset (Fin v))} (π : Equiv.Perm (Fin v))
    {e : Finset (Fin v)} (he : e ∈ F) (hne : e.Nonempty) :
    ∃ u ∈ e, greedyColor F π u = 1 := by
  classical
  obtain ⟨x, hxe, hxmax⟩ := Finset.exists_max_image e (fun u => (π u).val) hne
  by_contra hno1
  push Not at hno1
  have hall0 : ∀ u ∈ e, greedyColor F π u = 0 := by
    intro u hu
    have hfin2 : ∀ c : Fin 2, c ≠ 1 → c = 0 := by decide
    exact hfin2 _ (hno1 u hu)
  have hfx0 : greedyAux F π (π x).val = 0 := hall0 x hxe
  rw [greedyAux_eq] at hfx0
  have hcond : ∃ e' ∈ F, π.symm ⟨(π x).val, (π x).isLt⟩ ∈ e' ∧
      (∀ u ∈ e', (π u).val ≤ (π x).val) ∧
      (∀ u ∈ e', (π u).val < (π x).val → greedyAux F π (π u).val = 0) :=
    ⟨e, he, by simpa using hxe, hxmax, fun u hu _ => hall0 u hu⟩
  simp only [(π x).isLt, ↓reduceDIte, hcond, ↓reduceIte] at hfx0
  exact absurd hfx0 (by decide)

/-- If Pluhár's greedy colouring along `π` makes an edge `f ∈ F` monochromatic of colour `1`,
then there exists `e ∈ F` such that `e ∩ f` is a singleton and `∀ a ∈ e, ∀ b ∈ f, π a ≤ π b`. -/
theorem exists_bad_pair_of_greedyColor_all_one {v : ℕ} {F : Finset (Finset (Fin v))}
    (π : Equiv.Perm (Fin v)) {f : Finset (Fin v)} (hne : f.Nonempty)
    (hall1 : ∀ w ∈ f, greedyColor F π w = 1) :
    ∃ e ∈ F, (e ∩ f).card = 1 ∧ ∀ a ∈ e, ∀ b ∈ f, π a ≤ π b := by
  classical
  obtain ⟨x, hxf, hxmin⟩ := Finset.exists_min_image f (fun u => (π u).val) hne
  have hfx1 : greedyAux F π (π x).val = 1 := hall1 x hxf
  rw [greedyAux_eq] at hfx1
  simp only [(π x).isLt, ↓reduceDIte] at hfx1
  split_ifs at hfx1 with hcond
  · obtain ⟨e, he, hxe', hle, -⟩ := hcond
    have hxe : x ∈ e := by simpa using hxe'
    have hinter : e ∩ f = {x} := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hye, hyf⟩
        have h1 : (π y).val ≤ (π x).val := hle y hye
        have h2 : (π x).val ≤ (π y).val := hxmin y hyf
        exact π.injective (Fin.ext (le_antisymm h1 h2))
      · rintro rfl
        exact ⟨hxe, hxf⟩
    refine ⟨e, he, by rw [hinter, Finset.card_singleton], fun a ha b hb => ?_⟩
    exact Fin.le_iff_val_le_val.mpr (le_trans (hle a ha) (hxmin b hb))
  · exact absurd hfx1 (by decide)

/-- Double-counting permutation bound for a fixed pair `(e, f)` of `n`-edges intersecting in a
single vertex: `n * C(2n - 1, n) * |{π | ∀ a ∈ e, ∀ b ∈ f, π a ≤ π b}| = v!`. -/
theorem card_badPerm_eq {v n : ℕ} (hn : 1 ≤ n) {e f : Finset (Fin v)}
    (he : e.card = n) (hf : f.card = n) (hinter : (e ∩ f).card = 1) :
    n * (2 * n - 1).choose n *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin v) => ∀ a ∈ e, ∀ b ∈ f, π a ≤ π b)).card =
      v.factorial := by
  classical
  obtain ⟨x, hinter_eq⟩ := Finset.card_eq_one.mp hinter
  have hx_inter : x ∈ e ∩ f := by rw [hinter_eq]; simp
  have hxe : x ∈ e := (Finset.mem_inter.mp hx_inter).1
  have hxf : x ∈ f := (Finset.mem_inter.mp hx_inter).2
  set U : Finset (Fin v) := e ∪ f
  have hU_card : U.card = 2 * n - 1 := by
    have h := Finset.card_union_add_card_inter e f
    change U.card + (e ∩ f).card = e.card + f.card at h
    rw [he, hf, hinter] at h
    omega
  let e' : Finset (Fin v) := e.erase x
  let f' : Finset (Fin v) := f.erase x
  have he'_card : e'.card = n - 1 := by rw [Finset.card_erase_of_mem hxe, he]
  have hf'_card : f'.card = n - 1 := by rw [Finset.card_erase_of_mem hxf, hf]
  have hdisj_ef : Disjoint e' f' := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hynx : y ≠ x := Finset.ne_of_mem_erase hy1
    have hyint : y ∈ e ∩ f := Finset.mem_inter.mpr
      ⟨Finset.mem_of_mem_erase hy1, Finset.mem_of_mem_erase hy2⟩
    rw [hinter_eq, Finset.mem_singleton] at hyint
    exact hynx hyint
  let badPerm : Finset (Equiv.Perm (Fin v)) :=
    Finset.univ.filter (fun π => ∀ a ∈ e, ∀ b ∈ f, π a ≤ π b)
  let extPerm (σ : Equiv.Perm ↥U) : Equiv.Perm (Fin v) :=
    { toFun := fun u => if hu : u ∈ U then (σ ⟨u, hu⟩).1 else u
      invFun := fun u => if hu : u ∈ U then (σ.symm ⟨u, hu⟩).1 else u
      left_inv := fun u => by by_cases hu : u ∈ U <;> simp [hu]
      right_inv := fun u => by by_cases hu : u ∈ U <;> simp [hu] }
  -- Side 1: fixing `σ` and summing over `π` gives `(2n - 1)! * |badPerm|`.
  have hside1 :
      (∑ σ : Equiv.Perm ↥U, ∑ π : Equiv.Perm (Fin v),
        if π * extPerm σ ∈ badPerm then 1 else 0) =
      (2 * n - 1).factorial * badPerm.card := by
    have hinner : ∀ σ : Equiv.Perm ↥U,
        (∑ π : Equiv.Perm (Fin v), if π * extPerm σ ∈ badPerm then 1 else 0) = badPerm.card := by
      intro σ
      rw [Fintype.sum_equiv (Equiv.mulRight (extPerm σ))
        (fun π => if π * extPerm σ ∈ badPerm then 1 else 0)
        (fun π => if π ∈ badPerm then 1 else 0) (fun _ => rfl)]
      rw [← Finset.card_filter]
      congr 1; ext π; simp
    rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_coe, hU_card, smul_eq_mul]
  -- Side 2: fixing `π` and counting `σ : Equiv.Perm ↥U` gives `(n - 1)! * (n - 1)!`.
  have hinner2 : ∀ π : Equiv.Perm (Fin v),
      (∑ σ : Equiv.Perm ↥U, if π * extPerm σ ∈ badPerm then 1 else 0) =
        (n - 1).factorial * (n - 1).factorial := by
    intro π
    let S : Finset (Fin v) := U.image π
    have hS_card : S.card = 2 * n - 1 := by
      rw [Finset.card_image_of_injective U π.injective, hU_card]
    let ordS : Fin (2 * n - 1) ≃o ↥S := S.orderIsoOfFin hS_card
    let rank : ↥U ≃ Fin (2 * n - 1) :=
      { toFun := fun u => ordS.symm ⟨π u.1, Finset.mem_image_of_mem π u.2⟩
        invFun := fun i =>
          ⟨π.symm (ordS i).1, by
            obtain ⟨u, hu, hπu⟩ := Finset.mem_image.mp (ordS i).2
            rw [← hπu, Equiv.symm_apply_apply]; exact hu⟩
        left_inv := fun u => by
          apply Subtype.ext
          dsimp only
          have h := ordS.apply_symm_apply ⟨π u.1, Finset.mem_image_of_mem π u.2⟩
          have hval : (ordS (ordS.symm ⟨π u.1, Finset.mem_image_of_mem π u.2⟩)).1 = π u.1 :=
            congr_arg Subtype.val h
          rw [hval, Equiv.symm_apply_apply]
        right_inv := fun i => by
          dsimp only
          have hmem : π (π.symm (ordS i).1) = (ordS i).1 := Equiv.apply_symm_apply π _
          have hsub : (⟨π (π.symm (ordS i).1),
              Finset.mem_image_of_mem π (by
                obtain ⟨u, hu, hπu⟩ := Finset.mem_image.mp (ordS i).2
                rw [← hπu, Equiv.symm_apply_apply]; exact hu)⟩ : ↥S) = ordS i :=
            Subtype.ext hmem
          rw [hsub, ordS.symm_apply_apply] }
    have hrank_le : ∀ u w : ↥U, π u.1 ≤ π w.1 ↔ rank u ≤ rank w := by
      intro u w
      change (⟨π u.1, Finset.mem_image_of_mem π u.2⟩ : ↥S) ≤
          ⟨π w.1, Finset.mem_image_of_mem π w.2⟩ ↔
          ordS.symm ⟨π u.1, Finset.mem_image_of_mem π u.2⟩ ≤
          ordS.symm ⟨π w.1, Finset.mem_image_of_mem π w.2⟩
      exact (OrderIso.le_iff_le ordS.symm).symm
    let goodBij : Finset (↥U ≃ Fin (2 * n - 1)) :=
      Finset.univ.filter (fun τ => ∀ a : ↥U, a.1 ∈ e → ∀ b : ↥U, b.1 ∈ f → τ a ≤ τ b)
    have hsum_bij :
        (∑ σ : Equiv.Perm ↥U, if π * extPerm σ ∈ badPerm then 1 else 0) = goodBij.card := by
      let compRank : Equiv.Perm ↥U ≃ (↥U ≃ Fin (2 * n - 1)) :=
        { toFun := fun σ => σ.trans rank
          invFun := fun τ => τ.trans rank.symm
          left_inv := fun σ => by ext u; simp
          right_inv := fun τ => by ext u; simp }
      rw [Fintype.sum_equiv compRank _ (fun τ => if τ ∈ goodBij then 1 else 0)]
      · rw [← Finset.card_filter]; congr 1; ext τ; simp
      · intro σ
        congr 1
        apply propext
        simp only [badPerm, goodBij, Finset.mem_filter, Finset.mem_univ, true_and, compRank,
          Equiv.coe_fn_mk, Equiv.trans_apply]
        constructor
        · intro h a ha b hb
          have hle := h a.1 ha b.1 hb
          have haU : a.1 ∈ U := a.2
          have hbU : b.1 ∈ U := b.2
          have h1 : (π * extPerm σ) a.1 = π (σ a).1 := by
            simp [Equiv.Perm.mul_apply, extPerm, haU]
          have h2 : (π * extPerm σ) b.1 = π (σ b).1 := by
            simp [Equiv.Perm.mul_apply, extPerm, hbU]
          rw [h1, h2] at hle
          exact (hrank_le (σ a) (σ b)).mp hle
        · intro h a ha b hb
          have haU : a ∈ U := Finset.mem_union_left f ha
          have hbU : b ∈ U := Finset.mem_union_right e hb
          have hle := h ⟨a, haU⟩ ha ⟨b, hbU⟩ hb
          have h1 : (π * extPerm σ) a = π (σ ⟨a, haU⟩).1 := by
            simp [Equiv.Perm.mul_apply, extPerm, haU]
          have h2 : (π * extPerm σ) b = π (σ ⟨b, hbU⟩).1 := by
            simp [Equiv.Perm.mul_apply, extPerm, hbU]
          rw [h1, h2]
          exact (hrank_le _ _).mpr hle
    -- Characterize `τ ∈ goodBij` as a pair of bijections `(↥e' ≃ Fin (n - 1)) × (↥f' ≃ Fin (n - 1))`.
    have hchar : ∀ τ : ↥U ≃ Fin (2 * n - 1), τ ∈ goodBij ↔
        (τ ⟨x, Finset.mem_union_left f hxe⟩).val = n - 1 ∧
        (∀ a : ↥U, a.1 ∈ e' → (τ a).val < n - 1) ∧
        (∀ b : ↥U, b.1 ∈ f' → n - 1 < (τ b).val) := by
      intro τ
      simp only [goodBij, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        set k := (τ ⟨x, Finset.mem_union_left f hxe⟩).val
        have hlt_e : ∀ a : ↥U, a.1 ∈ e' → (τ a).val < k := by
          intro a ha
          have hae : a.1 ∈ e := Finset.mem_of_mem_erase ha
          have hanx : a ≠ ⟨x, Finset.mem_union_left f hxe⟩ := fun heq =>
            Finset.ne_of_mem_erase ha (congr_arg Subtype.val heq)
          have hle : (τ a).val ≤ k := Fin.le_iff_val_le_val.mp (h a hae ⟨x, _⟩ hxf)
          have hne : (τ a).val ≠ k := fun heq => hanx (τ.injective (Fin.ext heq))
          omega
        have hgt_f : ∀ b : ↥U, b.1 ∈ f' → k < (τ b).val := by
          intro b hb
          have hbf : b.1 ∈ f := Finset.mem_of_mem_erase hb
          have hbnx : b ≠ ⟨x, Finset.mem_union_left f hxe⟩ := fun heq =>
            Finset.ne_of_mem_erase hb (congr_arg Subtype.val heq)
          have hle : k ≤ (τ b).val := Fin.le_iff_val_le_val.mp (h ⟨x, _⟩ hxe b hbf)
          have hne : k ≠ (τ b).val := fun heq => hbnx (τ.injective (Fin.ext heq)).symm
          omega
        have hk_ge : n - 1 ≤ k := by
          let img := e'.attach.image fun a => (τ ⟨a.1, Finset.mem_union_left f (Finset.mem_of_mem_erase a.2)⟩).val
          have hsub : img ⊆ Finset.range k := by
            intro m hm
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_range.mpr (hlt_e _ a.2)
          have hinj : Function.Injective (fun a : {a // a ∈ e'} =>
              (τ ⟨a.1, Finset.mem_union_left f (Finset.mem_of_mem_erase a.2)⟩).val) := by
            intro a₁ a₂ heq
            exact Subtype.ext (congr_arg (Subtype.val : ↥U → Fin v) (τ.injective (Fin.ext heq)))
          calc n - 1 = e'.card := he'_card.symm
            _ = img.card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
            _ ≤ (Finset.range k).card := Finset.card_le_card hsub
            _ = k := Finset.card_range k
        have hk_le : k ≤ n - 1 := by
          let img := f'.attach.image fun b =>
            (τ ⟨b.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b.2)⟩).val - (k + 1)
          have hsub : img ⊆ Finset.range (2 * n - 1 - (k + 1)) := by
            intro m hm
            obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hm
            have hlt1 := (τ ⟨b.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b.2)⟩).isLt
            have hgt1 := hgt_f ⟨b.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b.2)⟩ b.2
            exact Finset.mem_range.mpr (by omega)
          have hinj : Function.Injective (fun b : {b // b ∈ f'} =>
              (τ ⟨b.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b.2)⟩).val - (k + 1)) := by
            intro b₁ b₂ heq
            have h1 := hgt_f ⟨b₁.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₁.2)⟩ b₁.2
            have h2 := hgt_f ⟨b₂.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₂.2)⟩ b₂.2
            have hval : (τ ⟨b₁.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₁.2)⟩).val =
                (τ ⟨b₂.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₂.2)⟩).val := by
              dsimp only at heq; omega
            have heqU : (⟨b₁.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₁.2)⟩ : ↥U) =
                ⟨b₂.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₂.2)⟩ :=
              τ.injective (Fin.ext hval)
            exact Subtype.ext (congr_arg (Subtype.val : ↥U → Fin v) heqU)
          have hcard_le : n - 1 ≤ 2 * n - 1 - (k + 1) := by
            calc n - 1 = f'.card := hf'_card.symm
              _ = img.card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
              _ ≤ (Finset.range (2 * n - 1 - (k + 1))).card := Finset.card_le_card hsub
              _ = 2 * n - 1 - (k + 1) := Finset.card_range _
          omega
        have hk_eq : k = n - 1 := le_antisymm hk_le hk_ge
        exact ⟨hk_eq, fun a ha => hk_eq ▸ hlt_e a ha, fun b hb => hk_eq ▸ hgt_f b hb⟩
      · rintro ⟨hxk, he_lt, hf_gt⟩ a ha b hb
        apply Fin.le_iff_val_le_val.mpr
        have ha_le : (τ a).val ≤ n - 1 := by
          by_cases hax : a.1 = x
          · have : a = ⟨x, Finset.mem_union_left f hxe⟩ := Subtype.ext hax
            rw [this, hxk]
          · exact le_of_lt (he_lt a (Finset.mem_erase.mpr ⟨hax, ha⟩))
        have hb_ge : n - 1 ≤ (τ b).val := by
          by_cases hbx : b.1 = x
          · have : b = ⟨x, Finset.mem_union_left f hxe⟩ := Subtype.ext hbx
            rw [this, hxk]
          · exact le_of_lt (hf_gt b (Finset.mem_erase.mpr ⟨hbx, hb⟩))
        exact le_trans ha_le hb_ge
    let Φ : {τ : ↥U ≃ Fin (2 * n - 1) // τ ∈ goodBij} ≃
        (↥e' ≃ Fin (n - 1)) × (↥f' ≃ Fin (n - 1)) :=
      { toFun := fun ⟨τ, hτ⟩ =>
          let hc := (hchar τ).mp hτ
          let g₁ : ↥e' → Fin (n - 1) := fun a =>
            ⟨(τ ⟨a.1, Finset.mem_union_left f (Finset.mem_of_mem_erase a.2)⟩).val,
              hc.2.1 _ a.2⟩
          let g₂ : ↥f' → Fin (n - 1) := fun b =>
            ⟨(τ ⟨b.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b.2)⟩).val - n, by
              have hgt := hc.2.2 ⟨b.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b.2)⟩ b.2
              have hlt := (τ ⟨b.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b.2)⟩).isLt
              omega⟩
          have hg₁_inj : Function.Injective g₁ := fun a₁ a₂ heq => by
            have hval : (τ ⟨a₁.1, Finset.mem_union_left f (Finset.mem_of_mem_erase a₁.2)⟩).val =
                (τ ⟨a₂.1, Finset.mem_union_left f (Finset.mem_of_mem_erase a₂.2)⟩).val :=
              congr_arg (Fin.val : Fin (n - 1) → ℕ) heq
            have h1 : (⟨a₁.1, Finset.mem_union_left f (Finset.mem_of_mem_erase a₁.2)⟩ : ↥U) =
                ⟨a₂.1, Finset.mem_union_left f (Finset.mem_of_mem_erase a₂.2)⟩ :=
              τ.injective (Fin.ext hval)
            exact Subtype.ext (congr_arg (Subtype.val : ↥U → Fin v) h1)
          have hg₂_inj : Function.Injective g₂ := fun b₁ b₂ heq => by
            have h1 := hc.2.2 ⟨b₁.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₁.2)⟩ b₁.2
            have h2 := hc.2.2 ⟨b₂.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₂.2)⟩ b₂.2
            have hval : (τ ⟨b₁.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₁.2)⟩).val =
                (τ ⟨b₂.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₂.2)⟩).val := by
              have := congr_arg Fin.val heq; dsimp [g₂] at this; omega
            have heqU : (⟨b₁.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₁.2)⟩ : ↥U) =
                ⟨b₂.1, Finset.mem_union_right e (Finset.mem_of_mem_erase b₂.2)⟩ :=
              τ.injective (Fin.ext hval)
            exact Subtype.ext (congr_arg (Subtype.val : ↥U → Fin v) heqU)
          (Equiv.ofBijective g₁ ((Fintype.bijective_iff_injective_and_card g₁).mpr
            ⟨hg₁_inj, by rw [Fintype.card_coe, he'_card, Fintype.card_fin]⟩),
           Equiv.ofBijective g₂ ((Fintype.bijective_iff_injective_and_card g₂).mpr
            ⟨hg₂_inj, by rw [Fintype.card_coe, hf'_card, Fintype.card_fin]⟩))
        invFun := fun ⟨τ₁, τ₂⟩ =>
          let fwd : ↥U → Fin (2 * n - 1) := fun u =>
            if hu1 : u.1 ∈ e' then ⟨(τ₁ ⟨u.1, hu1⟩).val, by have := (τ₁ ⟨u.1, hu1⟩).isLt; omega⟩
            else if hu2 : u.1 = x then ⟨n - 1, by omega⟩
            else
              have huf' : u.1 ∈ f' := by
                rcases Finset.mem_union.mp u.2 with hue | huf
                · exact absurd (Finset.mem_erase.mpr ⟨hu2, hue⟩) hu1
                · exact Finset.mem_erase.mpr ⟨hu2, huf⟩
              ⟨n + (τ₂ ⟨u.1, huf'⟩).val, by have := (τ₂ ⟨u.1, huf'⟩).isLt; omega⟩
          let bwd : Fin (2 * n - 1) → ↥U := fun i =>
            if hi1 : i.val < n - 1 then
              ⟨(τ₁.symm ⟨i.val, hi1⟩).1,
                Finset.mem_union_left f (Finset.mem_of_mem_erase (τ₁.symm ⟨i.val, hi1⟩).2)⟩
            else if hi2 : i.val = n - 1 then
              ⟨x, Finset.mem_union_left f hxe⟩
            else
              ⟨(τ₂.symm ⟨i.val - n, by have := i.isLt; omega⟩).1,
                Finset.mem_union_right e
                  (Finset.mem_of_mem_erase (τ₂.symm ⟨i.val - n, by have := i.isLt; omega⟩).2)⟩
          let τ : ↥U ≃ Fin (2 * n - 1) :=
            { toFun := fwd
              invFun := bwd
              left_inv := fun u => by
                apply Subtype.ext
                dsimp only [fwd, bwd]
                by_cases hu1 : u.1 ∈ e'
                · simp only [hu1, ↓reduceDIte]
                  have hlt : (τ₁ ⟨u.1, hu1⟩).val < n - 1 := (τ₁ ⟨u.1, hu1⟩).isLt
                  simp only [hlt, ↓reduceDIte]
                  have := congr_arg Subtype.val (τ₁.symm_apply_apply ⟨u.1, hu1⟩)
                  exact this
                · by_cases hu2 : u.1 = x
                  · have hxe' : x ∉ e' := Finset.notMem_erase x e
                    simp [hu2, hxe']
                  · simp only [hu1, hu2, ↓reduceDIte]
                    have huf' : u.1 ∈ f' := by
                      rcases Finset.mem_union.mp u.2 with hue | huf
                      · exact absurd (Finset.mem_erase.mpr ⟨hu2, hue⟩) hu1
                      · exact Finset.mem_erase.mpr ⟨hu2, huf⟩
                    have hnot1 : ¬ (n + (τ₂ ⟨u.1, huf'⟩).val < n - 1) := by omega
                    have hnot2 : ¬ (n + (τ₂ ⟨u.1, huf'⟩).val = n - 1) := by omega
                    simp only [hnot1, hnot2, ↓reduceDIte]
                    have hsub : n + (τ₂ ⟨u.1, huf'⟩).val - n = (τ₂ ⟨u.1, huf'⟩).val := by omega
                    have hfin : (⟨n + (τ₂ ⟨u.1, huf'⟩).val - n, by have := (τ₂ ⟨u.1, huf'⟩).isLt; omega⟩ :
                        Fin (n - 1)) = τ₂ ⟨u.1, huf'⟩ := Fin.ext hsub
                    rw [hfin]
                    exact congr_arg Subtype.val (τ₂.symm_apply_apply ⟨u.1, huf'⟩)
              right_inv := fun i => by
                apply Fin.ext
                dsimp only [fwd, bwd]
                by_cases hi1 : i.val < n - 1
                · simp only [hi1, ↓reduceDIte, (τ₁.symm ⟨i.val, hi1⟩).2]
                  exact congr_arg Fin.val (τ₁.apply_symm_apply ⟨i.val, hi1⟩)
                · by_cases hi2 : i.val = n - 1
                  · have hxe' : x ∉ e' := Finset.notMem_erase x e
                    simp [hi2, hxe']
                  · simp only [hi1, hi2, ↓reduceDIte]
                    have hmemf' := (τ₂.symm ⟨i.val - n, by have := i.isLt; omega⟩).2
                    have hnot_e' : (τ₂.symm ⟨i.val - n, by have := i.isLt; omega⟩).1 ∉ e' :=
                      fun h => Finset.disjoint_left.mp hdisj_ef h hmemf'
                    have hnot_x : (τ₂.symm ⟨i.val - n, by have := i.isLt; omega⟩).1 ≠ x :=
                      Finset.ne_of_mem_erase hmemf'
                    simp only [hnot_e', hnot_x, ↓reduceDIte]
                    have hsub_eq :
                        (⟨(τ₂.symm ⟨i.val - n, by have := i.isLt; omega⟩).1, hmemf'⟩ : ↥f') =
                          τ₂.symm ⟨i.val - n, by have := i.isLt; omega⟩ := Subtype.ext rfl
                    have hval : (τ₂ ⟨(τ₂.symm ⟨i.val - n, by have := i.isLt; omega⟩).1, hmemf'⟩).val =
                        i.val - n := by
                      rw [hsub_eq]
                      exact congr_arg Fin.val
                        (τ₂.apply_symm_apply ⟨i.val - n, by have := i.isLt; omega⟩)
                    omega }
          ⟨τ, (hchar τ).mpr ⟨by
            have hxe' : x ∉ e' := Finset.notMem_erase x e
            simp [τ, fwd, hxe'],
            fun a ha => by
              simp only [τ, fwd, Equiv.coe_fn_mk, ha, ↓reduceDIte]
              exact (τ₁ ⟨a.1, ha⟩).isLt,
            fun b hb => by
              have hbe' : b.1 ∉ e' := fun h => Finset.disjoint_left.mp hdisj_ef h hb
              have hbx : b.1 ≠ x := Finset.ne_of_mem_erase hb
              simp only [τ, fwd, Equiv.coe_fn_mk, hbe', hbx, ↓reduceDIte]
              omega⟩⟩
        left_inv := fun ⟨τ, hτ⟩ => by
          apply Subtype.ext
          ext u
          have hc := (hchar τ).mp hτ
          by_cases hu1 : u.1 ∈ e'
          · simp [hu1]
          · by_cases hu2 : u.1 = x
            · have hu_eq : u = ⟨x, Finset.mem_union_left f hxe⟩ := Subtype.ext hu2
              have hxe' : x ∉ e' := Finset.notMem_erase x e
              simp only [hu_eq, hxe', ↓reduceDIte, Equiv.coe_fn_mk, hc.1]
            · have huf' : u.1 ∈ f' := by
                rcases Finset.mem_union.mp u.2 with hue | huf
                · exact absurd (Finset.mem_erase.mpr ⟨hu2, hue⟩) hu1
                · exact Finset.mem_erase.mpr ⟨hu2, huf⟩
              have hu_eq :
                  (⟨u.1, Finset.mem_union_right e (Finset.mem_of_mem_erase huf')⟩ : ↥U) = u :=
                Subtype.ext rfl
              have hgt := hc.2.2 u huf'
              simp only [hu1, hu2, ↓reduceDIte, Equiv.coe_fn_mk, Equiv.ofBijective_apply, hu_eq]
              omega
        right_inv := fun ⟨τ₁, τ₂⟩ => by
          apply Prod.ext
          · ext a
            simp
          · ext b
            have hbe' : b.1 ∉ e' := fun h => Finset.disjoint_left.mp hdisj_ef h b.2
            have hbx : b.1 ≠ x := Finset.ne_of_mem_erase b.2
            simp [hbe', hbx] }
    rw [hsum_bij, ← Fintype.card_coe goodBij, Fintype.card_congr Φ, Fintype.card_prod,
      Fintype.card_equiv (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, he'_card])),
      Fintype.card_equiv (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hf'_card])),
      Fintype.card_coe, Fintype.card_coe, he'_card, hf'_card]
  have hside2 :
      (∑ π : Equiv.Perm (Fin v), ∑ σ : Equiv.Perm ↥U,
        if π * extPerm σ ∈ badPerm then 1 else 0) =
      v.factorial * ((n - 1).factorial * (n - 1).factorial) := by
    rw [Finset.sum_congr rfl fun π _ => hinner2 π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have heq_double : (2 * n - 1).factorial * badPerm.card =
      v.factorial * ((n - 1).factorial * (n - 1).factorial) := by
    rw [← hside1, Finset.sum_comm, hside2]
  have hfact_id : (2 * n - 1).factorial =
      n * (2 * n - 1).choose n * ((n - 1).factorial * (n - 1).factorial) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1) - 1)
    have hsub : 2 * (k + 1) - 1 - (k + 1) = k := by omega
    have hksub : k + 1 - 1 = k := by omega
    rw [hsub, Nat.factorial_succ k] at hch
    rw [hksub]
    linarith
  rw [hfact_id] at heq_double
  have hpos : 0 < (n - 1).factorial * (n - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have heq' : (n * (2 * n - 1).choose n * badPerm.card) *
      ((n - 1).factorial * (n - 1).factorial) =
      v.factorial * ((n - 1).factorial * (n - 1).factorial) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hpos heq'

/-- **Pluhár (2009), exact finite form:** for every `n ≥ 2`, any `n`-uniform family `F` with
`F.card * (F.card - 1) < n * (2 * n - 1).choose n` has Property B. -/
theorem hasPropertyB_of_card_mul_pred_lt {v n : ℕ} (hn : 2 ≤ n)
    {F : Finset (Finset (Fin v))} (hunif : ∀ e ∈ F, e.card = n)
    (hcard : F.card * (F.card - 1) < n * (2 * n - 1).choose n) : F.HasPropertyB := by
  classical
  let pairs : Finset (Finset (Fin v) × Finset (Fin v)) :=
    (F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 1)
  have hpairs_le : pairs.card ≤ F.card * (F.card - 1) := by
    have hsub : pairs ⊆ F.offDiag := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_offDiag.mpr ⟨hp.1.1, hp.1.2, hp.2.1⟩
    calc pairs.card ≤ F.offDiag.card := Finset.card_le_card hsub
      _ = F.card * F.card - F.card := Finset.offDiag_card F
      _ = F.card * (F.card - 1) := by
            cases hc : F.card with
            | zero => simp
            | succ m =>
                have h1 : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
                simp [h1]
  let badPerm (p : Finset (Fin v) × Finset (Fin v)) : Finset (Equiv.Perm (Fin v)) :=
    Finset.univ.filter (fun π => ∀ a ∈ p.1, ∀ b ∈ p.2, π a ≤ π b)
  let B := n * (2 * n - 1).choose n
  have hbad_eq : ∀ p ∈ pairs, B * (badPerm p).card = v.factorial := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact card_badPerm_eq (by omega) (hunif p.1 hp.1.1) (hunif p.2 hp.1.2) hp.2.2
  have hsum : B * (pairs.biUnion badPerm).card ≤ pairs.card * v.factorial := by
    calc B * (pairs.biUnion badPerm).card
        ≤ B * ∑ p ∈ pairs, (badPerm p).card := Nat.mul_le_mul_left B Finset.card_biUnion_le
      _ = ∑ p ∈ pairs, B * (badPerm p).card := by rw [Finset.mul_sum]
      _ = ∑ _p ∈ pairs, v.factorial := Finset.sum_congr rfl hbad_eq
      _ = pairs.card * v.factorial := by simp
  have hlt : (pairs.biUnion badPerm).card < (Finset.univ : Finset (Equiv.Perm (Fin v))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hfact_pos : 0 < v.factorial := Nat.factorial_pos v
    have hlt_mul : pairs.card * v.factorial < B * v.factorial :=
      Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hpairs_le hcard) hfact_pos
    have hB_pos : 0 < B := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    nlinarith
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨greedyColor F π, fun f hf => ?_⟩
  have hfne : f.Nonempty := Finset.card_pos.mp (by rw [hunif f hf]; omega)
  obtain ⟨u, huf, hu1⟩ := greedyColor_not_all_zero π hf hfne
  by_contra hmono
  push Not at hmono
  have hall1 : ∀ w ∈ f, greedyColor F π w = 1 := fun w hw => (hmono w hw u huf).trans hu1
  obtain ⟨e, he, hinter, hord⟩ := exists_bad_pair_of_greedyColor_all_one π hfne hall1
  have hef : e ≠ f := by
    rintro rfl
    rw [Finset.inter_self, hunif e he] at hinter
    omega
  have hpmem : (e, f) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hf⟩, hef, hinter⟩
  have hbad : π ∈ badPerm (e, f) := Finset.mem_filter.mpr ⟨Finset.mem_univ π, hord⟩
  exact hπ (Finset.mem_biUnion.mpr ⟨(e, f), hpmem, hbad⟩)

/-- **Pluhár (2009) exact bound on `m(n)` for `n ≥ 2`:**
`n * C(2n - 1, n) ≤ m(n) * (m(n) - 1)`. -/
theorem pluhar_exact_bound {n : ℕ} (hn : 2 ≤ n) :
    n * (2 * n - 1).choose n ≤ propertyBNumber n * (propertyBNumber n - 1) := by
  obtain ⟨v, A, hc, hB⟩ := Nat.sInf_mem (counterexampleSizes_nonempty (n := n) (by omega))
  by_contra hlt
  have hF_le : (Finset.univ.image A).card ≤ propertyBNumber n := by
    change (Finset.univ.image A).card ≤ sInf (counterexampleSizes n)
    simpa using (Finset.card_image_le
      (s := (Finset.univ : Finset (Fin (sInf (counterexampleSizes n))))) (f := A))
  have hmul_le : (Finset.univ.image A).card * ((Finset.univ.image A).card - 1) ≤
      propertyBNumber n * (propertyBNumber n - 1) :=
    Nat.mul_le_mul hF_le (Nat.sub_le_sub_right hF_le 1)
  refine hB (hasPropertyB_of_card_mul_pred_lt hn (fun e he => ?_)
    (lt_of_le_of_lt hmul_le (Nat.lt_of_not_ge hlt)))
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
  exact hc i

/-- Square form of Pluhár's bound valid for all `n ≥ 1`:
`n * C(2n - 1, n) ≤ m(n) ^ 2`. -/
theorem pluhar_sq_bound {n : ℕ} (hn : 1 ≤ n) :
    n * (2 * n - 1).choose n ≤ (propertyBNumber n) ^ 2 := by
  by_cases h2 : 2 ≤ n
  · have h := pluhar_exact_bound h2
    have hle : propertyBNumber n * (propertyBNumber n - 1) ≤ (propertyBNumber n) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    exact le_trans h hle
  · have hn1 : n = 1 := by omega
    subst hn1
    have h1 := two_pow_pred_le_propertyBNumber (n := 1) (by decide)
    norm_num at h1 ⊢
    nlinarith

/-- Fourth-power integer form of Pluhár (2009):
`n * 2 ^ (4 * n) ≤ 16 * m(n) ^ 4` for all `n ≥ 1`. -/
theorem pluhar_fourth_pow_bound {n : ℕ} (hn : 1 ≤ n) :
    n * (2 ^ n) ^ 4 ≤ 16 * (propertyBNumber n) ^ 4 := by
  have hbin := four_pow_le_sixteen_mul_choose_sq hn
  have hpl := pluhar_sq_bound hn
  have h24 : (2 ^ n) ^ 4 = 4 ^ (2 * n) := by
    calc (2 ^ n) ^ 4 = 2 ^ (n * 4) := (pow_mul 2 n 4).symm
      _ = (2 ^ 2) ^ (2 * n) := by rw [← pow_mul]; congr 1; omega
      _ = 4 ^ (2 * n) := by norm_num
  rw [h24]
  calc n * 4 ^ (2 * n)
      ≤ n * (16 * n * ((2 * n - 1).choose n) ^ 2) := Nat.mul_le_mul_left n hbin
    _ = 16 * (n * (2 * n - 1).choose n) ^ 2 := by ring
    _ ≤ 16 * ((propertyBNumber n) ^ 2) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hpl 2)
    _ = 16 * (propertyBNumber n) ^ 4 := by ring

/-- **Pluhár (2009) explicit real lower bound:**
`(1 / 2) * n ^ (1 / 4) * 2 ^ n ≤ m(n)` for all `n ≥ 1`. -/
theorem pluhar_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ n ≤ (propertyBNumber n : ℝ) := by
  have h4R : (n : ℝ) * ((2 : ℝ) ^ n) ^ 4 ≤ 16 * (propertyBNumber n : ℝ) ^ 4 := by
    exact_mod_cast pluhar_fourth_pow_bound hn
  have hpow4 : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ n) ^ 4 ≤
      (propertyBNumber n : ℝ) ^ 4 := by
    have hrpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    calc ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ n) ^ 4
        = (1 / 2 : ℝ) ^ 4 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * ((2 : ℝ) ^ n) ^ 4 := by ring
      _ = (1 / 16 : ℝ) * ((n : ℝ) * ((2 : ℝ) ^ n) ^ 4) := by rw [hrpow]; ring
      _ ≤ (1 / 16 : ℝ) * (16 * (propertyBNumber n : ℝ) ^ 4) := by linarith
      _ = (propertyBNumber n : ℝ) ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.cast_nonneg _) hpow4

/-- **Asymptotic form of Pluhár (2009):** `m(n) = Ω(n ^ (1 / 4) * 2 ^ n)`. -/
theorem pluhar_isBigO :
    (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ n) =O[atTop]
      (fun n : ℕ => (propertyBNumber n : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith [pluhar_lower_bound hn]

/-- **Schmidt (1964) lower bound (derived for all `n ≥ 1`):**
`(n / (n + 4)) * 2 ^ n < m(n)`. -/
theorem schmidt_1964_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 4)) * (2 : ℝ) ^ n < (propertyBNumber n : ℝ) := by
  have h4 := pluhar_fourth_pow_bound hn
  have hpos_m : 0 < (propertyBNumber n) ^ 4 := by
    have h2 : 1 ≤ propertyBNumber n := le_trans (Nat.one_le_pow _ _ (by decide))
      (two_pow_pred_le_propertyBNumber hn)
    positivity
  have hpoly : 16 * n ^ 3 < (n + 4) ^ 4 := by
    have hexpand : (n + 4) ^ 4 = n ^ 4 + 16 * n ^ 3 + 96 * n ^ 2 + 256 * n + 256 := by ring
    omega
  have hlt4 : (n * 2 ^ n) ^ 4 < ((n + 4) * propertyBNumber n) ^ 4 := by
    calc (n * 2 ^ n) ^ 4
        = n ^ 3 * (n * (2 ^ n) ^ 4) := by ring
      _ ≤ n ^ 3 * (16 * (propertyBNumber n) ^ 4) := Nat.mul_le_mul_left _ h4
      _ = (16 * n ^ 3) * (propertyBNumber n) ^ 4 := by ring
      _ < (n + 4) ^ 4 * (propertyBNumber n) ^ 4 := Nat.mul_lt_mul_of_pos_right hpoly hpos_m
      _ = ((n + 4) * propertyBNumber n) ^ 4 := by ring
  have hlt_nat : n * 2 ^ n < (n + 4) * propertyBNumber n :=
    lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) hlt4
  have hltR : (n : ℝ) * (2 : ℝ) ^ n < ((n : ℝ) + 4) * (propertyBNumber n : ℝ) := by
    exact_mod_cast hlt_nat
  have hden : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
  linarith

/-- Concrete finite lower bound `13 ≤ m(4)` from Pluhár's exact inequality (`13 * 12 = 156 ≥ 140`). -/
theorem thirteen_le_propertyBNumber_four : 13 ≤ propertyBNumber 4 := by
  have h := pluhar_exact_bound (n := 4) (by decide)
  have hval : 4 * (2 * 4 - 1).choose 4 = 140 := by decide
  rw [hval] at h
  by_contra hlt
  have hle : propertyBNumber 4 ≤ 12 := by omega
  have hmul : propertyBNumber 4 * (propertyBNumber 4 - 1) ≤ 12 * 11 :=
    Nat.mul_le_mul hle (by omega)
  omega

/-- Concrete finite lower bound `26 ≤ m(5)` from Pluhár's exact inequality (`26 * 25 = 650 ≥ 630`). -/
theorem twenty_six_le_propertyBNumber_five : 26 ≤ propertyBNumber 5 := by
  have h := pluhar_exact_bound (n := 5) (by decide)
  have hval : 5 * (2 * 5 - 1).choose 5 = 630 := by decide
  rw [hval] at h
  by_contra hlt
  have hle : propertyBNumber 5 ≤ 25 := by omega
  have hmul : propertyBNumber 5 * (propertyBNumber 5 - 1) ≤ 25 * 24 :=
    Nat.mul_le_mul hle (by omega)
  omega

end PropertyBNumber
