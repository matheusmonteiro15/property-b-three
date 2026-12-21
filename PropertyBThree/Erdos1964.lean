module

public import PropertyBThree.SeymourFour
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Erdős (1964) Probabilistic Upper Bound on $m(n)$

This module formalizes Erdős's 1964 upper bound on the Property B number $m(n)$:
- **Explicit finite bound (`propertyBNumber_le_erdos1964_explicit`):** for all $n \ge 1$,
  $$m(n) \le \left\lfloor \left(\frac{n^2}{4} + n\right) e (\ln 2) \cdot 2^n \right\rfloor + 1.$$
- **Universal clean bound (`propertyBNumber_le_sq_mul_two_pow`):** for all $n \ge 1$,
  $$m(n) \le n^2 \cdot 2^n.$$
- **Exact Erdős (1964) asymptotic constant (`propertyBNumber_le_erdos1964_asymptotic`):**
  for every $\varepsilon > 0$, eventually
  $$m(n) \le (1 + \varepsilon) \frac{e \ln 2}{4} n^2 2^n.$$
- **Big-O bound (`propertyBNumber_isBigO`):** $m(n) = O(n^2 2^n)$.

## Proof outline
Fix $v = 2k$ vertices with $k = \lfloor n^2 / 4 \rfloor + n$ and consider all $m$-tuples of
$n$-subsets of `Fin (2 * k)`. For any $2$-colouring of `Fin (2 * k)` with colour-class sizes
$a$ and $2k - a$, binomial convexity gives at least $2 \binom{k}{n}$ monochromatic $n$-subsets.
Hence the fraction of $n$-subsets that are monochromatic is at least $p = 2 \binom{k}{n} / \binom{2k}{n}$.
Using $1 + x \le e^x$ term-by-term on the falling factorial ratio yields
$\binom{2k}{n} \le e \cdot 2^n \binom{k}{n}$, so $p \ge 2 / (e \cdot 2^n)$.
By a finite union bound over all $2^{2k}$ colourings, if $2^{2k} (1 - p)^m < 1$ (which holds for
$m > 2k \ln 2 / p$), some $m$-tuple has no Property B.
-/

@[expose] public section

open Filter Asymptotics

namespace PropertyBNumber

/-- Discrete convexity of binomial coefficients: moving `x` up by 1 and `y + 1` down by 1
decreases `C(x, n) + C(y + 1, n)` whenever `x ≤ y`. -/
theorem choose_add_choose_le_of_le (n : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    (x + 1).choose n + y.choose n ≤ x.choose n + (y + 1).choose n := by
  cases n with
  | zero => simp
  | succ r =>
      rw [Nat.choose_succ_succ x r, Nat.choose_succ_succ y r]
      simp only [Nat.succ_eq_add_one]
      have hle : x.choose r ≤ y.choose r := Nat.choose_le_choose r hxy
      omega

/-- For any bipartition of `2 * k` vertices into `a` and `2 * k - a`, the number of monochromatic
`n`-subsets is at least `2 * k.choose n`. -/
theorem two_mul_choose_le_choose_add_choose (n k : ℕ) {a : ℕ} (ha : a ≤ 2 * k) :
    2 * k.choose n ≤ a.choose n + (2 * k - a).choose n := by
  have hle_k : ∀ d : ℕ, d ≤ k → 2 * k.choose n ≤ (k - d).choose n + (k + d).choose n := by
    intro d
    induction d with
    | zero => intro _; simp; omega
    | succ d ih =>
        intro hd
        have hstep := choose_add_choose_le_of_le n (x := k - (d + 1)) (y := k + d) (by omega)
        have h1 : k - (d + 1) + 1 = k - d := by omega
        rw [h1] at hstep
        exact le_trans (ih (by omega)) hstep
  by_cases h : a ≤ k
  · have h1 := hle_k (k - a) (by omega)
    have h2 : k - (k - a) = a := by omega
    have h3 : k + (k - a) = 2 * k - a := by omega
    rw [h2, h3] at h1
    exact h1
  · have h1 := hle_k (a - k) (by omega)
    have h2 : k - (a - k) = 2 * k - a := by omega
    have h3 : k + (a - k) = a := by omega
    rw [h2, h3, add_comm] at h1
    exact h1

/-- Elementary ratio bound for central-to-double binomial coefficients via `1 + x ≤ exp x`:
for `1 ≤ n ≤ k`, `C(2k, n) ≤ 2^n * C(k, n) * exp(n * (n - 1) / (4 * (k - n + 1)))`. -/
theorem choose_two_mul_le_exp {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    ((2 * k).choose n : ℝ) ≤
      (2 : ℝ) ^ n * (k.choose n : ℝ) *
        Real.exp ((n * (n - 1) : ℝ) / (4 * ((k - n + 1 : ℕ) : ℝ))) := by
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  suffices hprod :
      ((2 * k).descFactorial n : ℝ) ≤
        (2 : ℝ) ^ n * (k.descFactorial n : ℝ) *
          Real.exp ((n * (n - 1) : ℝ) / (4 * ((k - n + 1 : ℕ) : ℝ))) by
    have h1 : ((2 * k).descFactorial n : ℝ) = (n.factorial : ℝ) * ((2 * k).choose n : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (2 * k) n
    have h2 : (k.descFactorial n : ℝ) = (n.factorial : ℝ) * (k.choose n : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k n
    rw [h1, h2] at hprod
    nlinarith
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod]
  have h2pow : (2 : ℝ) ^ n = ∏ _i ∈ Finset.range n, (2 : ℝ) := by simp
  have hsum_id : (∑ i ∈ Finset.range n, (i : ℝ)) = (n * (n - 1) : ℝ) / 2 := by
    have hnat : 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
      rw [Finset.sum_range_id]
      have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      exact Nat.mul_div_cancel' hdiv
    have hR : (2 : ℝ) * ∑ i ∈ Finset.range n, (i : ℝ) = (n * (n - 1) : ℝ) := by
      have hcast : ((2 * ∑ i ∈ Finset.range n, i : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hn] at hcast
      exact hcast
    linarith
  have hden_pos : (0 : ℝ) < ((k - n + 1 : ℕ) : ℝ) := by positivity
  have hexp_prod :
      Real.exp ((n * (n - 1) : ℝ) / (4 * ((k - n + 1 : ℕ) : ℝ))) =
        ∏ i ∈ Finset.range n, Real.exp ((i : ℝ) / (2 * ((k - n + 1 : ℕ) : ℝ))) := by
    rw [← Real.exp_sum]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum_id]
    congr 1
    ring
  rw [h2pow, hexp_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hfa := hf a (Finset.mem_insert_self a s)
        have hfs : 0 ≤ ∏ i ∈ s, f i :=
          Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
        have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
              (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga
  refine hprod_le _ _ _ (fun i _ => by positivity) (fun i hi => ?_)
  have hin : i < n := Finset.mem_range.mp hi
  have hki_ge : (k - n + 1 : ℕ) ≤ k - i := by omega
  have hki_pos : (0 : ℝ) < ((k - i : ℕ) : ℝ) := by
    have : 0 < k - i := by omega
    exact_mod_cast this
  have hki_geR : ((k - n + 1 : ℕ) : ℝ) ≤ ((k - i : ℕ) : ℝ) := by exact_mod_cast hki_ge
  have hsplit : ((2 * k - i : ℕ) : ℝ) = 2 * ((k - i : ℕ) : ℝ) + (i : ℝ) := by
    have hnat : 2 * k - i = 2 * (k - i) + i := by omega
    exact_mod_cast hnat
  have hfrac : (i : ℝ) / (2 * ((k - i : ℕ) : ℝ)) ≤ (i : ℝ) / (2 * ((k - n + 1 : ℕ) : ℝ)) := by
    gcongr
  have hexp1 : 1 + (i : ℝ) / (2 * ((k - i : ℕ) : ℝ)) ≤
      Real.exp ((i : ℝ) / (2 * ((k - n + 1 : ℕ) : ℝ))) := by
    calc 1 + (i : ℝ) / (2 * ((k - i : ℕ) : ℝ))
        ≤ 1 + (i : ℝ) / (2 * ((k - n + 1 : ℕ) : ℝ)) := by linarith
      _ ≤ Real.exp ((i : ℝ) / (2 * ((k - n + 1 : ℕ) : ℝ))) := by
          linarith [Real.add_one_le_exp ((i : ℝ) / (2 * ((k - n + 1 : ℕ) : ℝ)))]
  calc ((2 * k - i : ℕ) : ℝ)
      = 2 * ((k - i : ℕ) : ℝ) * (1 + (i : ℝ) / (2 * ((k - i : ℕ) : ℝ))) := by
          rw [hsplit]
          have h2ne : 2 * ((k - i : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h2ne]
    _ ≤ 2 * ((k - i : ℕ) : ℝ) * Real.exp ((i : ℝ) / (2 * ((k - n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)

/-- Core probabilistic union bound of Erdős (1964): if `1 ≤ n ≤ k` and `m` satisfies
`2 * k * log 2 < m * (2 * C(k, n) / C(2k, n))`, then `m ∈ counterexampleSizes n`. -/
theorem mem_counterexampleSizes_of_prob_bound {n k m : ℕ} (hn : 1 ≤ n) (hk : n ≤ k)
    (hm : (2 * k : ℝ) * Real.log 2 <
      (m : ℝ) * ((2 * k.choose n : ℝ) / ((2 * k).choose n : ℝ))) :
    m ∈ counterexampleSizes n := by
  classical
  let Edge := {e : Finset (Fin (2 * k)) // e.card = n}
  let Ω := Fin m → Edge
  let N : ℕ := (2 * k).choose n
  have hEdge_card : Fintype.card Edge = N := by
    let Φ : Edge ≃ ↥((Finset.univ : Finset (Fin (2 * k))).powersetCard n) :=
      { toFun := fun ⟨e, he⟩ => ⟨e, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he⟩⟩
        invFun := fun ⟨e, he⟩ => ⟨e, (Finset.mem_powersetCard.mp he).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr Φ, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hΩ_card : Fintype.card Ω = N ^ m := by
    rw [Fintype.card_fun, hEdge_card, Fintype.card_fin]
  have hN_pos : 0 < N := Nat.choose_pos (by omega)
  let goodEdges (f : Fin (2 * k) → Fin 2) : Finset Edge :=
    Finset.univ.filter (fun e => ∃ x ∈ e.1, ∃ y ∈ e.1, f x ≠ f y)
  have hgood_card : ∀ f : Fin (2 * k) → Fin 2,
      (goodEdges f).card + 2 * k.choose n ≤ N := by
    intro f
    let S₀ : Finset (Fin (2 * k)) := Finset.univ.filter (fun x => f x = 0)
    let S₁ : Finset (Fin (2 * k)) := Finset.univ.filter (fun x => f x = 1)
    have hdisjS : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_filter]
      intro x _ h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hunionS : S₀ ∪ S₁ = Finset.univ := by
      ext x
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
      exact hfin2 (f x)
    have hsumS : S₀.card + S₁.card = 2 * k := by
      rw [← Finset.card_union_of_disjoint hdisjS, hunionS, Finset.card_univ, Fintype.card_fin]
    let M₀ : Finset Edge := Finset.univ.filter (fun e => e.1 ⊆ S₀)
    let M₁ : Finset Edge := Finset.univ.filter (fun e => e.1 ⊆ S₁)
    have hM₀_card : M₀.card = S₀.card.choose n := by
      let Φ₀ : {e : Edge // e ∈ M₀} ≃ ↥(S₀.powersetCard n) :=
        { toFun := fun ⟨e, he⟩ =>
            ⟨e.1, Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, e.2⟩⟩
          invFun := fun ⟨e, he⟩ =>
            ⟨⟨e, (Finset.mem_powersetCard.mp he).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp he).1⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Fintype.card_coe M₀, Fintype.card_congr Φ₀, Fintype.card_coe, Finset.card_powersetCard]
    have hM₁_card : M₁.card = S₁.card.choose n := by
      let Φ₁ : {e : Edge // e ∈ M₁} ≃ ↥(S₁.powersetCard n) :=
        { toFun := fun ⟨e, he⟩ =>
            ⟨e.1, Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, e.2⟩⟩
          invFun := fun ⟨e, he⟩ =>
            ⟨⟨e, (Finset.mem_powersetCard.mp he).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp he).1⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Fintype.card_coe M₁, Fintype.card_congr Φ₁, Fintype.card_coe, Finset.card_powersetCard]
    have hdisjM : Disjoint M₀ M₁ := by
      rw [Finset.disjoint_left]
      intro e he₀ he₁
      have hsub₀ : e.1 ⊆ S₀ := (Finset.mem_filter.mp he₀).2
      have hsub₁ : e.1 ⊆ S₁ := (Finset.mem_filter.mp he₁).2
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [e.2]; omega : 0 < e.1.card)
      exact Finset.disjoint_left.mp hdisjS (hsub₀ hx) (hsub₁ hx)
    have hdisjG : Disjoint (goodEdges f) (M₀ ∪ M₁) := by
      rw [Finset.disjoint_left]
      intro e hge hM
      obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp hge).2
      rcases Finset.mem_union.mp hM with h0 | h1
      · have hsub₀ : e.1 ⊆ S₀ := (Finset.mem_filter.mp h0).2
        have hfx : f x = 0 := (Finset.mem_filter.mp (hsub₀ hx)).2
        have hfy : f y = 0 := (Finset.mem_filter.mp (hsub₀ hy)).2
        exact hxy (hfx.trans hfy.symm)
      · have hsub₁ : e.1 ⊆ S₁ := (Finset.mem_filter.mp h1).2
        have hfx : f x = 1 := (Finset.mem_filter.mp (hsub₁ hx)).2
        have hfy : f y = 1 := (Finset.mem_filter.mp (hsub₁ hy)).2
        exact hxy (hfx.trans hfy.symm)
    have hconv : 2 * k.choose n ≤ S₀.card.choose n + S₁.card.choose n := by
      have hS₁ : S₁.card = 2 * k - S₀.card := by omega
      rw [hS₁]
      exact two_mul_choose_le_choose_add_choose n k (by omega)
    calc (goodEdges f).card + 2 * k.choose n
        ≤ (goodEdges f).card + (M₀.card + M₁.card) := by rw [hM₀_card, hM₁_card]; omega
      _ = (goodEdges f ∪ (M₀ ∪ M₁)).card := by
            rw [Finset.card_union_of_disjoint hdisjG, Finset.card_union_of_disjoint hdisjM]
      _ ≤ (Finset.univ : Finset Edge).card := Finset.card_le_univ _
      _ = N := by rw [Finset.card_univ, hEdge_card]
  have h2choose_le : 2 * k.choose n ≤ N := by
    have := hgood_card (fun _ => 0)
    omega
  let ok (f : Fin (2 * k) → Fin 2) : Finset Ω :=
    Finset.univ.filter (fun A => ∀ i, A i ∈ goodEdges f)
  have hok_card : ∀ f : Fin (2 * k) → Fin 2, (ok f).card ≤ (N - 2 * k.choose n) ^ m := by
    intro f
    let Φ : {A : Ω // A ∈ ok f} ≃ (Fin m → ↥(goodEdges f)) :=
      { toFun := fun ⟨A, hA⟩ i => ⟨A i, (Finset.mem_filter.mp hA).2 i⟩
        invFun := fun g => ⟨fun i => (g i).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (g i).2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hcard : (ok f).card = (goodEdges f).card ^ m := by
      rw [← Fintype.card_coe (ok f), Fintype.card_congr Φ, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin]
    rw [hcard]
    exact Nat.pow_le_pow_left (by have := hgood_card f; omega) m
  have hunion_le : ((Finset.univ : Finset (Fin (2 * k) → Fin 2)).biUnion ok).card ≤
      2 ^ (2 * k) * (N - 2 * k.choose n) ^ m := by
    calc ((Finset.univ : Finset (Fin (2 * k) → Fin 2)).biUnion ok).card
        ≤ ∑ f : Fin (2 * k) → Fin 2, (ok f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f : Fin (2 * k) → Fin 2, (N - 2 * k.choose n) ^ m :=
            Finset.sum_le_sum fun f _ => hok_card f
      _ = 2 ^ (2 * k) * (N - 2 * k.choose n) ^ m := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin]
  -- Compare with `N ^ m` in `ℝ`.
  let p : ℝ := (2 * k.choose n : ℝ) / (N : ℝ)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hfrac_eq : ((N - 2 * k.choose n : ℕ) : ℝ) / (N : ℝ) = 1 - p := by
    rw [Nat.cast_sub h2choose_le]
    simp only [p]
    push_cast
    field_simp [ne_of_gt hNR_pos]
  have h1mp_le_exp : ((N - 2 * k.choose n : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp (-p) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h2 : ((N - 2 * k.choose n : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp (-p) := hfrac_eq ▸ h1
    exact (div_le_iff₀ hNR_pos).mp h2 |>.trans_eq (mul_comm _ _)
  have hpow_le : ((N - 2 * k.choose n : ℕ) : ℝ) ^ m ≤ (N : ℝ) ^ m * Real.exp (-(m : ℝ) * p) := by
    calc ((N - 2 * k.choose n : ℕ) : ℝ) ^ m
        ≤ ((N : ℝ) * Real.exp (-p)) ^ m := pow_le_pow_left₀ (by positivity) h1mp_le_exp m
      _ = (N : ℝ) ^ m * (Real.exp (-p)) ^ m := mul_pow _ _ _
      _ = (N : ℝ) ^ m * Real.exp (-(m : ℝ) * p) := by
            rw [← Real.exp_natCast_mul]; congr 2; ring
  have h2pow_eq : (2 : ℝ) ^ (2 * k) = Real.exp ((2 * k : ℝ) * Real.log 2) := by
    calc (2 : ℝ) ^ (2 * k)
        = (Real.exp (Real.log 2)) ^ (2 * k) := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp (((2 * k : ℕ) : ℝ) * Real.log 2) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp ((2 * k : ℝ) * Real.log 2) := by push_cast; rfl
  have hstrictR : (2 : ℝ) ^ (2 * k) * ((N - 2 * k.choose n : ℕ) : ℝ) ^ m < (N : ℝ) ^ m := by
    calc (2 : ℝ) ^ (2 * k) * ((N - 2 * k.choose n : ℕ) : ℝ) ^ m
        ≤ (2 : ℝ) ^ (2 * k) * ((N : ℝ) ^ m * Real.exp (-(m : ℝ) * p)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (N : ℝ) ^ m * (Real.exp ((2 * k : ℝ) * Real.log 2) * Real.exp (-(m : ℝ) * p)) := by
            rw [h2pow_eq]; ring
      _ = (N : ℝ) ^ m * Real.exp ((2 * k : ℝ) * Real.log 2 - (m : ℝ) * p) := by
            rw [← Real.exp_add]; congr 2; ring
      _ < (N : ℝ) ^ m * 1 := by
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            rw [← Real.exp_zero]
            exact Real.exp_lt_exp.mpr (by linarith [hm])
      _ = (N : ℝ) ^ m := mul_one _
  have hlt : ((Finset.univ : Finset (Fin (2 * k) → Fin 2)).biUnion ok).card <
      (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ, hΩ_card]
    have hlt_nat : 2 ^ (2 * k) * (N - 2 * k.choose n) ^ m < N ^ m := by
      exact_mod_cast hstrictR
    exact lt_of_le_of_lt hunion_le hlt_nat
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨2 * k, fun i => (A i).1, fun i => (A i).2, ?_⟩
  rintro ⟨f, hf⟩
  refine hA (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, Finset.mem_filter.mpr ⟨Finset.mem_univ A,
    fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hf (A i).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩⟩⟩)

/-- **Explicit Erdős (1964) upper bound:** for every `n ≥ 1`,
`m(n) ≤ ⌊((n^2 / 4 + n) * e * log 2) * 2^n⌋ + 1`. -/
theorem propertyBNumber_le_erdos1964_explicit {n : ℕ} (hn : 1 ≤ n) :
    (propertyBNumber n : ℝ) ≤
      (((n : ℝ) ^ 2 / 4 + (n : ℝ)) * Real.exp 1 * Real.log 2 * (2 : ℝ) ^ n) + 1 := by
  let k : ℕ := n ^ 2 / 4 + n
  have hk : n ≤ k := Nat.le_add_left n (n ^ 2 / 4)
  have hratio := choose_two_mul_le_exp hn hk
  have hexp_le : Real.exp ((n * (n - 1) : ℝ) / (4 * ((k - n + 1 : ℕ) : ℝ))) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    have hden_pos : (0 : ℝ) < 4 * ((k - n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_one hden_pos]
    have hkn : k - n + 1 = n ^ 2 / 4 + 1 := by simp only [k]; omega
    have hnat : n * (n - 1) ≤ 4 * (n ^ 2 / 4 + 1) := by
      have h1 : n * (n - 1) ≤ n ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have h2 : n ^ 2 ≤ 4 * (n ^ 2 / 4 + 1) := by omega
      exact le_trans h1 h2
    have hR : ((n * (n - 1) : ℕ) : ℝ) ≤ (4 * (k - n + 1 : ℕ) : ℝ) := by
      rw [hkn]
      exact_mod_cast hnat
    have hsub : ((n * (n - 1) : ℕ) : ℝ) = (n * (n - 1) : ℝ) := by
      push_cast [Nat.cast_sub hn]; rfl
    linarith
  have hchoose_le : ((2 * k).choose n : ℝ) ≤ (2 : ℝ) ^ n * (k.choose n : ℝ) * Real.exp 1 :=
    le_trans hratio (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hN_pos : (0 : ℝ) < ((2 * k).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * k)
  have hk_pos : (0 : ℝ) < (k.choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hp_ge : 2 / ((2 : ℝ) ^ n * Real.exp 1) ≤
      (2 * k.choose n : ℝ) / ((2 * k).choose n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    nlinarith
  let M : ℝ := (k : ℝ) * Real.exp 1 * Real.log 2 * (2 : ℝ) ^ n
  have hM_nonneg : 0 ≤ M := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  let m : ℕ := Nat.floor M + 1
  have hm_gt : M < (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one M
  have hprob : (2 * k : ℝ) * Real.log 2 <
      (m : ℝ) * ((2 * k.choose n : ℝ) / ((2 * k).choose n : ℝ)) := by
    have h1 : (2 * k : ℝ) * Real.log 2 = M * (2 / ((2 : ℝ) ^ n * Real.exp 1)) := by
      simp only [M]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hene : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp [h2ne, hene]
    calc (2 * k : ℝ) * Real.log 2
        = M * (2 / ((2 : ℝ) ^ n * Real.exp 1)) := h1
      _ < (m : ℝ) * (2 / ((2 : ℝ) ^ n * Real.exp 1)) :=
            mul_lt_mul_of_pos_right hm_gt (by positivity)
      _ ≤ (m : ℝ) * ((2 * k.choose n : ℝ) / ((2 * k).choose n : ℝ)) :=
            mul_le_mul_of_nonneg_left hp_ge (by positivity)
  have hle_m : propertyBNumber n ≤ m := Nat.sInf_le (mem_counterexampleSizes_of_prob_bound hn hk hprob)
  have hk_le : (k : ℝ) ≤ (n : ℝ) ^ 2 / 4 + (n : ℝ) := by
    simp only [k, Nat.cast_add]
    have hdiv : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have h4 : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
      have h4R : (4 : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h4
      linarith
    linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc (propertyBNumber n : ℝ)
      ≤ (m : ℝ) := by exact_mod_cast hle_m
    _ = (Nat.floor M : ℝ) + 1 := by simp [m]
    _ ≤ M + 1 := by linarith [Nat.floor_le hM_nonneg]
    _ ≤ (((n : ℝ) ^ 2 / 4 + (n : ℝ)) * Real.exp 1 * Real.log 2 * (2 : ℝ) ^ n) + 1 := by
          simp only [M]
          have hfac : 0 ≤ Real.exp 1 * Real.log 2 * (2 : ℝ) ^ n := by positivity
          have : (k : ℝ) * (Real.exp 1 * Real.log 2 * (2 : ℝ) ^ n) ≤
              ((n : ℝ) ^ 2 / 4 + (n : ℝ)) * (Real.exp 1 * Real.log 2 * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hk_le hfac
          linarith

/-- **Universal clean Erdős (1964) upper bound:** `m(n) ≤ n ^ 2 * 2 ^ n` for all `n ≥ 1`. -/
theorem propertyBNumber_le_sq_mul_two_pow {n : ℕ} (hn : 1 ≤ n) :
    propertyBNumber n ≤ n ^ 2 * 2 ^ n := by
  by_cases h5 : 5 ≤ n
  · have hexp := propertyBNumber_le_erdos1964_explicit hn
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have hel : Real.exp 1 * Real.log 2 < 1.9 := by nlinarith
    have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hbound : (((n : ℝ) ^ 2 / 4 + (n : ℝ)) * Real.exp 1 * Real.log 2 * (2 : ℝ) ^ n) + 1 ≤
        ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by
      have hquad : ((n : ℝ) ^ 2 / 4 + (n : ℝ)) * (Real.exp 1 * Real.log 2) + 1 ≤ (n : ℝ) ^ 2 := by
        nlinarith
      have hmul : (((n : ℝ) ^ 2 / 4 + (n : ℝ)) * (Real.exp 1 * Real.log 2)) * (2 : ℝ) ^ n +
          1 * (2 : ℝ) ^ n ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
        nlinarith
      nlinarith
    have hR : (propertyBNumber n : ℝ) ≤ ((n ^ 2 * 2 ^ n : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact le_trans (propertyBNumber_le_choose (by decide)) (by decide)
    · exact le_trans (propertyBNumber_le_choose (by decide)) (by decide)
    · rw [propertyBNumber_three_proof]; decide
    · exact le_trans propertyBNumber_four_le (by decide)

/-- **Exact Erdős (1964) asymptotic upper bound:** for every `ε > 0`, eventually
`m(n) ≤ (1 + ε) * (e * log 2 / 4) * n ^ 2 * 2 ^ n`. -/
theorem propertyBNumber_le_erdos1964_asymptotic :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        (propertyBNumber n : ℝ) ≤
          (1 + ε) * (Real.exp 1 * Real.log 2 / 4) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
  intro ε hε
  let C : ℝ := Real.exp 1 * Real.log 2 / 4
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by positivity
  -- Choose `N` large enough that `4 / n + 1 / (C * n^2) ≤ ε` for all `n ≥ N`.
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 + 1 / C) / ε)
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
  have hnN : N ≤ n := le_trans (le_max_right 1 N) hn
  have hexp := propertyBNumber_le_erdos1964_explicit hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt : (4 + 1 / C) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have h4_eps : 4 + 1 / C < ε * (n : ℝ) := by
    rw [mul_comm]; exact (div_lt_iff₀ hε).mp hn_gt
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hterm1 : (n : ℝ) * Real.exp 1 * Real.log 2 = 4 * C * (n : ℝ) := by
    simp only [C]; ring
  have hmain : (((n : ℝ) ^ 2 / 4 + (n : ℝ)) * Real.exp 1 * Real.log 2 * (2 : ℝ) ^ n) + 1 ≤
      (1 + ε) * C * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
    have hdiff : (4 * C * (n : ℝ) + 1) ≤ ε * C * (n : ℝ) ^ 2 := by
      have hmul : (4 + 1 / C) * (C * (n : ℝ)) ≤ (ε * (n : ℝ)) * (C * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt h4_eps) (by positivity)
      have hCne : C ≠ 0 := ne_of_gt hC_pos
      have hlhs : (4 + 1 / C) * (C * (n : ℝ)) = 4 * C * (n : ℝ) + (n : ℝ) := by
        field_simp [hCne]
      nlinarith
    have h1_le_2n : (1 : ℝ) ≤ 1 * (2 : ℝ) ^ n := by linarith
    have hrew : ((n : ℝ) ^ 2 / 4 + (n : ℝ)) * Real.exp 1 * Real.log 2 =
        C * (n : ℝ) ^ 2 + 4 * C * (n : ℝ) := by
      simp only [C]; ring
    rw [hrew]
    nlinarith
  exact le_trans hexp hmain

/-- **Big-O form of Erdős (1964):** `m(n) = O(n ^ 2 * 2 ^ n)`. -/
theorem propertyBNumber_isBigO :
    (fun n : ℕ => (propertyBNumber n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h := propertyBNumber_le_sq_mul_two_pow hn
  exact_mod_cast h

end PropertyBNumber
