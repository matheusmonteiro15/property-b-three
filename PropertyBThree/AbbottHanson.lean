module

public import PropertyBThree.SeymourFour
public import Mathlib.Data.Fintype.Sum

/-!
# Constructive Recurrences: Abbott–Moser (1964), Abbott–Hanson (1969), and $m(5) \le 51$

This module formalizes the classical constructive upper-bound recurrences for the Property B
number $m(n)$:
- **Abbott–Moser (1964) product recurrence (`propertyBNumber_mul_le`):**
  $$m(a \cdot b) \le m(a) \cdot m(b)^a \qquad (a, b \ge 1).$$
- **Abbott–Hanson (1969) odd recurrence (`propertyBNumber_odd_recurrence`):**
  $$m(2k + 3) \le (2k + 3) \cdot m(2k + 1) + 2^{2k + 2} \qquad (k \in \mathbb{N}).$$
- **Abbott–Hanson / Toft even recurrence (`propertyBNumber_even_recurrence`):**
  $$m(2k + 4) \le (2k + 4) \cdot m(2k + 2) + 3 \cdot 2^{2k + 2} \qquad (k \in \mathbb{N}).$$
- **Structural upper bound for $n = 5$ (`propertyBNumber_five_le`):**
  $$m(5) \le 5 \cdot m(3) + 2^4 = 5 \cdot 7 + 16 = 51$$
  (and `Hypergraph.minChromaticEdges 5 3 ≤ 51`).
-/

@[expose] public section

namespace PropertyBNumber

/-- Every `n`-uniform family without Property B has at least one monochromatic edge under every
`2`-colouring. -/
private theorem exists_monochromatic_of_isCounterexample {n m v : ℕ} {A : Fin m → Finset (Fin v)}
    (hA : IsCounterexample n A) (f : Fin v → Fin 2) :
    ∃ (i : Fin m) (c : Fin 2), ∀ x ∈ A i, f x = c := by
  by_contra h
  push Not at h
  refine hA.2 ⟨f, fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
  by_contra hmono
  push Not at hmono
  have hne : (A i).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨x, hx, -⟩ := h i 0
    exact (hempty ▸ hx) |> Finset.notMem_empty x
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y, hy, hfy⟩ := h i (f x₀)
  exact hfy (hmono y hy x₀ hx₀)

/-- **Abbott–Moser (1964) product recurrence:** `m(a * b) ≤ m(a) * m(b) ^ a` for all `a, b ≥ 1`.
Blow up each vertex of an `a`-uniform counterexample into a disjoint copy of a `b`-uniform
counterexample, taking all `a`-fold unions of edges across the vertices of each `a`-edge. -/
theorem propertyBNumber_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    propertyBNumber (a * b) ≤ propertyBNumber a * (propertyBNumber b) ^ a := by
  classical
  set m₁ := propertyBNumber a
  set m₂ := propertyBNumber b
  obtain ⟨v₁, A₁, hA₁⟩ := Nat.sInf_mem (counterexampleSizes_nonempty ha)
  obtain ⟨v₂, A₂, hA₂⟩ := Nat.sInf_mem (counterexampleSizes_nonempty hb)
  let ord : ∀ i : Fin m₁, Fin a ≃ ↥(A₁ i) := fun i =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA₁.1 i])).symm
  let prodEdge : Fin m₁ × (Fin a → Fin m₂) → Finset (Fin v₁ × Fin v₂) := fun ⟨i, g⟩ =>
    Finset.univ.biUnion fun k : Fin a => (A₂ (g k)).image fun y => ((ord i k).1, y)
  let F : Finset (Finset (Fin v₁ × Fin v₂)) := Finset.univ.image prodEdge
  have hunif : ∀ e ∈ F, e.card = a * b := by
    intro e he
    obtain ⟨⟨i, g⟩, -, rfl⟩ := Finset.mem_image.mp he
    have hdisj : ((Finset.univ : Finset (Fin a)) : Set (Fin a)).PairwiseDisjoint
        (fun k : Fin a => (A₂ (g k)).image fun y => ((ord i k).1, y)) := by
      intro k₁ _ k₂ _ hk
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨y₁, -, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨y₂, -, heq⟩ := Finset.mem_image.mp hp₂
      have hfst : (ord i k₁).1 = (ord i k₂).1 := (Prod.mk.inj heq).1.symm
      exact hk ((ord i).injective (Subtype.ext hfst))
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin a)),
        ((A₂ (g k)).image fun y => ((ord i k).1, y)).card = b := by
      intro k _
      rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2)]
      exact hA₂.1 (g k)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hnoB : ¬ F.HasPropertyB := by
    rintro ⟨f, hf⟩
    have hcopy : ∀ x : Fin v₁, ∃ (j : Fin m₂) (c : Fin 2), ∀ y ∈ A₂ j, f (x, y) = c :=
      fun x => exists_monochromatic_of_isCounterexample hA₂ (fun y => f (x, y))
    choose j c hjc using hcopy
    obtain ⟨i, γ, hγ⟩ := exists_monochromatic_of_isCounterexample hA₁ c
    let g : Fin a → Fin m₂ := fun k => j (ord i k).1
    have hmem_prod : prodEdge (i, g) ∈ F :=
      Finset.mem_image.mpr ⟨(i, g), Finset.mem_univ (i, g), rfl⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := hf (prodEdge (i, g)) hmem_prod
    obtain ⟨k₁, -, hp₁⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨k₂, -, hq₂⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hq₂
    have hfp : f ((ord i k₁).1, y₁) = γ := (hjc _ y₁ hy₁).trans (hγ _ (ord i k₁).2)
    have hfq : f ((ord i k₂).1, y₂) = γ := (hjc _ y₂ hy₂).trans (hγ _ (ord i k₂).2)
    exact hpq (hfp.trans hfq.symm)
  have hcard : F.card ≤ m₁ * m₂ ^ a := by
    calc F.card ≤ (Finset.univ : Finset (Fin m₁ × (Fin a → Fin m₂))).card := Finset.card_image_le
      _ = m₁ * m₂ ^ a := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  exact le_trans (Nat.sInf_le (card_mem_counterexampleSizes_of_not_hasPropertyB hunif hnoB)) hcard

/-- Number of even-parity vectors in `Fin n → Fin 2` equals `2 ^ (n - 1)` for `n ≥ 1`. -/
private theorem card_even_transversals {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun t : Fin n → Fin 2 => ∑ k : Fin n, t k = 0)).card = 2 ^ (n - 1) := by
  classical
  let E := Finset.univ.filter (fun t : Fin n → Fin 2 => ∑ k : Fin n, t k = 0)
  let zero : Fin n := ⟨0, by omega⟩
  let Rest : Finset (Fin n) := Finset.univ.erase zero
  have hsum_split : ∀ t : Fin n → Fin 2,
      ∑ k : Fin n, t k = t zero + ∑ k ∈ Rest, t k := fun t =>
    (Finset.add_sum_erase Finset.univ t (Finset.mem_univ zero)).symm
  have hfin2_add_self : ∀ a : Fin 2, a + a = 0 := by decide
  have hfin2_eq_of_add : ∀ a b : Fin 2, a + b = 0 → a = b := by decide
  let Φ : {t : Fin n → Fin 2 // t ∈ E} ≃ (Rest → Fin 2) :=
    { toFun := fun ⟨t, _⟩ k => t k.1
      invFun := fun g =>
        ⟨fun k => if hk : k = zero then ∑ x : Rest, g x
          else g ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩⟩, by
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsum_split]
          simp only [↓reduceDIte]
          have hsum_er :
              (∑ k ∈ Rest,
                if hk : k = zero then ∑ x : Rest, g x
                else g ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩⟩) =
              ∑ x : Rest, g x := by
            rw [← Finset.sum_coe_sort Rest]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hne : k.1 ≠ zero := Finset.ne_of_mem_erase k.2
            simp [hne]
          rw [hsum_er]
          exact hfin2_add_self _⟩
      left_inv := by
        rintro ⟨t, ht⟩
        apply Subtype.ext
        funext k
        by_cases hk : k = zero
        · subst hk
          simp only [↓reduceDIte]
          have hsum0 : ∑ i : Fin n, t i = 0 := (Finset.mem_filter.mp ht).2
          rw [hsum_split] at hsum0
          have hsum_er : (∑ x : Rest, t x.1) = ∑ i ∈ Rest, t i := Finset.sum_coe_sort Rest t
          rw [hsum_er]
          exact (hfin2_eq_of_add _ _ hsum0).symm
        · simp [hk]
      right_inv := by
        intro g
        funext k
        have hne : k.1 ≠ zero := Finset.ne_of_mem_erase k.2
        simp [hne] }
  have hRest_card : Rest.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ zero), Finset.card_univ, Fintype.card_fin]
  rw [← Fintype.card_coe E, Fintype.card_congr Φ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, hRest_card]

/-- Number of odd-parity vectors in `Fin n → Fin 2` with `t 0 = 0` equals `2 ^ (n - 2)` for `n ≥ 2`. -/
private theorem card_odd_zero_transversals {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (fun t : Fin n → Fin 2 =>
      ∑ k : Fin n, t k = 1 ∧ t ⟨0, by omega⟩ = 0)).card = 2 ^ (n - 2) := by
  classical
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨1, by omega⟩
  have hz01 : z₁ ≠ z₀ := by intro h; have := congr_arg Fin.val h; simp [z₀, z₁] at this
  let O := Finset.univ.filter (fun t : Fin n → Fin 2 => ∑ k : Fin n, t k = 1 ∧ t z₀ = 0)
  let Rest : Finset (Fin n) := (Finset.univ.erase z₀).erase z₁
  have hRest_card : Rest.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_split : ∀ t : Fin n → Fin 2,
      ∑ k : Fin n, t k = t z₀ + (t z₁ + ∑ k ∈ Rest, t k) := fun t => by
    rw [← Finset.add_sum_erase Finset.univ t (Finset.mem_univ z₀)]
    congr 1
    exact (Finset.add_sum_erase _ t (Finset.mem_erase.mpr ⟨hz01, Finset.mem_univ _⟩)).symm
  have hfin2_sum : ∀ a : Fin 2, (a + 1) + a = 1 := by decide
  have hfin2_eq1 : ∀ a b : Fin 2, a + b = 1 → a = b + 1 := by decide
  let Φ : {t : Fin n → Fin 2 // t ∈ O} ≃ (Rest → Fin 2) :=
    { toFun := fun ⟨t, _⟩ k => t k.1
      invFun := fun g =>
        ⟨fun k => if hk0 : k = z₀ then 0
          else if hk1 : k = z₁ then (∑ x : Rest, g x) + 1
          else g ⟨k, Finset.mem_erase.mpr ⟨hk1, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩⟩⟩, by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, by simp⟩
          rw [hsum_split]
          simp only [↓reduceDIte, hz01, zero_add]
          have hsum_rest :
              (∑ k ∈ Rest, if hk0 : k = z₀ then 0
                else if hk1 : k = z₁ then (∑ x : Rest, g x) + 1
                else g ⟨k, Finset.mem_erase.mpr ⟨hk1, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩⟩⟩) =
              ∑ x : Rest, g x := by
            rw [← Finset.sum_coe_sort Rest]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk1 : k.1 ≠ z₁ := Finset.ne_of_mem_erase k.2
            have hk0 : k.1 ≠ z₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase k.2)
            simp [hk0, hk1]
          rw [hsum_rest]
          exact hfin2_sum _⟩
      left_inv := by
        rintro ⟨t, ht⟩
        apply Subtype.ext
        funext k
        have hmem := (Finset.mem_filter.mp ht).2
        by_cases hk0 : k = z₀
        · subst hk0; simp [hmem.2]
        · by_cases hk1 : k = z₁
          · subst hk1
            simp only [hk0, ↓reduceDIte]
            have h1 := hmem.1
            rw [hsum_split, hmem.2, zero_add] at h1
            have hrest : (∑ x : Rest, t x.1) = ∑ i ∈ Rest, t i := Finset.sum_coe_sort Rest t
            rw [hrest]
            exact (hfin2_eq1 _ _ h1).symm
          · simp [hk0, hk1]
      right_inv := by
        intro g
        funext k
        have hk1 : k.1 ≠ z₁ := Finset.ne_of_mem_erase k.2
        have hk0 : k.1 ≠ z₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase k.2)
        simp [hk0, hk1] }
  rw [← Fintype.card_coe O, Fintype.card_congr Φ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, hRest_card]

/-- Shared helper for Abbott–Hanson recurrences: given an `(n - 2)`-uniform counterexample `A` on
`Fin v` and a set `T` of transversals of `n` disjoint pairs such that
(1) `T` contains all even-parity transversals, and
(2) for every transversal `t`, at least one of `t` and `fun k => t k + 1` belongs to `T`,
the resulting `n`-uniform hypergraph with `≤ n * m + |T|` edges has no Property B. -/
private theorem abbott_hanson_general {n m v : ℕ} (hn : 3 ≤ n)
    {A : Fin m → Finset (Fin v)} (hA : IsCounterexample (n - 2) A)
    (T : Finset (Fin n → Fin 2))
    (hEven : ∀ t : Fin n → Fin 2, ∑ k : Fin n, t k = 0 → t ∈ T)
    (hComp : ∀ t : Fin n → Fin 2, t ∈ T ∨ (fun k => t k + 1) ∈ T) :
    propertyBNumber n ≤ n * m + T.card := by
  classical
  let α := (Fin n × Fin 2) ⊕ Fin v
  let pairEdge : Fin n × Fin m → Finset α := fun ⟨k, i⟩ =>
    {Sum.inl (k, 0), Sum.inl (k, 1)} ∪ (A i).image Sum.inr
  let transEdge : (Fin n → Fin 2) → Finset α := fun t =>
    Finset.univ.image fun k : Fin n => Sum.inl (k, t k)
  let F₁ : Finset (Finset α) := Finset.univ.image pairEdge
  let F₂ : Finset (Finset α) := T.image transEdge
  let F : Finset (Finset α) := F₁ ∪ F₂
  have hunif : ∀ e ∈ F, e.card = n := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨⟨k, i⟩, -, rfl⟩ := Finset.mem_image.mp h1
      have hdisj : Disjoint ({Sum.inl (k, 0), Sum.inl (k, 1)} : Finset α)
          ((A i).image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hy
        rcases hx with h | h <;> cases h
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_pair (by intro h; have := Sum.inl.inj h; exact absurd (Prod.mk.inj this).2 (by decide)),
        Finset.card_image_of_injective _ Sum.inr_injective, hA.1 i]
      omega
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h2
      have hinj : Function.Injective (fun k : Fin n => (Sum.inl (k, t k) : α)) := fun k₁ k₂ h =>
        (Prod.mk.inj (Sum.inl.inj h)).1
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hnoB : ¬ F.HasPropertyB := by
    rintro ⟨f, hf⟩
    obtain ⟨i, γ, hγ⟩ := exists_monochromatic_of_isCounterexample hA (fun y => f (Sum.inr y))
    have hnot_all_γ : ∀ k : Fin n, ¬ (f (Sum.inl (k, 0)) = γ ∧ f (Sum.inl (k, 1)) = γ) := by
      rintro k ⟨h0, h1⟩
      have hmem : pairEdge (k, i) ∈ F :=
        Finset.mem_union_left F₂ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      obtain ⟨x, hx, y, hy, hxy⟩ := hf _ hmem
      have hcol : ∀ z ∈ pairEdge (k, i), f z = γ := by
        intro z hz
        rcases Finset.mem_union.mp hz with hpair | hAi
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
          rcases hpair with rfl | rfl <;> assumption
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hAi
          exact hγ w hw
      exact hxy ((hcol x hx).trans (hcol y hy).symm)
    have hfin2_ne : ∀ a b : Fin 2, a ≠ b → a = b + 1 := by decide
    have hex_opp : ∀ k : Fin n, ∃ b : Fin 2, f (Sum.inl (k, b)) = γ + 1 := by
      intro k
      by_cases h0 : f (Sum.inl (k, 0)) = γ
      · refine ⟨1, hfin2_ne _ _ (fun h1 => hnot_all_γ k ⟨h0, h1⟩)⟩
      · exact ⟨0, hfin2_ne _ _ h0⟩
    choose b hb using hex_opp
    by_cases hboth : ∃ k₀ : Fin n, f (Sum.inl (k₀, 0)) = γ + 1 ∧ f (Sum.inl (k₀, 1)) = γ + 1
    · obtain ⟨k₀, hk₀0, hk₀1⟩ := hboth
      let t : Fin n → Fin 2 := fun k =>
        if k = k₀ then ∑ j ∈ Finset.univ.erase k₀, b j else b k
      have hsum0 : ∑ k : Fin n, t k = 0 := by
        rw [← Finset.add_sum_erase Finset.univ t (Finset.mem_univ k₀)]
        simp only [t, ↓reduceIte]
        have her : (∑ j ∈ Finset.univ.erase k₀,
            if j = k₀ then ∑ j' ∈ Finset.univ.erase k₀, b j' else b j) =
            ∑ j ∈ Finset.univ.erase k₀, b j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [Finset.ne_of_mem_erase hj]
        rw [her]
        have hself : ∀ a : Fin 2, a + a = 0 := by decide
        exact hself _
      have ht_mem : transEdge t ∈ F :=
        Finset.mem_union_right F₁ (Finset.mem_image_of_mem _ (hEven t hsum0))
      obtain ⟨x, hx, y, hy, hxy⟩ := hf _ ht_mem
      have hcol : ∀ z ∈ transEdge t, f z = γ + 1 := by
        intro z hz
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
        by_cases hk : k = k₀
        · subst hk
          have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
          rcases hfin2 (t k) with h0 | h1
          · rw [h0]; exact hk₀0
          · rw [h1]; exact hk₀1
        · simp only [t, hk, ↓reduceIte]; exact hb k
      exact hxy ((hcol x hx).trans (hcol y hy).symm)
    · push Not at hboth
      have hcomp_col : ∀ k : Fin n, f (Sum.inl (k, b k + 1)) = γ := by
        intro k
        have hfin2_cases : ∀ c : Fin 2, (c = 0 ∧ c + 1 = 1) ∨ (c = 1 ∧ c + 1 = 0) := by decide
        have hnot_opp : f (Sum.inl (k, b k + 1)) ≠ γ + 1 := by
          intro h
          have hbk := hb k
          rcases hfin2_cases (b k) with ⟨h0, h1⟩ | ⟨h1, h0⟩
          · rw [h0] at hbk; rw [h1] at h; exact hboth k hbk h
          · rw [h1] at hbk; rw [h0] at h; exact hboth k h hbk
        have hfin2_eq : ∀ a g : Fin 2, a ≠ g + 1 → a = g := by decide
        exact hfin2_eq _ _ hnot_opp
      rcases hComp b with hbT | hb'T
      · have hmem : transEdge b ∈ F :=
          Finset.mem_union_right F₁ (Finset.mem_image_of_mem _ hbT)
        obtain ⟨x, hx, y, hy, hxy⟩ := hf _ hmem
        obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp hy
        exact hxy ((hb k₁).trans (hb k₂).symm)
      · have hmem : transEdge (fun k => b k + 1) ∈ F :=
          Finset.mem_union_right F₁ (Finset.mem_image_of_mem _ hb'T)
        obtain ⟨x, hx, y, hy, hxy⟩ := hf _ hmem
        obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp hy
        exact hxy ((hcomp_col k₁).trans (hcomp_col k₂).symm)
  have hcard : F.card ≤ n * m + T.card := by
    calc F.card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
      _ ≤ (Finset.univ : Finset (Fin n × Fin m)).card + T.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = n * m + T.card := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact le_trans (Nat.sInf_le (card_mem_counterexampleSizes_of_not_hasPropertyB hunif hnoB)) hcard

private theorem odd_nsmul_one (k : ℕ) : (2 * k + 3) • (1 : Fin 2) = 1 := by
  induction k with
  | zero => decide
  | succ m ih =>
      have hstep : 2 * (m + 1) + 3 = (2 * m + 3) + 2 := by omega
      rw [hstep, add_nsmul, ih]
      decide

private theorem even_nsmul_one (k : ℕ) : (2 * k + 4) • (1 : Fin 2) = 0 := by
  induction k with
  | zero => decide
  | succ m ih =>
      have hstep : 2 * (m + 1) + 4 = (2 * m + 4) + 2 := by omega
      rw [hstep, add_nsmul, ih]
      decide

/-- **Abbott–Hanson (1969) odd recurrence:** for all `k : ℕ`,
`m(2k + 3) ≤ (2k + 3) * m(2k + 1) + 2 ^ (2k + 2)`. -/
theorem propertyBNumber_odd_recurrence (k : ℕ) :
    propertyBNumber (2 * k + 3) ≤ (2 * k + 3) * propertyBNumber (2 * k + 1) + 2 ^ (2 * k + 2) := by
  classical
  obtain ⟨v, A, hA⟩ := Nat.sInf_mem (counterexampleSizes_nonempty (n := 2 * k + 1) (by omega))
  let T : Finset (Fin (2 * k + 3) → Fin 2) :=
    Finset.univ.filter (fun t => ∑ j : Fin (2 * k + 3), t j = 0)
  have hT_card : T.card = 2 ^ (2 * k + 2) := by
    simpa using card_even_transversals (n := 2 * k + 3) (by omega)
  have hcomp : ∀ t : Fin (2 * k + 3) → Fin 2, t ∈ T ∨ (fun j => t j + 1) ∈ T := by
    intro t
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      odd_nsmul_one k]
    have hfin2 : ∀ s : Fin 2, s = 0 ∨ s + 1 = 0 := by decide
    exact hfin2 _
  have h := abbott_hanson_general (n := 2 * k + 3) (by omega) hA T
    (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩) hcomp
  change propertyBNumber (2 * k + 3) ≤
    (2 * k + 3) * sInf (counterexampleSizes (2 * k + 1)) + 2 ^ (2 * k + 2)
  rwa [hT_card] at h

/-- **Abbott–Hanson / Toft even recurrence:** for all `k : ℕ`,
`m(2k + 4) ≤ (2k + 4) * m(2k + 2) + 3 * 2 ^ (2k + 2)`. -/
theorem propertyBNumber_even_recurrence (k : ℕ) :
    propertyBNumber (2 * k + 4) ≤
      (2 * k + 4) * propertyBNumber (2 * k + 2) + 3 * 2 ^ (2 * k + 2) := by
  classical
  obtain ⟨v, A, hA⟩ := Nat.sInf_mem (counterexampleSizes_nonempty (n := 2 * k + 2) (by omega))
  let E : Finset (Fin (2 * k + 4) → Fin 2) :=
    Finset.univ.filter (fun t => ∑ j : Fin (2 * k + 4), t j = 0)
  let O : Finset (Fin (2 * k + 4) → Fin 2) :=
    Finset.univ.filter (fun t => ∑ j : Fin (2 * k + 4), t j = 1 ∧ t ⟨0, by omega⟩ = 0)
  let T := E ∪ O
  have hE_card : E.card = 2 ^ (2 * k + 3) := by
    simpa using card_even_transversals (n := 2 * k + 4) (by omega)
  have hO_card : O.card = 2 ^ (2 * k + 2) := by
    simpa only [O, show 2 * k + 4 - 2 = 2 * k + 2 by omega] using
      card_odd_zero_transversals (n := 2 * k + 4) (by omega)
  have hT_card : T.card ≤ 3 * 2 ^ (2 * k + 2) := by
    calc T.card ≤ E.card + O.card := Finset.card_union_le E O
      _ = 2 ^ (2 * k + 3) + 2 ^ (2 * k + 2) := by rw [hE_card, hO_card]
      _ = 3 * 2 ^ (2 * k + 2) := by rw [pow_succ]; omega
  have hcomp : ∀ t : Fin (2 * k + 4) → Fin 2, t ∈ T ∨ (fun j => t j + 1) ∈ T := by
    intro t
    have hsum_flip : (∑ j : Fin (2 * k + 4), (t j + 1)) = ∑ j : Fin (2 * k + 4), t j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        even_nsmul_one k, add_zero]
    have hfin2 : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
    rcases hfin2 (∑ j : Fin (2 * k + 4), t j) with hs0 | hs1
    · exact Or.inl (Finset.mem_union_left O (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩))
    · rcases hfin2 (t ⟨0, by omega⟩) with ht0 | ht1
      · exact Or.inl (Finset.mem_union_right E (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, ht0⟩))
      · refine Or.inr (Finset.mem_union_right E (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩))
        · rw [hsum_flip]; exact hs1
        · dsimp only; rw [ht1]; decide
  have h := abbott_hanson_general (n := 2 * k + 4) (by omega) hA T
    (fun t ht => Finset.mem_union_left O (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)) hcomp
  change propertyBNumber (2 * k + 4) ≤
    (2 * k + 4) * sInf (counterexampleSizes (2 * k + 2)) + 3 * 2 ^ (2 * k + 2)
  exact le_trans h (Nat.add_le_add_left hT_card _)

/-- **Structural upper bound `m(5) ≤ 51` (Abbott–Hanson, 1969):** derived directly from the odd
recurrence and `m(3) = 7` (`5 * 7 + 16 = 51`). -/
theorem propertyBNumber_five_le : propertyBNumber 5 ≤ 51 := by
  have h := propertyBNumber_odd_recurrence 1
  rw [propertyBNumber_three_proof] at h
  omega

/-- Upper bound `Hypergraph.minChromaticEdges 5 3 ≤ 51`. -/
theorem minChromaticEdges_five_three_le : Hypergraph.minChromaticEdges 5 3 ≤ 51 := by
  rw [minChromaticEdges_three_eq_propertyBNumber (by decide)]
  exact_mod_cast propertyBNumber_five_le

end PropertyBNumber
