module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

/-!
# Proof of $m(3) = 7$

We prove that the third Property B number equals $7$:
- **Upper bound ($m(3) \le 7$):** the Fano plane on `Fin 7` is a $3$-uniform hypergraph with $7$
  edges that admits no proper $2$-colouring.
- **Lower bound ($m(3) \ge 7$):** every $3$-uniform family $F$ of at most $6$ sets has Property B.
  When $|F| \ge 4$, we pick three distinct edges $e_1, e_2, e_3 \in F$ and construct up to three
  pairwise disjoint pairs covering $e_1, e_2, e_3$, leaving at most $3$ uncovered edges. Forcing
  opposite colours on each pair makes the covered edges non-monochromatic while each remaining
  edge is monochromatic on at most a $1/4$ fraction of the restricted colouring space $\Omega$,
  yielding a proper $2$-colouring by finite counting.
-/

@[expose] public section

namespace Finset

/-- A family `F` of finite sets has **property B** (equivalently, chromatic number `2`) if there
is a `2`-colouring of the ground set under which no member of `F` is monochromatic. -/
def HasPropertyB {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ f : α → Fin 2, ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

end Finset

namespace PropertyBNumber

/-- An `n`-uniform finite set system that does not have Property B. -/
def IsCounterexample {m v : ℕ} (n : ℕ) (A : Fin m → Finset (Fin v)) : Prop :=
  (∀ i, (A i).card = n) ∧ ¬Finset.HasPropertyB (Finset.univ.image A)

/-- The possible edge counts of finite `n`-uniform hypergraphs without Property B. -/
def counterexampleSizes (n : ℕ) : Set ℕ :=
  {m | ∃ (v : ℕ) (A : Fin m → Finset (Fin v)), IsCounterexample n A}

/-- The Property B number `m(n)`: the minimum number of edges in an `n`-uniform hypergraph
without Property B. -/
noncomputable def propertyBNumber (n : ℕ) : ℕ :=
  sInf (counterexampleSizes n)

/-- Any `3`-uniform family of at most `6` sets has Property B: choose up to `3` pairwise
disjoint pairs covering at least `|F| - 3` edges, force opposite colours on each pair, and count
monochromatic edges among the remaining `≤ 3` edges. -/
theorem hasPropertyB_of_card_le_six {v : ℕ} {F : Finset (Finset (Fin v))}
    (hF : F.card ≤ 6) (h3 : ∀ e ∈ F, e.card = 3) : F.HasPropertyB := by
  have hmatch : ∃ (W : Finset (Fin v)) (φ : Fin v → Fin v),
      (∀ x, x ∉ W → φ x = x) ∧ (∀ w ∈ W, φ w ∉ W) ∧ Set.InjOn φ W ∧
      (F.filter (fun e => ∀ w ∈ W, ¬ (w ∈ e ∧ φ w ∈ e))).card ≤ 3 := by
    by_cases hle3 : F.card ≤ 3
    · exact ⟨∅, id, fun _ _ => rfl, by simp, by simp,
        le_trans (Finset.card_filter_le _ _) hle3⟩
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have hcard1 : 0 < (F.erase e₁).card := by rw [Finset.card_erase_of_mem he₁]; omega
    obtain ⟨e₂, he₂'⟩ := Finset.card_pos.mp hcard1
    have he₂ : e₂ ∈ F := Finset.mem_of_mem_erase he₂'
    have hcard2 : 0 < ((F.erase e₁).erase e₂).card := by
      rw [Finset.card_erase_of_mem he₂', Finset.card_erase_of_mem he₁]; omega
    obtain ⟨e₃, he₃'⟩ := Finset.card_pos.mp hcard2
    have he₃'' : e₃ ∈ F.erase e₁ := Finset.mem_of_mem_erase he₃'
    have he₃ : e₃ ∈ F := Finset.mem_of_mem_erase he₃''
    suffices hcov : ∃ (W : Finset (Fin v)) (φ : Fin v → Fin v),
        (∀ x, x ∉ W → φ x = x) ∧ (∀ w ∈ W, φ w ∉ W) ∧ Set.InjOn φ W ∧
        (∃ w ∈ W, w ∈ e₁ ∧ φ w ∈ e₁) ∧ (∃ w ∈ W, w ∈ e₂ ∧ φ w ∈ e₂) ∧
        (∃ w ∈ W, w ∈ e₃ ∧ φ w ∈ e₃) by
      obtain ⟨W, φ, hfix, hmap, hinj, hc₁, hc₂, hc₃⟩ := hcov
      refine ⟨W, φ, hfix, hmap, hinj, ?_⟩
      have hsub : F.filter (fun e => ∀ w ∈ W, ¬ (w ∈ e ∧ φ w ∈ e)) ⊆
          ((F.erase e₁).erase e₂).erase e₃ := by
        intro e he
        rw [Finset.mem_filter] at he
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
          Finset.mem_erase.mpr ⟨?_, he.1⟩⟩⟩
        · rintro rfl; obtain ⟨w, hw, h⟩ := hc₃; exact he.2 w hw h
        · rintro rfl; obtain ⟨w, hw, h⟩ := hc₂; exact he.2 w hw h
        · rintro rfl; obtain ⟨w, hw, h⟩ := hc₁; exact he.2 w hw h
      calc (F.filter _).card ≤ (((F.erase e₁).erase e₂).erase e₃).card := Finset.card_le_card hsub
        _ = F.card - 3 := by
            rw [Finset.card_erase_of_mem he₃', Finset.card_erase_of_mem he₂',
              Finset.card_erase_of_mem he₁]; omega
        _ ≤ 3 := by omega
    have of_inter (a b c : Finset (Fin v)) (hc : c.card = 3) (hab : 2 ≤ (a ∩ b).card) :
        ∃ (W : Finset (Fin v)) (φ : Fin v → Fin v),
          (∀ x, x ∉ W → φ x = x) ∧ (∀ w ∈ W, φ w ∉ W) ∧ Set.InjOn φ W ∧
          (∃ w ∈ W, w ∈ a ∧ φ w ∈ a) ∧ (∃ w ∈ W, w ∈ b ∧ φ w ∈ b) ∧
          (∃ w ∈ W, w ∈ c ∧ φ w ∈ c) := by
      obtain ⟨u₁, hu₁, w₁, hw₁, huw₁⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ∩ b).card)
      rw [Finset.mem_inter] at hu₁ hw₁
      by_cases hc₁ : w₁ ∈ c ∧ u₁ ∈ c
      · refine ⟨{w₁}, fun x => if x = w₁ then u₁ else x, ?_, ?_, ?_,
          ⟨w₁, by simp, hw₁.1, by simp [hu₁.1]⟩,
          ⟨w₁, by simp, hw₁.2, by simp [hu₁.2]⟩,
          ⟨w₁, by simp, hc₁.1, by simp [hc₁.2]⟩⟩
        · intro x hx; simp [Finset.mem_singleton.not.mp hx]
        · intro w hw; simp [Finset.mem_singleton.mp hw, huw₁]
        · intro x hx y hy _; rw [Finset.mem_coe, Finset.mem_singleton] at hx hy; rw [hx, hy]
      · have hsdiff : 1 < (c \ {u₁, w₁}).card := by
          have hle : (c ∩ {u₁, w₁}).card ≤ 1 := by
            by_contra hgt
            have h2 : (c ∩ {u₁, w₁}).card = 2 := by
              have := Finset.card_le_card (Finset.inter_subset_right (s₁ := c) (s₂ := {u₁, w₁}))
              rw [Finset.card_pair huw₁] at this; omega
            have heq : c ∩ {u₁, w₁} = {u₁, w₁} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                (by rw [Finset.card_pair huw₁, h2])
            have hsub : {u₁, w₁} ⊆ c := by rw [← heq]; exact Finset.inter_subset_left
            exact hc₁ ⟨hsub (by simp), hsub (by simp)⟩
          have := Finset.card_sdiff_add_card_inter c {u₁, w₁}
          omega
        obtain ⟨u₂, hu₂, w₂, hw₂, huw₂⟩ := Finset.one_lt_card.mp hsdiff
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu₂ hw₂
        refine ⟨{w₁, w₂}, fun x => if x = w₁ then u₁ else if x = w₂ then u₂ else x, ?_, ?_, ?_,
          ⟨w₁, by simp, hw₁.1, by simp [hu₁.1]⟩,
          ⟨w₁, by simp, hw₁.2, by simp [hu₁.2]⟩,
          ⟨w₂, by simp, hw₂.1, by simp [hw₂.2.2, hu₂.1]⟩⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [hx.1, hx.2]
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with rfl | rfl
          · simp [huw₁, Ne.symm hw₂.2.1]
          · simp [hw₂.2.2, hu₂.2.2, huw₂]
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rfl
          · simp [hw₂.2.2] at hxy; exact absurd hxy.symm hu₂.2.1
          · simp [hw₂.2.2] at hxy; exact absurd hxy hu₂.2.1
          · rfl
    by_cases h12 : 2 ≤ (e₁ ∩ e₂).card
    · exact of_inter e₁ e₂ e₃ (h3 e₃ he₃) h12
    by_cases h23 : 2 ≤ (e₂ ∩ e₃).card
    · obtain ⟨W, φ, h1, h2, h3', hb, hc, ha⟩ := of_inter e₂ e₃ e₁ (h3 e₁ he₁) h23
      exact ⟨W, φ, h1, h2, h3', ha, hb, hc⟩
    by_cases h31 : 2 ≤ (e₃ ∩ e₁).card
    · obtain ⟨W, φ, h1, h2, h3', hc, ha, hb⟩ := of_inter e₃ e₁ e₂ (h3 e₂ he₂) h31
      exact ⟨W, φ, h1, h2, h3', ha, hb, hc⟩
    have hpriv (a b c : Finset (Fin v)) (ha : a.card = 3)
        (hab : ¬ 2 ≤ (a ∩ b).card) (hac : ¬ 2 ≤ (a ∩ c).card) :
        ∃ w ∈ a, w ∉ b ∧ w ∉ c := by
      have hi : (a ∩ (b ∪ c)).card ≤ 2 := by
        rw [Finset.inter_union_distrib_left]
        exact le_trans (Finset.card_union_le _ _) (by omega)
      have hpos : 0 < (a \ (b ∪ c)).card := by
        have := Finset.card_sdiff_add_card_inter a (b ∪ c); omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hw
      exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
    have h13 : ¬ 2 ≤ (e₁ ∩ e₃).card := by rwa [Finset.inter_comm]
    have h21 : ¬ 2 ≤ (e₂ ∩ e₁).card := by rwa [Finset.inter_comm]
    have h32 : ¬ 2 ≤ (e₃ ∩ e₂).card := by rwa [Finset.inter_comm]
    obtain ⟨w₁, hw₁, hw₁2, hw₁3⟩ := hpriv e₁ e₂ e₃ (h3 e₁ he₁) h12 h13
    obtain ⟨w₂, hw₂, hw₂1, hw₂3⟩ := hpriv e₂ e₁ e₃ (h3 e₂ he₂) h21 h23
    obtain ⟨w₃, hw₃, hw₃1, hw₃2⟩ := hpriv e₃ e₁ e₂ (h3 e₃ he₃) h31 h32
    set A₁ := e₁.erase w₁
    set A₂ := e₂.erase w₂
    set A₃ := e₃.erase w₃
    have hA₁ : A₁.card = 2 := by rw [Finset.card_erase_of_mem hw₁, h3 e₁ he₁]
    have hA₂ : A₂.card = 2 := by rw [Finset.card_erase_of_mem hw₂, h3 e₂ he₂]
    have hA₃ : A₃.card = 2 := by rw [Finset.card_erase_of_mem hw₃, h3 e₃ he₃]
    obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < A₃.card)
    set B₁ := A₁.erase u₃
    set B₂ := A₂.erase u₃
    have hB₁ : 0 < B₁.card := by
      by_cases h : u₃ ∈ A₁
      · rw [Finset.card_erase_of_mem h]; omega
      · change 0 < (A₁.erase u₃).card; rw [Finset.erase_eq_of_notMem h]; omega
    have hB₂ : 0 < B₂.card := by
      by_cases h : u₃ ∈ A₂
      · rw [Finset.card_erase_of_mem h]; omega
      · change 0 < (A₂.erase u₃).card; rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ : ∃ u₁ ∈ B₁, ∃ u₂ ∈ B₂, u₁ ≠ u₂ := by
      by_contra hall
      push Not at hall
      obtain ⟨x, hx₁⟩ := Finset.card_pos.mp hB₁
      obtain ⟨y, hy₂⟩ := Finset.card_pos.mp hB₂
      have hxy : x = y := hall x hx₁ y hy₂
      subst hxy
      have hB₁_eq : B₁ = {x} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hx₁, fun z hz => hall z hz x hy₂⟩
      have hB₂_eq : B₂ = {x} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hy₂, fun z hz => (hall x hx₁ z hz).symm⟩
      have hu₃A₁ : u₃ ∈ A₁ := by
        by_contra hnot
        have : B₁ = A₁ := Finset.erase_eq_of_notMem hnot
        have hc := congr_arg Finset.card (this.symm.trans hB₁_eq)
        simp [hA₁] at hc
      have hu₃A₂ : u₃ ∈ A₂ := by
        by_contra hnot
        have : B₂ = A₂ := Finset.erase_eq_of_notMem hnot
        have hc := congr_arg Finset.card (this.symm.trans hB₂_eq)
        simp [hA₂] at hc
      have hxu₃ : x ≠ u₃ := Finset.ne_of_mem_erase hx₁
      have hsub : {x, u₃} ⊆ e₁ ∩ e₂ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₁),
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy₂)⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hu₃A₁, Finset.mem_of_mem_erase hu₃A₂⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hxu₃] at this
      exact h12 this
    have hu₁e : u₁ ∈ e₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₁)
    have hu₂e : u₂ ∈ e₂ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₂)
    have hu₃e : u₃ ∈ e₃ := Finset.mem_of_mem_erase hu₃
    have hu₁₃ : u₁ ≠ u₃ := Finset.ne_of_mem_erase hu₁
    have hu₂₃ : u₂ ≠ u₃ := Finset.ne_of_mem_erase hu₂
    have hu₁w₁ : u₁ ≠ w₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₁)
    have hu₂w₂ : u₂ ≠ w₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₂)
    have hu₃w₃ : u₃ ≠ w₃ := Finset.ne_of_mem_erase hu₃
    have hu₁w₂ : u₁ ≠ w₂ := fun h => hw₂1 (h ▸ hu₁e)
    have hu₁w₃ : u₁ ≠ w₃ := fun h => hw₃1 (h ▸ hu₁e)
    have hu₂w₁ : u₂ ≠ w₁ := fun h => hw₁2 (h ▸ hu₂e)
    have hu₂w₃ : u₂ ≠ w₃ := fun h => hw₃2 (h ▸ hu₂e)
    have hu₃w₁ : u₃ ≠ w₁ := fun h => hw₁3 (h ▸ hu₃e)
    have hu₃w₂ : u₃ ≠ w₂ := fun h => hw₂3 (h ▸ hu₃e)
    have hw₁₂ : w₁ ≠ w₂ := fun h => hw₂1 (h ▸ hw₁)
    have hw₁₃ : w₁ ≠ w₃ := fun h => hw₃1 (h ▸ hw₁)
    have hw₂₃ : w₂ ≠ w₃ := fun h => hw₃2 (h ▸ hw₂)
    refine ⟨{w₁, w₂, w₃},
      fun x => if x = w₁ then u₁ else if x = w₂ then u₂ else if x = w₃ then u₃ else x,
      ?_, ?_, ?_,
      ⟨w₁, by simp, hw₁, by simp [hu₁e]⟩,
      ⟨w₂, by simp, hw₂, by simp [hw₁₂.symm, hu₂e]⟩,
      ⟨w₃, by simp, hw₃, by simp [hw₁₃.symm, hw₂₃.symm, hu₃e]⟩⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2.1, hx.2.2]
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · simp [hu₁w₁, hu₁w₂, hu₁w₃]
      · simp [hw₁₂.symm, hu₂w₁, hu₂w₂, hu₂w₃]
      · simp [hw₁₃.symm, hw₂₃.symm, hu₃w₁, hu₃w₂, hu₃w₃]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · rfl
      · simp [hw₁₂.symm] at hxy; exact absurd hxy hu₁₂
      · simp [hw₁₃.symm, hw₂₃.symm] at hxy; exact absurd hxy hu₁₃
      · simp [hw₁₂.symm] at hxy; exact absurd hxy.symm hu₁₂
      · rfl
      · simp [hw₁₂.symm, hw₁₃.symm, hw₂₃.symm] at hxy; exact absurd hxy hu₂₃
      · simp [hw₁₃.symm, hw₂₃.symm] at hxy; exact absurd hxy.symm hu₁₃
      · simp [hw₁₂.symm, hw₁₃.symm, hw₂₃.symm] at hxy; exact absurd hxy.symm hu₂₃
      · rfl
  obtain ⟨W, φ, hfix, hmap, hinj, hrem⟩ := hmatch
  have hφ_notMem : ∀ x, φ x ∉ W := fun x => by
    by_cases hx : x ∈ W
    · exact hmap x hx
    · rw [hfix x hx]; exact hx
  let Ω := {x : Fin v // x ∉ W} → Fin 2
  let δ : Fin v → Fin 2 := fun x => if x ∈ W then 1 else 0
  let lift (f : Ω) (x : Fin v) : Fin 2 := f ⟨φ x, hφ_notMem x⟩ + δ x
  let Frem := F.filter (fun e => ∀ w ∈ W, ¬ (w ∈ e ∧ φ w ∈ e))
  let bad (e : Finset (Fin v)) : Finset Ω :=
    Finset.univ.filter (fun f => ∀ x ∈ e, ∀ y ∈ e, lift f x = lift f y)
  have hbad_le : ∀ e ∈ Frem, 4 * (bad e).card ≤ Fintype.card Ω := by
    intro e he
    rw [Finset.mem_filter] at he
    have he3 : e.card = 3 := h3 e he.1
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp he3
    have hφ_inj : ∀ x ∈ ({a, b, c} : Finset (Fin v)), ∀ y ∈ ({a, b, c} : Finset (Fin v)),
        φ x = φ y → x = y := by
      intro x hx y hy hxy
      by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
      · exact hinj hxW hyW hxy
      · rw [hfix y hyW] at hxy; exfalso; exact he.2 x hxW ⟨hx, hxy ▸ hy⟩
      · rw [hfix x hxW] at hxy; exfalso; exact he.2 y hyW ⟨hy, hxy.symm ▸ hx⟩
      · rw [hfix x hxW, hfix y hyW] at hxy; exact hxy
    let p₁ : {x : Fin v // x ∉ W} := ⟨φ a, hφ_notMem a⟩
    let p₂ : {x : Fin v // x ∉ W} := ⟨φ b, hφ_notMem b⟩
    let p₃ : {x : Fin v // x ∉ W} := ⟨φ c, hφ_notMem c⟩
    have hp₁₂ : p₁ ≠ p₂ := fun h => hab (hφ_inj a (by simp) b (by simp) (congr_arg Subtype.val h))
    have hp₁₃ : p₁ ≠ p₃ := fun h => hac (hφ_inj a (by simp) c (by simp) (congr_arg Subtype.val h))
    have hp₂₃ : p₂ ≠ p₃ := fun h => hbc (hφ_inj b (by simp) c (by simp) (congr_arg Subtype.val h))
    let ψ : Fin 2 × Fin 2 × {f : Ω // f ∈ bad {a, b, c}} → Ω :=
      fun ⟨t₁, t₂, f⟩ z => f.1 z + (if z = p₂ then t₁ else 0) + (if z = p₃ then t₂ else 0)
    have hψ : Function.Injective ψ := by
      rintro ⟨t₁, t₂, ⟨f, hf⟩⟩ ⟨t₁', t₂', ⟨f', hf'⟩⟩ heq
      have hf_eq := (Finset.mem_filter.mp hf).2
      have hf'_eq := (Finset.mem_filter.mp hf').2
      have h1 : f p₁ = f' p₁ := by
        have := congr_fun heq p₁
        simpa [ψ, hp₁₂, hp₁₃] using this
      have hfb : f p₂ = f' p₂ := by
        have hfa := hf_eq a (by simp) b (by simp)
        have hfa' := hf'_eq a (by simp) b (by simp)
        simp only [lift] at hfa hfa'
        change f p₁ + δ a = f p₂ + δ b at hfa
        change f' p₁ + δ a = f' p₂ + δ b at hfa'
        rw [h1] at hfa
        exact add_right_cancel (hfa.symm.trans hfa')
      have hfc : f p₃ = f' p₃ := by
        have hfa := hf_eq a (by simp) c (by simp)
        have hfa' := hf'_eq a (by simp) c (by simp)
        simp only [lift] at hfa hfa'
        change f p₁ + δ a = f p₃ + δ c at hfa
        change f' p₁ + δ a = f' p₃ + δ c at hfa'
        rw [h1] at hfa
        exact add_right_cancel (hfa.symm.trans hfa')
      have ht₁ : t₁ = t₁' := by
        have := congr_fun heq p₂
        simp only [ψ, hp₂₃, ite_true, ite_false, add_zero] at this
        rw [hfb] at this
        exact add_left_cancel this
      have ht₂ : t₂ = t₂' := by
        have := congr_fun heq p₃
        simp only [ψ, hp₂₃.symm, ite_true, ite_false, add_zero] at this
        rw [hfc] at this
        exact add_left_cancel this
      subst ht₁; subst ht₂
      have hff : f = f' := by
        funext z
        have := congr_fun heq z
        simp only [ψ] at this
        exact add_right_cancel (add_right_cancel this)
      subst hff; rfl
    have hcard : 2 * (2 * (bad {a, b, c}).card) ≤ Fintype.card Ω := by
      simpa [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective ψ hψ
    omega
  have hsum : 4 * (Frem.biUnion bad).card ≤ Frem.card * Fintype.card Ω := by
    calc 4 * (Frem.biUnion bad).card
        ≤ 4 * ∑ e ∈ Frem, (bad e).card := Nat.mul_le_mul_left 4 Finset.card_biUnion_le
      _ = ∑ e ∈ Frem, 4 * (bad e).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _e ∈ Frem, Fintype.card Ω := Finset.sum_le_sum hbad_le
      _ = Frem.card * Fintype.card Ω := by simp
  have hlt : (Frem.biUnion bad).card < (Finset.univ : Finset Ω).card := by
    have hpos : 0 < Fintype.card Ω := Fintype.card_pos
    rw [Finset.card_univ]
    nlinarith
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨lift f, fun e he => ?_⟩
  by_cases hcov : ∃ w ∈ W, w ∈ e ∧ φ w ∈ e
  · obtain ⟨w, hw, hwe, hφwe⟩ := hcov
    refine ⟨w, hwe, φ w, hφwe, ?_⟩
    have hφw := hmap w hw
    intro heq
    simp only [lift, δ, hw, hφw, hfix (φ w) hφw, ite_true, ite_false] at heq
    exact absurd (add_left_cancel heq) (by decide)
  · have he' : e ∈ Frem := Finset.mem_filter.mpr ⟨he, fun w hw h => hcov ⟨w, hw, h⟩⟩
    have hnotbad : f ∉ bad e := fun hb => hf (Finset.mem_biUnion.mpr ⟨e, he', hb⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hnotbad
    push Not at hnotbad
    exact hnotbad

/-- The third Property B number is `m(3) = 7`. -/
theorem propertyBNumber_three_proof : propertyBNumber 3 = 7 := by
  have h7 : 7 ∈ counterexampleSizes 3 := by
    refine ⟨7, ![{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}],
      by decide, ?_⟩
    rintro ⟨f, hf⟩
    have hline : ∀ a b c : Fin 7, ({a, b, c} : Finset (Fin 7)) ∈ Finset.univ.image
        ![{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}] →
        ¬ (f a = f b ∧ f b = f c) := by
      rintro a b c hmem ⟨hab, hbc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hf _ hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        exact hxy (by simp [hab, hbc])
    have hcheck : ∀ c0 c1 c2 c3 c4 c5 c6 : Fin 2,
        (c0 = c1 ∧ c1 = c3) ∨ (c1 = c2 ∧ c2 = c4) ∨ (c2 = c3 ∧ c3 = c5) ∨
        (c3 = c4 ∧ c4 = c6) ∨ (c4 = c5 ∧ c5 = c0) ∨ (c5 = c6 ∧ c6 = c1) ∨
        (c6 = c0 ∧ c0 = c2) := by decide
    rcases hcheck (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) with
      h | h | h | h | h | h | h
    · exact hline 0 1 3 (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) h
    · exact hline 1 2 4 (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩) h
    · exact hline 2 3 5 (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩) h
    · exact hline 3 4 6 (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩) h
    · exact hline 4 5 0 (Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩) h
    · exact hline 5 6 1 (Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩) h
    · exact hline 6 0 2 (Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩) h
  refine le_antisymm (Nat.sInf_le h7) (le_csInf ⟨7, h7⟩ fun m ⟨v, A, hc, hB⟩ => ?_)
  by_contra hm
  have hcard : (Finset.univ.image A).card ≤ 6 := by
    calc (Finset.univ.image A).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
      _ ≤ 6 := by omega
  refine hB (hasPropertyB_of_card_le_six hcard fun e he => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
  exact hc i

end PropertyBNumber
