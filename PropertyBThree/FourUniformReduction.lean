module

public import PropertyBThree.AbbottHanson
public import PropertyBThree.ChromaticBridge
public import PropertyBThree.PluharSchmidt
public import PropertyBThree.SeymourMinEdges

/-!
# Fixed-Vertex Property B Bounds and Structural Reduction for $m(4)$

While the upper bound $m(4) \le 23$ is established explicitly by the 11-vertex Seymour–Toft
hypergraph (`PropertyBThree/SeymourFour.lean`), the matching lower bound $m(4) \ge 23$
(Östergård 2014) has no known short human proof and relies on exhaustive canonical-isomorphism
computer search.

This module formalizes the exact fixed-vertex theorems and structural search-space reductions
for $m(4)$ (and general $n$) that are provable directly inside Lean 4:

- **Balanced-split double counting (`choose_le_card_mul_monochromatic_splits`):**
  for any $n$-uniform hypergraph $F$ on vertex set $V$ without Property B and any split size $a$,
  $$\binom{|V|}{a} \le |F| \cdot \left(\binom{|V| - n}{a - n} + \binom{|V| - n}{a}\right)$$
  (taking $\binom{|V| - n}{a - n} = 0$ when $a < n$).
- **Exact fixed-vertex numbers $m_v(n)$ (`fixedVertexPropertyBNumber`):**
  - Exact characterization at $v = 2n - 1$ (`not_hasPropertyB_iff_eq_powersetCard`): on $2n - 1$
    vertices, an $n$-uniform hypergraph lacks Property B iff it is the complete hypergraph
    $\binom{V}{n}$.
  - `fixedVertexPropertyBNumber_two_mul_sub_one`: $m_{2n - 1}(n) = \binom{2n - 1}{n}$ for all $n \ge 1$.
  - `fixedVertexPropertyBNumber_two_mul`: $m_{2n}(n) = \binom{2n - 1}{n}$ for all $n \ge 1$.
  - Concrete exact values: $m_7(4) = m_8(4) = 35$ and $m_9(5) = m_{10}(5) = 126$.
  - Fixed-vertex lower bounds for $n = 4$: $m_9(4), m_{10}(4) \ge 21$, $m_{11}(4), m_{12}(4) \ge 17$,
    $m_{13}(4), m_{14}(4) \ge 15$.
  - Fixed-vertex lower bounds for $n = 5$: $m_{11}(5), m_{12}(5) \ge 66$ (ruling out $|V| \le 12$
    for any $5$-uniform counterexample with $\le 51$ edges).
- **Improved unconditional bound $m(4) \ge 15$ (`fifteen_le_propertyBNumber_four`):**
  combining Seymour's Theorem ($|V| \le |F|$) with the balanced-split lower bounds for
  $v \in \{7, \dots, 14\}$ upgrades Pluhár's $m(4) \ge 13$ to $15 \le m(4) \le 23$.
- **Minimum active vertex degree (`two_le_vertex_degree_of_minimal`):**
  every active vertex of a minimally non-2-colourable $n$-uniform hypergraph ($n \ge 2$) has
  degree $\ge 2$.
- **Östergård search-space reduction (`minimal_four_uniform_counterexample_structure`):**
  every minimal $4$-uniform counterexample to $m(4) \ge 23$ (i.e. $|F| \le 22$) satisfies
  $9 \le |V| \le |F| \le 22$, $15 \le |F|$, minimum active degree $\ge 2$, and the sharper
  order-dependent floors ($|V| \le 10 \Rightarrow |F| \ge 21$, $|V| \le 12 \Rightarrow |F| \ge 17$).
-/

@[expose] public section

namespace PropertyBNumber

/-! ### Balanced-Split Double Counting -/

/-- Exact count of `a`-subsets of `V` that contain a fixed `n`-subset `e ⊆ V`. -/
private theorem card_powersetCard_superset {α : Type*} [DecidableEq α]
    {V e : Finset α} {n a : ℕ} (heV : e ⊆ V) (he : e.card = n) :
    ((V.powersetCard a).filter fun S => e ⊆ S).card =
      if n ≤ a then (V.card - n).choose (a - n) else 0 := by
  by_cases hna : n ≤ a
  · simp only [hna, ↓reduceIte]
    have hdisj_compl : ∀ T ∈ (V \ e).powersetCard (a - n), Disjoint e T := fun T hT =>
      Disjoint.mono_right (Finset.mem_powersetCard.mp hT).1 Finset.disjoint_sdiff
    let fwd : Finset α → Finset α := fun T => e ∪ T
    have hEq : (V.powersetCard a).filter (fun S => e ⊆ S) =
        ((V \ e).powersetCard (a - n)).image fwd := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, fwd]
      constructor
      · rintro ⟨⟨hSV, hSa⟩, heS⟩
        refine ⟨S \ e, ⟨Finset.sdiff_subset_sdiff hSV (Finset.Subset.refl e), ?_⟩,
          Finset.union_sdiff_of_subset heS⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr heS, hSa, he]
      · rintro ⟨T, ⟨hTVe, hTcard⟩, rfl⟩
        have hdisj : Disjoint e T := Disjoint.mono_right hTVe Finset.disjoint_sdiff
        refine ⟨⟨Finset.union_subset heV (hTVe.trans Finset.sdiff_subset), ?_⟩,
          Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, he, hTcard]
        omega
    have hinj : Set.InjOn fwd (((V \ e).powersetCard (a - n)) : Set (Finset α)) := by
      intro T₁ hT₁ T₂ hT₂ hEq'
      have hd1 : Disjoint e T₁ := hdisj_compl T₁ hT₁
      have hd2 : Disjoint e T₂ := hdisj_compl T₂ hT₂
      change e ∪ T₁ = e ∪ T₂ at hEq'
      calc T₁ = (e ∪ T₁) \ e := (Finset.union_sdiff_cancel_left hd1).symm
        _ = (e ∪ T₂) \ e := by rw [hEq']
        _ = T₂ := Finset.union_sdiff_cancel_left hd2
    rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr heV, he]
  · simp only [hna, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS heS
    have hle : e.card ≤ S.card := Finset.card_le_card heS
    rw [he, (Finset.mem_powersetCard.mp hS).2] at hle
    omega

/-- Exact count of `a`-subsets of `V` disjoint from a fixed `n`-subset `e ⊆ V`. -/
private theorem card_powersetCard_disjoint {α : Type*} [DecidableEq α]
    {V e : Finset α} {n a : ℕ} (heV : e ⊆ V) (he : e.card = n) :
    ((V.powersetCard a).filter fun S => e ⊆ V \ S).card = (V.card - n).choose a := by
  have hEq : (V.powersetCard a).filter (fun S => e ⊆ V \ S) = (V \ e).powersetCard a := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSV, hSa⟩, heVS⟩
      refine ⟨fun x hxS => Finset.mem_sdiff.mpr ⟨hSV hxS, fun hxe =>
        (Finset.mem_sdiff.mp (heVS hxe)).2 hxS⟩, hSa⟩
    · rintro ⟨hSVe, hSa⟩
      refine ⟨⟨hSVe.trans Finset.sdiff_subset, hSa⟩, fun x hxe =>
        Finset.mem_sdiff.mpr ⟨heV hxe, fun hxS => (Finset.mem_sdiff.mp (hSVe hxS)).2 hxe⟩⟩
  rw [hEq, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr heV, he]

/-- **Balanced-split double counting:** if an `n`-uniform hypergraph `F` with edges in `V` does
not have Property B, then every `a`-subset `S ⊆ V` must either contain or be disjoint from some
edge of `F`, yielding
$$\binom{|V|}{a} \le |F| \cdot \left(\binom{|V| - n}{a - n} + \binom{|V| - n}{a}\right).$$ -/
theorem choose_le_card_mul_monochromatic_splits {α : Type*} [DecidableEq α]
    {n a : ℕ} {V : Finset α} {F : Finset (Finset α)}
    (hunif : ∀ e ∈ F, e.card = n) (hsub : ∀ e ∈ F, e ⊆ V) (hnoB : ¬ F.HasPropertyB) :
    V.card.choose a ≤
      F.card * ((if n ≤ a then (V.card - n).choose (a - n) else 0) + (V.card - n).choose a) := by
  classical
  let hit (e : Finset α) : Finset (Finset α) :=
    (V.powersetCard a).filter fun S => e ⊆ S ∨ e ⊆ V \ S
  have hcover : V.powersetCard a ⊆ F.biUnion hit := by
    intro S hS
    have hSV : S ⊆ V := (Finset.mem_powersetCard.mp hS).1
    by_contra hnot
    refine hnoB ⟨fun x => if x ∈ S then 0 else 1, fun e he => ?_⟩
    have hnot_hit : S ∉ hit e := fun hh => hnot (Finset.mem_biUnion.mpr ⟨e, he, hh⟩)
    simp only [hit, Finset.mem_filter, hS, true_and, not_or] at hnot_hit
    obtain ⟨x, hxe, hxS⟩ := Finset.not_subset.mp hnot_hit.1
    obtain ⟨y, hye, hyVS⟩ := Finset.not_subset.mp hnot_hit.2
    have hyS : y ∈ S := by
      by_contra hynot
      exact hyVS (Finset.mem_sdiff.mpr ⟨hsub e he hye, hynot⟩)
    exact ⟨y, hye, x, hxe, by simp [hyS, hxS]⟩
  have hhit_le : ∀ e ∈ F, (hit e).card ≤
      (if n ≤ a then (V.card - n).choose (a - n) else 0) + (V.card - n).choose a := by
    intro e he
    have hunion : hit e =
        ((V.powersetCard a).filter fun S => e ⊆ S) ∪
        ((V.powersetCard a).filter fun S => e ⊆ V \ S) := by
      ext S
      simp only [hit, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hunion]
    calc (((V.powersetCard a).filter fun S => e ⊆ S) ∪
            ((V.powersetCard a).filter fun S => e ⊆ V \ S)).card
        ≤ ((V.powersetCard a).filter fun S => e ⊆ S).card +
          ((V.powersetCard a).filter fun S => e ⊆ V \ S).card := Finset.card_union_le _ _
      _ = (if n ≤ a then (V.card - n).choose (a - n) else 0) + (V.card - n).choose a := by
            rw [card_powersetCard_superset (hsub e he) (hunif e he),
              card_powersetCard_disjoint (hsub e he) (hunif e he)]
  calc V.card.choose a
      = (V.powersetCard a).card := (Finset.card_powersetCard a V).symm
    _ ≤ (F.biUnion hit).card := Finset.card_le_card hcover
    _ ≤ ∑ e ∈ F, (hit e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, ((if n ≤ a then (V.card - n).choose (a - n) else 0) + (V.card - n).choose a) :=
          Finset.sum_le_sum hhit_le
    _ = F.card * ((if n ≤ a then (V.card - n).choose (a - n) else 0) + (V.card - n).choose a) := by
          rw [Finset.sum_const, smul_eq_mul]

/-! ### Exact Fixed-Vertex Characterization at $v = 2n - 1$ and $v = 2n$ -/

/-- **Exact characterization on `2 * n - 1` vertices:** an `n`-uniform hypergraph `F` with edges
in `V` (`|V| = 2 * n - 1`, `n ≥ 1`) lacks Property B if and only if `F = V.powersetCard n`. -/
theorem not_hasPropertyB_iff_eq_powersetCard {α : Type*} [DecidableEq α]
    {n : ℕ} (hn : 1 ≤ n) {V : Finset α} (hV : V.card = 2 * n - 1)
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = n) (hsub : ∀ e ∈ F, e ⊆ V) :
    ¬ F.HasPropertyB ↔ F = V.powersetCard n := by
  classical
  constructor
  · intro hnoB
    have hF_sub : F ⊆ V.powersetCard n := fun e he =>
      Finset.mem_powersetCard.mpr ⟨hsub e he, hunif e he⟩
    refine Finset.eq_of_subset_of_card_le hF_sub ?_
    have hsplit := choose_le_card_mul_monochromatic_splits (a := n - 1) hunif hsub hnoB
    have hnot : ¬ (n ≤ n - 1) := by omega
    have hsubV : 2 * n - 1 - n = n - 1 := by omega
    simp only [hV, hnot, ↓reduceIte, zero_add, hsubV, Nat.choose_self, mul_one] at hsplit
    have hsymm : (2 * n - 1).choose (n - 1) = (2 * n - 1).choose n := by
      have h := Nat.choose_symm (by omega : n ≤ 2 * n - 1)
      have hdiff : 2 * n - 1 - n = n - 1 := by omega
      rw [hdiff] at h
      exact h
    rw [Finset.card_powersetCard, hV, ← hsymm]
    exact hsplit
  · rintro rfl ⟨c, hc⟩
    let S₀ : Finset α := V.filter fun x => c x = 0
    let S₁ : Finset α := V.filter fun x => c x = 1
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_filter]
      intro x _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
    have hunion : S₀ ∪ S₁ = V := by
      ext x
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        rcases h2 (c x) with h0 | h1
        · exact Or.inl ⟨hx, h0⟩
        · exact Or.inr ⟨hx, h1⟩
    have hsum : S₀.card + S₁.card = 2 * n - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hV]
    rcases (by omega : n ≤ S₀.card ∨ n ≤ S₁.card) with h0 | h1
    · obtain ⟨e, heS, hecard⟩ := Finset.exists_subset_card_eq h0
      have hemem : e ∈ V.powersetCard n :=
        Finset.mem_powersetCard.mpr ⟨heS.trans (Finset.filter_subset _ _), hecard⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hc e hemem
      exact hxy ((Finset.mem_filter.mp (heS hx)).2.trans (Finset.mem_filter.mp (heS hy)).2.symm)
    · obtain ⟨e, heS, hecard⟩ := Finset.exists_subset_card_eq h1
      have hemem : e ∈ V.powersetCard n :=
        Finset.mem_powersetCard.mpr ⟨heS.trans (Finset.filter_subset _ _), hecard⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hc e hemem
      exact hxy ((Finset.mem_filter.mp (heS hx)).2.trans (Finset.mem_filter.mp (heS hy)).2.symm)

/-- Fixed-vertex counterexample sizes: edge counts of `n`-uniform hypergraphs on `Fin v`
lacking Property B. -/
def fixedVertexCounterexampleSizes (v n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : Finset (Finset (Fin v)), H.IsUniform n ∧ H.card = m ∧ ¬ H.HasPropertyB}

/-- Fixed-vertex Property B number `m_v(n)`: minimum number of edges in an `n`-uniform hypergraph
on at most `v` vertices without Property B. -/
noncomputable def fixedVertexPropertyBNumber (v n : ℕ) : ℕ :=
  sInf (fixedVertexCounterexampleSizes v n)

theorem fixedVertexCounterexampleSizes_nonempty {v n : ℕ} (hn : 1 ≤ n) (hv : 2 * n - 1 ≤ v) :
    (fixedVertexCounterexampleSizes v n).Nonempty := by
  classical
  let emb : Fin (2 * n - 1) ↪ Fin v :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (congr_arg (Fin.val : Fin v → ℕ) h)⟩
  let V₀ : Finset (Fin v) := Finset.univ.map emb
  have hV₀ : V₀.card = 2 * n - 1 := by simp [V₀]
  let H : Finset (Finset (Fin v)) := V₀.powersetCard n
  refine ⟨H.card, H, fun e he => (Finset.mem_powersetCard.mp he).2, rfl, ?_⟩
  exact (not_hasPropertyB_iff_eq_powersetCard hn hV₀
    (fun e he => (Finset.mem_powersetCard.mp he).2)
    (fun e he => (Finset.mem_powersetCard.mp he).1)).mpr rfl

/-- Exact fixed-vertex formula: `m_{2n - 1}(n) = C(2n - 1, n)` for all `n ≥ 1`. -/
theorem fixedVertexPropertyBNumber_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    fixedVertexPropertyBNumber (2 * n - 1) n = (2 * n - 1).choose n := by
  apply le_antisymm
  · let H := (Finset.univ : Finset (Fin (2 * n - 1))).powersetCard n
    have hcard : H.card = (2 * n - 1).choose n := by simp [H, Finset.card_powersetCard]
    rw [← hcard]
    exact Nat.sInf_le ⟨H, fun e he => (Finset.mem_powersetCard.mp he).2, rfl,
      not_hasPropertyB_complete hn⟩
  · refine le_csInf (fixedVertexCounterexampleSizes_nonempty hn le_rfl) ?_
    rintro m ⟨H, hunif, rfl, hnoB⟩
    have hEq := (not_hasPropertyB_iff_eq_powersetCard hn (V := Finset.univ) (by simp)
      hunif (fun e _ => Finset.subset_univ e)).mp hnoB
    rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact fixed-vertex formula: `m_{2n}(n) = C(2n - 1, n)` for all `n ≥ 1`. -/
theorem fixedVertexPropertyBNumber_two_mul {n : ℕ} (hn : 1 ≤ n) :
    fixedVertexPropertyBNumber (2 * n) n = (2 * n - 1).choose n := by
  apply le_antisymm
  · let emb : Fin (2 * n - 1) ↪ Fin (2 * n) :=
      ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (congr_arg (Fin.val : Fin (2 * n) → ℕ) h)⟩
    let V₀ : Finset (Fin (2 * n)) := Finset.univ.map emb
    have hV₀ : V₀.card = 2 * n - 1 := by simp [V₀]
    let H : Finset (Finset (Fin (2 * n))) := V₀.powersetCard n
    have hcard : H.card = (2 * n - 1).choose n := by
      rw [Finset.card_powersetCard, hV₀]
    have hnoB : ¬ H.HasPropertyB :=
      (not_hasPropertyB_iff_eq_powersetCard hn hV₀
        (fun e he => (Finset.mem_powersetCard.mp he).2)
        (fun e he => (Finset.mem_powersetCard.mp he).1)).mpr rfl
    rw [← hcard]
    exact Nat.sInf_le ⟨H, fun e he => (Finset.mem_powersetCard.mp he).2, rfl, hnoB⟩
  · refine le_csInf (fixedVertexCounterexampleSizes_nonempty hn (by omega)) ?_
    rintro m ⟨H, hunif, rfl, hnoB⟩
    have hsplit := choose_le_card_mul_monochromatic_splits (V := Finset.univ) (a := n)
      hunif (fun e _ => Finset.subset_univ e) hnoB
    simp only [Finset.card_univ, Fintype.card_fin, le_refl, ↓reduceIte, Nat.sub_self,
      Nat.choose_zero_right] at hsplit
    have h2n : 2 * n - n = n := by omega
    rw [h2n, Nat.choose_self, choose_two_mul_eq_two_mul_pred hn] at hsplit
    omega

/-- Concrete exact fixed-vertex numbers for `n = 4` and `n = 5`. -/
theorem fixedVertexPropertyBNumber_seven_four : fixedVertexPropertyBNumber 7 4 = 35 := by
  have h := fixedVertexPropertyBNumber_two_mul_sub_one (n := 4) (by decide)
  exact h.trans (by decide)

theorem fixedVertexPropertyBNumber_eight_four : fixedVertexPropertyBNumber 8 4 = 35 := by
  have h := fixedVertexPropertyBNumber_two_mul (n := 4) (by decide)
  exact h.trans (by decide)

theorem fixedVertexPropertyBNumber_nine_five : fixedVertexPropertyBNumber 9 5 = 126 := by
  have h := fixedVertexPropertyBNumber_two_mul_sub_one (n := 5) (by decide)
  exact h.trans (by decide)

theorem fixedVertexPropertyBNumber_ten_five : fixedVertexPropertyBNumber 10 5 = 126 := by
  have h := fixedVertexPropertyBNumber_two_mul (n := 5) (by decide)
  exact h.trans (by decide)

/-- Fixed-vertex lower bounds for `n = 4` obtained from balanced splits. -/
theorem card_ge_of_four_uniform_support {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = 4) (hnoB : ¬ F.HasPropertyB) :
    ((F.biUnion id).card ≤ 8 → 35 ≤ F.card) ∧
    ((F.biUnion id).card ≤ 10 → 21 ≤ F.card) ∧
    ((F.biUnion id).card ≤ 12 → 17 ≤ F.card) ∧
    ((F.biUnion id).card ≤ 14 → 15 ≤ F.card) := by
  set V : Finset α := F.biUnion id
  have hsub : ∀ e ∈ F, e ⊆ V := fun e he x hx => Finset.mem_biUnion.mpr ⟨e, he, hx⟩
  have hge7 : 7 ≤ V.card := by
    by_contra hlt
    exact hnoB (hasPropertyB_of_support_card_le (n := 4) (by decide) hunif (by change V.card ≤ 6; omega))
  have hbound : ∀ (v a : ℕ), V.card = v →
      v.choose a ≤ F.card * ((if 4 ≤ a then (v - 4).choose (a - 4) else 0) + (v - 4).choose a) := by
    intro v a hv
    have h := choose_le_card_mul_monochromatic_splits (V := V) (a := a) hunif hsub hnoB
    rwa [hv] at h
  have h7 : V.card = 7 → 35 ≤ F.card := fun hv => by
    have h := hbound 7 3 hv
    have h1 : 35 ≤ F.card * 1 := h
    omega
  have h8 : V.card = 8 → 35 ≤ F.card := fun hv => by
    have h := hbound 8 4 hv
    have h1 : 70 ≤ F.card * 2 := h
    omega
  have h9 : V.card = 9 → 21 ≤ F.card := fun hv => by
    have h := hbound 9 4 hv
    have h1 : 126 ≤ F.card * 6 := h
    omega
  have h10 : V.card = 10 → 21 ≤ F.card := fun hv => by
    have h := hbound 10 5 hv
    have h1 : 252 ≤ F.card * 12 := h
    omega
  have h11 : V.card = 11 → 17 ≤ F.card := fun hv => by
    have h := hbound 11 5 hv
    have h1 : 462 ≤ F.card * 28 := h
    omega
  have h12 : V.card = 12 → 17 ≤ F.card := fun hv => by
    have h := hbound 12 6 hv
    have h1 : 924 ≤ F.card * 56 := h
    omega
  have h13 : V.card = 13 → 15 ≤ F.card := fun hv => by
    have h := hbound 13 6 hv
    have h1 : 1716 ≤ F.card * 120 := h
    omega
  have h14 : V.card = 14 → 15 ≤ F.card := fun hv => by
    have h := hbound 14 7 hv
    have h1 : 3432 ≤ F.card * 240 := h
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv; rcases (by omega : V.card = 7 ∨ V.card = 8) with h | h
    · exact h7 h
    · exact h8 h
  · intro hv
    rcases (by omega : V.card = 7 ∨ V.card = 8 ∨ V.card = 9 ∨ V.card = 10) with h | h | h | h
    · have := h7 h; omega
    · have := h8 h; omega
    · exact h9 h
    · exact h10 h
  · intro hv
    rcases (by omega : V.card ≤ 10 ∨ V.card = 11 ∨ V.card = 12) with h | h | h
    · rcases (by omega : V.card = 7 ∨ V.card = 8 ∨ V.card = 9 ∨ V.card = 10) with h' | h' | h' | h'
      · have := h7 h'; omega
      · have := h8 h'; omega
      · have := h9 h'; omega
      · have := h10 h'; omega
    · exact h11 h
    · exact h12 h
  · intro hv
    rcases (by omega : V.card ≤ 10 ∨ V.card = 11 ∨ V.card = 12 ∨ V.card = 13 ∨ V.card = 14) with
      h | h | h | h | h
    · rcases (by omega : V.card = 7 ∨ V.card = 8 ∨ V.card = 9 ∨ V.card = 10) with h' | h' | h' | h'
      · have := h7 h'; omega
      · have := h8 h'; omega
      · have := h9 h'; omega
      · have := h10 h'; omega
    · have := h11 h; omega
    · have := h12 h; omega
    · exact h13 h
    · exact h14 h

theorem fixedVertexPropertyBNumber_nine_four_ge : 21 ≤ fixedVertexPropertyBNumber 9 4 := by
  refine le_csInf (fixedVertexCounterexampleSizes_nonempty (by decide) (by decide)) ?_
  rintro m ⟨H, hunif, rfl, hnoB⟩
  have hle : (H.biUnion id).card ≤ 10 := by
    calc (H.biUnion id).card ≤ (Finset.univ : Finset (Fin 9)).card := Finset.card_le_univ _
      _ = 9 := by simp
      _ ≤ 10 := by decide
  exact (card_ge_of_four_uniform_support hunif hnoB).2.1 hle

theorem fixedVertexPropertyBNumber_ten_four_ge : 21 ≤ fixedVertexPropertyBNumber 10 4 := by
  refine le_csInf (fixedVertexCounterexampleSizes_nonempty (by decide) (by decide)) ?_
  rintro m ⟨H, hunif, rfl, hnoB⟩
  have hle : (H.biUnion id).card ≤ 10 := by
    calc (H.biUnion id).card ≤ (Finset.univ : Finset (Fin 10)).card := Finset.card_le_univ _
      _ = 10 := by simp
  exact (card_ge_of_four_uniform_support hunif hnoB).2.1 hle

theorem fixedVertexPropertyBNumber_eleven_five_ge : 66 ≤ fixedVertexPropertyBNumber 11 5 := by
  refine le_csInf (fixedVertexCounterexampleSizes_nonempty (by decide) (by decide)) ?_
  rintro m ⟨H, hunif, rfl, hnoB⟩
  have h := choose_le_card_mul_monochromatic_splits (V := Finset.univ) (a := 5)
    hunif (fun e _ => Finset.subset_univ e) hnoB
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have h1 : 462 ≤ H.card * 7 := h
  omega

theorem fixedVertexPropertyBNumber_twelve_five_ge : 66 ≤ fixedVertexPropertyBNumber 12 5 := by
  refine le_csInf (fixedVertexCounterexampleSizes_nonempty (by decide) (by decide)) ?_
  rintro m ⟨H, hunif, rfl, hnoB⟩
  have h := choose_le_card_mul_monochromatic_splits (V := Finset.univ) (a := 6)
    hunif (fun e _ => Finset.subset_univ e) hnoB
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have h1 : 924 ≤ H.card * 14 := h
  omega

/-! ### Unconditional Improvement $m(4) \ge 15$ and Minimum Vertex Degree -/

/-- **Unconditional lower bound `15 ≤ m(4)`:** combining Seymour's Theorem (1974)
(`|V| ≤ |F|` for minimal counterexamples) with balanced-split double counting on `7 ≤ |V| ≤ 14`
improves Pluhár's `13 ≤ m(4)` to `15 ≤ m(4)`. -/
theorem fifteen_le_propertyBNumber_four : 15 ≤ propertyBNumber 4 := by
  classical
  have hmem : propertyBNumber 4 ∈ counterexampleSizes 4 :=
    Nat.sInf_mem (counterexampleSizes_nonempty (by decide))
  obtain ⟨v, A, hcA, hB⟩ := hmem
  let F : Finset (Finset (Fin v)) := Finset.univ.image A
  have hunif : ∀ e ∈ F, e.card = 4 := fun e he => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    exact hcA i
  have hF_le : F.card ≤ propertyBNumber 4 := by
    simpa [F] using (Finset.card_image_le
      (s := (Finset.univ : Finset (Fin (propertyBNumber 4)))) (f := A))
  have hF_eq : F.card = propertyBNumber 4 :=
    le_antisymm hF_le (Nat.sInf_le (card_mem_counterexampleSizes_of_not_hasPropertyB hunif hB))
  have hV_le : (F.biUnion id).card ≤ propertyBNumber 4 :=
    support_card_le_propertyBNumber_of_minimal hunif hF_eq hB
  by_contra hlt
  have hV_le14 : (F.biUnion id).card ≤ 14 := by omega
  have hge15 : 15 ≤ F.card := (card_ge_of_four_uniform_support hunif hB).2.2.2 hV_le14
  omega

/-- Every active vertex of a minimally non-2-colourable `n`-uniform hypergraph (`n ≥ 2`) has
degree at least `2`. -/
theorem two_le_vertex_degree_of_minimal {α : Type*} [DecidableEq α]
    {n : ℕ} (hn : 2 ≤ n) {F : Finset (Finset α)}
    (hunif : ∀ e ∈ F, e.card = n) (hnoB : ¬ F.HasPropertyB)
    (hmin : ∀ e ∈ F, (F.erase e).HasPropertyB)
    {x : α} (hx : x ∈ F.biUnion id) :
    2 ≤ (F.filter fun e => x ∈ e).card := by
  classical
  obtain ⟨e₀, he₀F, hxe₀⟩ := Finset.mem_biUnion.mp hx
  by_contra hlt
  have hmem0 : e₀ ∈ F.filter fun e => x ∈ e := Finset.mem_filter.mpr ⟨he₀F, hxe₀⟩
  have hcard_pos : 1 ≤ (F.filter fun e => x ∈ e).card := Finset.card_pos.mpr ⟨e₀, hmem0⟩
  have hcard1 : (F.filter fun e => x ∈ e).card = 1 := by omega
  have hsing : (F.filter fun e => x ∈ e) = {e₀} :=
    Finset.card_eq_one.mp hcard1 |> fun ⟨e₁, he₁⟩ => by
      have : e₀ = e₁ := Finset.mem_singleton.mp (he₁ ▸ hmem0)
      exact this ▸ he₁
  obtain ⟨c, hc⟩ := hmin e₀ he₀F
  have he₀_card : 1 < e₀.card := by rw [hunif e₀ he₀F]; omega
  obtain ⟨y, hye₀, hyx⟩ := Finset.exists_mem_ne he₀_card x
  refine hnoB ⟨fun z => if z = x then c y + 1 else c z, fun e he => ?_⟩
  by_cases hee₀ : e = e₀
  · subst hee₀
    refine ⟨x, hxe₀, y, hye₀, ?_⟩
    simp only [↓reduceIte, hyx]
    intro hEq
    have := add_left_cancel (hEq.trans (add_zero (c y)).symm)
    exact absurd this (by decide)
  · have hx_not_e : x ∉ e := by
      intro hxe
      have : e ∈ ({e₀} : Finset (Finset α)) := hsing ▸ Finset.mem_filter.mpr ⟨he, hxe⟩
      exact hee₀ (Finset.mem_singleton.mp this)
    obtain ⟨u, hue, w, hwe, huw⟩ := hc e (Finset.mem_erase.mpr ⟨hee₀, he⟩)
    have hux : u ≠ x := fun h => hx_not_e (h ▸ hue)
    have hwx : w ≠ x := fun h => hx_not_e (h ▸ hwe)
    exact ⟨u, hue, w, hwe, by simpa [hux, hwx] using huw⟩

/-! ### Structural Search-Space Reduction for Östergård's $m(4) \ge 23$ Problem -/

/-- **Östergård search-space reduction for `m(4)`:** any minimally non-2-colourable `4`-uniform
hypergraph `F` with at most `22` edges must satisfy:
1. `9 ≤ (F.biUnion id).card` (ruling out `v ≤ 8` since `m_7(4) = m_8(4) = 35 > 22`),
2. `(F.biUnion id).card ≤ F.card` (Seymour 1974),
3. `15 ≤ F.card`,
4. `∀ x ∈ F.biUnion id, 2 ≤ (F.filter fun e => x ∈ e).card`,
5. `(F.biUnion id).card ≤ 10 → 21 ≤ F.card`, and `(F.biUnion id).card ≤ 12 → 17 ≤ F.card`. -/
theorem minimal_four_uniform_counterexample_structure {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hunif : ∀ e ∈ F, e.card = 4)
    (hnoB : ¬ F.HasPropertyB) (hmin : ∀ e ∈ F, (F.erase e).HasPropertyB)
    (hle22 : F.card ≤ 22) :
    9 ≤ (F.biUnion id).card ∧
    (F.biUnion id).card ≤ F.card ∧
    15 ≤ F.card ∧
    (∀ x ∈ F.biUnion id, 2 ≤ (F.filter fun e => x ∈ e).card) ∧
    ((F.biUnion id).card ≤ 10 → 21 ≤ F.card) ∧
    ((F.biUnion id).card ≤ 12 → 17 ≤ F.card) := by
  have hge := card_ge_of_four_uniform_support hunif hnoB
  have hseymour : (F.biUnion id).card ≤ F.card :=
    support_card_le_card_of_minimal_not_hasPropertyB hnoB hmin
  have hge9 : 9 ≤ (F.biUnion id).card := by
    by_contra hlt
    have := hge.1 (by omega)
    omega
  have hge15 : 15 ≤ F.card := by
    have hmem := card_mem_counterexampleSizes_of_not_hasPropertyB hunif hnoB
    exact le_trans fifteen_le_propertyBNumber_four (Nat.sInf_le hmem)
  exact ⟨hge9, hseymour, hge15,
    fun x hx => two_le_vertex_degree_of_minimal (by decide) hunif hnoB hmin hx,
    hge.2.1, hge.2.2.1⟩

/-- Combined verified bounds for `m(4)` and `m(5)` in both `propertyBNumber` and
`Hypergraph.minChromaticEdges` formulations. -/
theorem propertyBNumber_four_bounds : 15 ≤ propertyBNumber 4 ∧ propertyBNumber 4 ≤ 23 :=
  ⟨fifteen_le_propertyBNumber_four, propertyBNumber_four_le⟩

theorem minChromaticEdges_four_three_bounds :
    15 ≤ (Hypergraph.minChromaticEdges 4 3).toNat ∧
    (Hypergraph.minChromaticEdges 4 3).toNat ≤ 23 := by
  rw [toNat_minChromaticEdges_three_eq (by decide)]
  exact propertyBNumber_four_bounds

theorem propertyBNumber_five_bounds : 26 ≤ propertyBNumber 5 ∧ propertyBNumber 5 ≤ 51 :=
  ⟨twenty_six_le_propertyBNumber_five, propertyBNumber_five_le⟩

theorem minChromaticEdges_five_three_bounds :
    26 ≤ (Hypergraph.minChromaticEdges 5 3).toNat ∧
    (Hypergraph.minChromaticEdges 5 3).toNat ≤ 51 := by
  rw [toNat_minChromaticEdges_three_eq (by decide)]
  exact propertyBNumber_five_bounds

end PropertyBNumber
