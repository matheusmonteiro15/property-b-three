module

public import PropertyBThree.Erdos1963
public import Mathlib.Data.ENat.Lattice

/-!
# Equivalence between `PropertyBNumber.propertyBNumber` and `Hypergraph.minChromaticEdges`

In `google-deepmind/formal-conjectures`, two definitions coexist for the Property B number `m(n)`:
- `PropertyBNumber.propertyBNumber n : ℕ` in `FormalConjectures/Wikipedia/PropertyB.lean`,
- `Hypergraph.minChromaticEdges n 3 : ℕ∞` in `FormalConjectures/ErdosProblems/901.lean`
  (defined in `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`).

This module copies the exact finite hypergraph chromatic definitions from `formal-conjectures`
and proves that for every `n ≥ 2`:
- `Hypergraph.minChromaticEdges n 3 = (PropertyBNumber.propertyBNumber n : ℕ∞)`
- `(Hypergraph.minChromaticEdges n 3).toNat = PropertyBNumber.propertyBNumber n`

At `n = 1` the two diverge: `propertyBNumber 1 = 1` while `minChromaticEdges 1 3 = ⊤`, because
singleton edges admit no weak proper colouring with any number of colours.
-/

@[expose] public section

namespace Finset

/-- Every edge has exactly `r` vertices.
Matches `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

/-- A weak proper coloring has no monochromatic edge.
Matches `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def IsProperHypergraphColoring {V : Type*} (H : Finset (Finset V)) {C : Type*} (c : V → C) :
    Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- The edge family admits a weak proper coloring with `k` colors.
Matches `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def HypergraphColorable {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

/-- Two-colorability agrees with Property B. -/
theorem hypergraphColorable_two_iff {V : Type*} (H : Finset (Finset V)) :
    H.HypergraphColorable 2 ↔ H.HasPropertyB := Iff.rfl

/-- The weak chromatic number is exactly `k`.
Matches `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def HasHypergraphChromaticNumber {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

/-- Monotonicity of weak colorability in the number of colors. -/
theorem HypergraphColorable.mono {V : Type*} {H : Finset (Finset V)} {j k : ℕ}
    (h : H.HypergraphColorable j) (hjk : j ≤ k) : H.HypergraphColorable k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨Fin.castLE hjk ∘ c, fun e he => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hc e he
  exact ⟨x, hx, y, hy, fun heq => hxy (Fin.castLE_injective hjk heq)⟩

end Finset

namespace Hypergraph

/-- Minimum edge count for chromatic number `k`, with infinity when no such hypergraph exists.
Matches `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
noncomputable def minChromaticEdges (r k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞)

end Hypergraph

namespace PropertyBNumber

/-- Every edge-minimal `n`-uniform non-2-colourable hypergraph with `n ≥ 2` has weak chromatic
number exactly `3`: removing any edge yields a `2`-colouring, and recolouring one vertex of the
removed edge to colour `2` properly `3`-colours the entire hypergraph. -/
theorem hasHypergraphChromaticNumber_three_of_minimal {v n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Finset (Fin v))} (hunif : H.IsUniform n)
    (hno2 : ¬ H.HasPropertyB)
    (hmin : ∀ e ∈ H, (H.erase e).HasPropertyB) :
    H.HasHypergraphChromaticNumber 3 := by
  refine ⟨?_, ?_⟩
  · have hne : H.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hno2 (by rw [hempty]; exact ⟨fun _ => 0, by simp⟩)
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨c, hc⟩ := hmin e₀ he₀
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hunif e₀ he₀]; omega : 0 < e₀.card)
    let c3 : Fin v → Fin 3 := fun y =>
      if y = x then ⟨2, by decide⟩ else ⟨(c y).val, by omega⟩
    refine ⟨c3, fun e he => ?_⟩
    by_cases hxe : x ∈ e
    · have hcard : 1 < e.card := by rw [hunif e he]; omega
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne hcard x
      refine ⟨x, hxe, y, hy, ?_⟩
      intro heq
      have hval := congr_arg Fin.val heq
      simp only [c3, ↓reduceIte, hyx] at hval
      omega
    · have he' : e ∈ H.erase e₀ := Finset.mem_erase.mpr ⟨fun h => hxe (h ▸ hx), he⟩
      obtain ⟨u, hu, w, hw, huw⟩ := hc e he'
      have hux : u ≠ x := fun h => hxe (h ▸ hu)
      have hwx : w ≠ x := fun h => hxe (h ▸ hw)
      refine ⟨u, hu, w, hw, ?_⟩
      intro heq
      have hval := congr_arg Fin.val heq
      simp only [c3, hux, hwx, ↓reduceIte] at hval
      exact huw (Fin.ext hval)
  · intro j hj hcol
    exact hno2 (hcol.mono (by omega : j ≤ 2))

/-- For all `n ≥ 2`, `Hypergraph.minChromaticEdges n 3` equals `PropertyBNumber.propertyBNumber n`
(coerced to `ℕ∞`). -/
theorem minChromaticEdges_three_eq_propertyBNumber {n : ℕ} (hn : 2 ≤ n) :
    Hypergraph.minChromaticEdges n 3 = (propertyBNumber n : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hmem : propertyBNumber n ∈ counterexampleSizes n :=
      Nat.sInf_mem (counterexampleSizes_nonempty (by omega))
    obtain ⟨v, A, hc, hB⟩ := hmem
    let H : Finset (Finset (Fin v)) := Finset.univ.image A
    have hunif : H.IsUniform n := by
      intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
      exact hc i
    have hH_le : H.card ≤ propertyBNumber n := by
      simpa [H] using (Finset.card_image_le
        (s := (Finset.univ : Finset (Fin (propertyBNumber n)))) (f := A))
    have hH_eq : H.card = propertyBNumber n := by
      refine le_antisymm hH_le ?_
      exact Nat.sInf_le (card_mem_counterexampleSizes_of_not_hasPropertyB hunif hB)
    have hmin : ∀ e ∈ H, (H.erase e).HasPropertyB := by
      intro e he
      by_contra hno
      have hmem' : (H.erase e).card ∈ counterexampleSizes n :=
        card_mem_counterexampleSizes_of_not_hasPropertyB
          (fun e' he' => hunif e' (Finset.mem_of_mem_erase he')) hno
      have hle : propertyBNumber n ≤ (H.erase e).card := Nat.sInf_le hmem'
      rw [Finset.card_erase_of_mem he, hH_eq] at hle
      have hpos : 0 < propertyBNumber n := by
        rw [← hH_eq]
        exact Finset.card_pos.mpr ⟨e, he⟩
      omega
    have hchi3 : H.HasHypergraphChromaticNumber 3 :=
      hasHypergraphChromaticNumber_three_of_minimal hn hunif hB hmin
    calc Hypergraph.minChromaticEdges n 3
        ≤ (H.card : ℕ∞) := iInf_le_of_le v (iInf_le_of_le H (iInf_le_of_le hunif
            (iInf_le_of_le hchi3 le_rfl)))
      _ = (propertyBNumber n : ℕ∞) := by rw [hH_eq]
  · refine le_iInf fun v => le_iInf fun H => le_iInf fun hunif => le_iInf fun hchi3 => ?_
    have hno2 : ¬ H.HasPropertyB := hchi3.2 2 (by decide)
    have hmem : H.card ∈ counterexampleSizes n :=
      card_mem_counterexampleSizes_of_not_hasPropertyB hunif hno2
    exact_mod_cast Nat.sInf_le hmem

/-- `ℕ`-valued bridge matching the expression in `FormalConjectures/ErdosProblems/901.lean`. -/
theorem toNat_minChromaticEdges_three_eq {n : ℕ} (hn : 2 ≤ n) :
    (Hypergraph.minChromaticEdges n 3).toNat = propertyBNumber n := by
  rw [minChromaticEdges_three_eq_propertyBNumber hn, ENat.toNat_natCast]

/-- At `n = 1`, no `1`-uniform hypergraph has chromatic number `3` (singleton edges admit no weak
proper colouring with any number of colours), so `minChromaticEdges 1 3 = ⊤`. -/
theorem minChromaticEdges_one_three : Hypergraph.minChromaticEdges 1 3 = ⊤ := by
  rw [Hypergraph.minChromaticEdges, eq_top_iff]
  refine le_iInf fun v => le_iInf fun H => le_iInf fun hunif => le_iInf fun hchi3 => ?_
  exfalso
  obtain ⟨c, hc⟩ := hchi3.1
  have hne : H.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hchi3.2 1 (by decide) ⟨fun _ => 0, by simp [hempty, Finset.IsProperHypergraphColoring]⟩
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, hx, y, hy, hxy⟩ := hc e he
  have hcard1 : e.card = 1 := hunif e he
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hcard1
  rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
  exact hxy rfl

/-- Direct bridge corollary for `Erdős Problem #901` at `n = 3`:
`Hypergraph.minChromaticEdges 3 3 = 7`. -/
theorem minChromaticEdges_three_three : Hypergraph.minChromaticEdges 3 3 = 7 := by
  rw [minChromaticEdges_three_eq_propertyBNumber (by decide), propertyBNumber_three_proof]
  rfl

end PropertyBNumber
