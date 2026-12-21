module

public import PropertyBThree.ChromaticBridge

/-!
# Seymour–Toft Upper Bound: $m(4) \le 23$

This module formalizes the explicit $4$-uniform hypergraph on $11$ vertices with $23$ edges
constructed by P. D. Seymour (1974) and independently by B. Toft (1975), showing that it has no
Property B and therefore `propertyBNumber 4 ≤ 23` (and `Hypergraph.minChromaticEdges 4 3 ≤ 23`).

## Structure of the proof
The $11$ vertices are partitioned into four pairs `{0, 1}`, `{2, 3}`, `{4, 5}`, `{6, 7}` and a
triple `{8, 9, 10}`:
- The first $12$ edges combine each of the $4$ pairs with each of the $3$ pairs inside `{8, 9, 10}`.
- The remaining $11$ edges are transversals of the four pairs whose complement in `{0, 1} ^ 4` is an
  independent set of size $5$ in the $4$-cube $Q_4$ containing no antipodal pair.

By pigeonhole on `{8, 9, 10}`, some pair in `{8, 9, 10}` is monochromatic of colour `c`. Shifting
colours by `c` reduces the remaining check to $8$ binary variables (`2 ^ 8 = 256` cases), verified
directly inside the Lean kernel via `decide` without `native_decide`.
-/

@[expose] public section

namespace PropertyBNumber

/-- The 23 edges of the Seymour (1974) / Toft (1975) `4`-uniform hypergraph on `Fin 11`. -/
def seymourEdges : Fin 23 → Finset (Fin 11) :=
  ![ {0, 1, 8, 9}, {2, 3, 8, 9}, {4, 5, 8, 9}, {6, 7, 8, 9},
     {0, 1, 8, 10}, {2, 3, 8, 10}, {4, 5, 8, 10}, {6, 7, 8, 10},
     {0, 1, 9, 10}, {2, 3, 9, 10}, {4, 5, 9, 10}, {6, 7, 9, 10},
     {0, 2, 4, 7}, {0, 2, 5, 6}, {0, 3, 4, 6}, {0, 3, 5, 6}, {0, 3, 5, 7},
     {1, 2, 4, 6}, {1, 2, 5, 6}, {1, 2, 5, 7}, {1, 3, 4, 6}, {1, 3, 4, 7},
     {1, 3, 5, 7} ]

/-- Boolean checker for the 8-variable reduced case after fixing a monochromatic pair in
`{8, 9, 10}` to colour `0`. -/
def seymourCoreBool (x0 x1 x2 x3 x4 x5 x6 x7 : Fin 2) : Bool :=
  (x0 == 0 && x1 == 0) || (x2 == 0 && x3 == 0) || (x4 == 0 && x5 == 0) || (x6 == 0 && x7 == 0) ||
  (x0 == x2 && x2 == x4 && x4 == x7) ||
  (x0 == x2 && x2 == x5 && x5 == x6) ||
  (x0 == x3 && x3 == x4 && x4 == x6) ||
  (x0 == x3 && x3 == x5 && x5 == x6) ||
  (x0 == x3 && x3 == x5 && x5 == x7) ||
  (x1 == x2 && x2 == x4 && x4 == x6) ||
  (x1 == x2 && x2 == x5 && x5 == x6) ||
  (x1 == x2 && x2 == x5 && x5 == x7) ||
  (x1 == x3 && x3 == x4 && x4 == x6) ||
  (x1 == x3 && x3 == x4 && x4 == x7) ||
  (x1 == x3 && x3 == x5 && x5 == x7)

theorem seymourCoreBool_eq_true :
    ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Fin 2, seymourCoreBool x0 x1 x2 x3 x4 x5 x6 x7 = true := by
  decide

/-- Every edge of `seymourEdges` has cardinality `4` and the hypergraph admits no proper
`2`-colouring. -/
theorem seymour_isCounterexample : IsCounterexample 4 seymourEdges := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f, hf⟩
  have hmono : ∀ a b c d : Fin 11, ({a, b, c, d} : Finset (Fin 11)) ∈ Finset.univ.image seymourEdges →
      ¬ (f a = f b ∧ f b = f c ∧ f c = f d) := by
    rintro a b c d hmem ⟨hab, hbc, hcd⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hf _ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      exact hxy (by simp [hab, hbc, hcd])
  have hpigeon : f 8 = f 9 ∨ f 8 = f 10 ∨ f 9 = f 10 := by
    have h3 : ∀ x y z : Fin 2, x = y ∨ x = z ∨ y = z := by decide
    exact h3 (f 8) (f 9) (f 10)
  have hmem : ∀ i : Fin 23, seymourEdges i ∈ Finset.univ.image seymourEdges :=
    fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hshift : ∀ c a b : Fin 2, (a + c = b + c) ↔ a = b := fun _ _ _ =>
    ⟨add_right_cancel, fun h => h ▸ rfl⟩
  have hzero : ∀ c a : Fin 2, (a + c = 0) ↔ a = c := by decide
  have htrans : ∀ u w : Fin 11, f u = f w →
      ({0, 1, u, w} : Finset (Fin 11)) ∈ Finset.univ.image seymourEdges →
      ({2, 3, u, w} : Finset (Fin 11)) ∈ Finset.univ.image seymourEdges →
      ({4, 5, u, w} : Finset (Fin 11)) ∈ Finset.univ.image seymourEdges →
      ({6, 7, u, w} : Finset (Fin 11)) ∈ Finset.univ.image seymourEdges → False := by
    intro u w huw h01 h23 h45 h67
    let c := f u
    have hbool := seymourCoreBool_eq_true
      (f 0 + c) (f 1 + c) (f 2 + c) (f 3 + c) (f 4 + c) (f 5 + c) (f 6 + c) (f 7 + c)
    simp only [seymourCoreBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      hshift, hzero] at hbool
    rcases hbool with
      ((((((((((((((⟨h0, h1⟩ | ⟨h2, h3⟩) | ⟨h4, h5⟩) | ⟨h6, h7⟩) |
        ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
        ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
        ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · exact hmono 0 1 u w h01 ⟨h0.trans h1.symm, h1, huw⟩
    · exact hmono 2 3 u w h23 ⟨h2.trans h3.symm, h3, huw⟩
    · exact hmono 4 5 u w h45 ⟨h4.trans h5.symm, h5, huw⟩
    · exact hmono 6 7 u w h67 ⟨h6.trans h7.symm, h7, huw⟩
    · exact hmono 0 2 4 7 (hmem 12) ⟨h1, h2, h3⟩
    · exact hmono 0 2 5 6 (hmem 13) ⟨h1, h2, h3⟩
    · exact hmono 0 3 4 6 (hmem 14) ⟨h1, h2, h3⟩
    · exact hmono 0 3 5 6 (hmem 15) ⟨h1, h2, h3⟩
    · exact hmono 0 3 5 7 (hmem 16) ⟨h1, h2, h3⟩
    · exact hmono 1 2 4 6 (hmem 17) ⟨h1, h2, h3⟩
    · exact hmono 1 2 5 6 (hmem 18) ⟨h1, h2, h3⟩
    · exact hmono 1 2 5 7 (hmem 19) ⟨h1, h2, h3⟩
    · exact hmono 1 3 4 6 (hmem 20) ⟨h1, h2, h3⟩
    · exact hmono 1 3 4 7 (hmem 21) ⟨h1, h2, h3⟩
    · exact hmono 1 3 5 7 (hmem 22) ⟨h1, h2, h3⟩
  rcases hpigeon with h89 | h810 | h910
  · exact htrans 8 9 h89 (hmem 0) (hmem 1) (hmem 2) (hmem 3)
  · exact htrans 8 10 h810 (hmem 4) (hmem 5) (hmem 6) (hmem 7)
  · exact htrans 9 10 h910 (hmem 8) (hmem 9) (hmem 10) (hmem 11)

/-- **Seymour (1974) / Toft (1975) upper bound:** `m(4) ≤ 23`. -/
theorem propertyBNumber_four_le : propertyBNumber 4 ≤ 23 :=
  Nat.sInf_le ⟨11, seymourEdges, seymour_isCounterexample⟩

/-- Upper bound `Hypergraph.minChromaticEdges 4 3 ≤ 23`. -/
theorem minChromaticEdges_four_three_le : Hypergraph.minChromaticEdges 4 3 ≤ 23 := by
  rw [minChromaticEdges_three_eq_propertyBNumber (by decide)]
  exact_mod_cast propertyBNumber_four_le

end PropertyBNumber
