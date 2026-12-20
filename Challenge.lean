module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Lattice.Nat

/-!
# The Third Property B Number: $m(3) = 7$

For an $n$-uniform finite hypergraph, Property B means that the ground set admits a
$2$-colouring with no monochromatic edge. The Property B number $m(n)$ is the minimum number
of edges in an $n$-uniform hypergraph without Property B.

This module states $m(3) = 7$ verbatim from `FormalConjectures/Wikipedia/PropertyB.lean` and
`FormalConjecturesForMathlib/Combinatorics/SetFamily/PropertyB.lean` in
`google-deepmind/formal-conjectures` (commit `eba4bb67f4c92882f9210772cb727e30262a266b`).

*References:*
- P. Erdős, *On a combinatorial problem*, Nordisk Mat. Tidskr. **11** (1963), 5–10.
- P. Erdős and L. Lovász, *Problems and results on 3-chromatic hypergraphs and some related
  questions*, Infinite and Finite Sets (1975), 609–627.
- [Wikipedia: Property B](https://en.wikipedia.org/wiki/Property_B)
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

/-- The third Property B number is `m(3) = 7`. -/
theorem propertyBNumber_three : propertyBNumber 3 = 7 := by
  sorry

end PropertyBNumber
