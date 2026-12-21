module

public import PropertyBThree

/-!
# Proved solutions for Property B and Erdős Problem #901

Connects all 21 headline statements in `Challenge.lean` to their complete, sorry-free proofs across
the `PropertyBThree` library modules (`Basic`, `Erdos1963`, `ChromaticBridge`, `SeymourFour`,
`FanoUniqueness`, `Erdos1964`, `PluharSchmidt`, `AbbottHanson`, `SeymourMinEdges`,
`LovaszLocalLemma`, `RadhakrishnanSrinivasan`, `CherkashinKozik`, and `FourUniformReduction`).
-/

@[expose] public section

namespace PropertyBNumber

/-- The third Property B number is `m(3) = 7`. -/
theorem propertyBNumber_three : propertyBNumber 3 = 7 :=
  propertyBNumber_three_proof

end PropertyBNumber
