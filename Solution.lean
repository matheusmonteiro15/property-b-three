module

public import PropertyBThree

/-!
# Proved solution for $m(3) = 7$

Connects `PropertyBNumber.propertyBNumber_three` from `Challenge.lean` to the complete
sorry-free proof in `PropertyBThree.Basic`.
-/

@[expose] public section

namespace PropertyBNumber

/-- The third Property B number is `m(3) = 7`. -/
theorem propertyBNumber_three : propertyBNumber 3 = 7 :=
  propertyBNumber_three_proof

end PropertyBNumber
