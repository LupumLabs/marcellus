import Max.Whitney.WhitneyTwoRunRationalData

/-! # Exact triangular checks for all 156 rational two-run leaves -/

namespace Max.WhitneyTwoRunRationalData

open WhitneyReturnRuns (Peripheral Bridge)

set_option autoImplicit false
noncomputable section

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
/-- 152 positive definite leaves and four occurrences of the one-dimensional boundary.
Each bridge and both orientations are evaluated independently. -/
theorem leaf_check (p : Peripheral) (b : Bridge) (j : Fin 5) (i : FirstIndex j) :
    factorCheck (slackMatrix (leaf p b j i)) (strictLeaf j i) = true := by
  cases p <;> cases b <;> fin_cases j <;> revert i <;> decide +kernel

end

end Max.WhitneyTwoRunRationalData
