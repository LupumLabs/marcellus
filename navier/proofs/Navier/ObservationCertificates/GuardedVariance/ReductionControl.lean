import Navier.ObservationCertificates.GuardedVariance.Reduction

/-! Exact centered variances through the singleton observation table. A valid
decrement and a false zero claim have the same source and destination locations,
so only the owning validator can distinguish their guards. -/

namespace Navier.ObservationCertificates.GuardedVariance.ReductionControl

open TwoCounter

/-- Both branches of the A test lead to halt. -/
def program : Program 1 where
  start := some 0
  code _ := .test false none none

def start : Config 1 := initial program 3 2

def decrement : Edge program := ⟨0, false⟩
def claimZero : Edge program := ⟨0, true⟩

/-- The extra edge and repeated marker exercise the frozen suffix. -/
def marked (edge : Edge program) : List (Mirror.Letter program) :=
  [some edge, none, some claimZero, none]

/-- Both validators accept with residual counters (2, 2). -/
theorem valid_decrement_variances :
    simulationVariance program start false (marked decrement) = 4 ∧
    simulationVariance program start true (marked decrement) = 5 := by
  decide +kernel

/-- The false zero branch freezes A at three while B reaches halt with two. -/
theorem wrong_zero_variances :
    accepts (runValidator program false [claimZero] (project false start)) = false ∧
    accepts (runValidator program true [claimZero] (project true start)) = true ∧
    simulationVariance program start false (marked claimZero) = 27 / 4 ∧
    simulationVariance program start true (marked claimZero) = 27 / 4 := by
  decide +kernel

end Navier.ObservationCertificates.GuardedVariance.ReductionControl
