import Navier.StateAdmissionSource.Types

/-! Only the measured floating assessment is an explicit external effect.
The actual shape guard remains generated and independent of its outcome. -/

namespace NavierStateAdmissionSource

open Aeneas Aeneas.Std Result

class MeasuredOperations [NavierSource.PublicTypes] where
  assess_state_values : F64 → hybrid.MassTolerance → hybrid.State → hybrid.Occurrence →
    Result (core.result.Result hybrid.Acceptance hybrid.HybridError)

variable [NavierSource.PublicTypes] [operations : MeasuredOperations]

def hybrid.Simulation.assess_state_values := operations.assess_state_values

end NavierStateAdmissionSource
