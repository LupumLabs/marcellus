import Navier.DelayAdmissionSource.Types
import Navier.StateAdmissionSource.FunsExternal

/-! Numerical proposal is independent of the generated candidate checker. -/

namespace NavierDelayAdmissionSource

open Aeneas Aeneas.Std Result

class ProposalOperations [NavierSource.PublicTypes] where
  propose_state : hybrid.delay.DelayBuilder → hybrid.State →
    Result (core.result.Result hybrid.State hybrid.HybridError)

variable [NavierSource.PublicTypes] [NavierStateAdmissionSource.MeasuredOperations]
variable [operations : ProposalOperations]

abbrev hybrid.Simulation.assess_state_values :=
  NavierStateAdmissionSource.hybrid.Simulation.assess_state_values

def hybrid.delay.DelayBuilder.propose_state := operations.propose_state

end NavierDelayAdmissionSource
