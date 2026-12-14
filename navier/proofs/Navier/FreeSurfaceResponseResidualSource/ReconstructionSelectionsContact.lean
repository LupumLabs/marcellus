import Navier.FreeSurfaceResponseResidualSource.ReconstructionSelections
import Navier.FreeSurfaceResponseResidualSource.TemporalTable

/-! Definitionally checked contact with accepted owner words and interpolation.
This module deliberately needs no scaled-word arithmetic import. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource
open scoped BigOperators
namespace Navier.FreeSurfaceResponseResidualSource.ReconstructionSelectionsContact
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open free_surface.response

theorem candidate_same (receipt : Receipt) (mode stage : Fin 3) :
    ReconstructionSelections.candidate receipt mode stage = OwnerWords.candidate receipt mode stage := by rfl

theorem word_same (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (component : Fin 3)
    (index : Fin 8) (stage : Fin 3) :
    ReconstructionSelections.coefficientWord (ReconstructionSelections.candidate receipt mode stage) phase component index =
      OwnerWords.coefficientWord (OwnerWords.candidate receipt mode stage) phase component index := by rfl

theorem pair_same (method : Method) (power stage : Fin 3) :
    ReconstructionSelections.pair method power stage = TemporalTable.pair method power stage := by rfl

theorem weight_same (method : Method) (power stage : Fin 3) :
    ReconstructionSelections.weight method power stage = TemporalTable.weight method power stage := by rfl

theorem euler_action (values : Fin 3 → ℚ) (power : Fin 3) :
    (∑ stage : Fin 3, ReconstructionSelections.weight .BackwardEuler power stage * values stage) =
      Navier.FreeSurfaceResponse.ResidualMoments.eulerCoefficients (values 0) (values 1) power := by
  simpa only [weight_same] using TemporalTable.euler_action values power

theorem radau_action (values : Fin 3 → ℚ) (power : Fin 3) :
    (∑ stage : Fin 3, ReconstructionSelections.weight .RadauIIA power stage * values stage) =
      TemporalTable.radauCoefficients (values 0) (values 1) (values 2) power := by
  simpa only [weight_same] using TemporalTable.radau_action values power

end
end Navier.FreeSurfaceResponseResidualSource.ReconstructionSelectionsContact
