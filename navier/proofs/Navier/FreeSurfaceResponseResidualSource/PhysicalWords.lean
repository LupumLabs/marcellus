import Navier.FreeSurfaceResponseResidualSource.PhysicalInputs
import Navier.FreeSurfaceResponseResidualSource.PhysicalCoefficients

/-! Each original coefficient selected by reconstruction belongs to the same
actual admitted owner inventory. Finiteness is inherited from that admission. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalWords

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response

def offset (phase : Fin 2) (component : Fin 3) (index : Fin 8) : Nat :=
  if component = 0 then 2*index.val+phase.val
  else if component = 1 then 16+2*index.val+phase.val else 32+phase.val

def address (mode : Fin 3) (phase : Fin 2) (component : Fin 3)
    (index : Fin 8) (stage : Fin 3) : Fin 352 :=
  ⟨if stage.val = 0 then 7+34*mode.val+offset phase component index
    else 109+102*(stage.val-1)+34*mode.val+offset phase component index, by
      have := mode.isLt
      have := phase.isLt
      have := index.isLt
      have := stage.isLt
      unfold offset
      split_ifs <;> omega⟩

theorem selected_word (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) (stage : Fin 3) :
    ReconstructionAssembly.originalWord receipt mode phase component index stage =
      OriginalWords.originalWord receipt (address mode phase component index stage) := by
  fin_cases mode <;> fin_cases phase <;> fin_cases component <;> fin_cases index <;> fin_cases stage
  all_goals rfl

theorem selected_finite {receipt : Receipt} {inputs : residual.assembly.Inputs}
    (context : TraversalContext.SetupContext receipt inputs) (mode : Fin 3) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) (stage : Fin 3) :
    Navier.SourceProofs.Word.exponent
      (ReconstructionAssembly.originalWord receipt mode phase component index stage) < 2047 := by
  rw [selected_word]
  exact PhysicalInputs.original_words_finite context _

theorem wordQ_cast (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) (stage : Fin 3) :
    (PhysicalCoefficients.wordQ receipt mode phase component index stage : ℝ) =
      Navier.FreeSurfaceResponse.wordValue
        (OriginalWords.originalWord receipt (address mode phase component index stage)).val := by
  rw [PhysicalCoefficients.wordQ, selected_word]
  exact Navier.FreeSurfaceResponse.ResidualWords.rationalWord_cast _

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalWords
