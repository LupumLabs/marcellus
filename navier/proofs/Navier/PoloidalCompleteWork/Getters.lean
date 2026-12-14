import Navier.PoloidalCompleteWorkSource.Funs
import Navier.PoloidalCompleteWork.Meaning

/-! The seven actual getters retain the distinct returned cell and full catalog. -/
namespace Navier.PoloidalCompleteWork.Getters
open Aeneas Aeneas.Std Result NavierPoloidalCompleteWorkSource
open Meaning
set_option autoImplicit false

theorem input_call (out : Output) :
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.input out=ok out.input := rfl
theorem end_time_call (out : Output) :
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.end_time out=ok out.end_time := rfl
theorem rate_call (out : Output) :
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.rate out=ok out.rate := rfl
theorem endpoint_call (out : Output) :
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.endpoint out=ok out.endpoint := rfl
theorem budget_call (out : Output) :
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.budget out=ok out.budget := rfl
theorem accuracy_call (out : Output) :
    free_surface.complete_work.poloidal.PoloidalWorkCell.impl.accuracy out=ok out.accuracy := rfl
theorem generated_wavevectors_call (out : Output) :
    free_surface.complete_work.poloidal.PoloidalWorkCell.generated_wavevectors out=
      ok free_surface.complete_work.poloidal.WAVES := rfl

theorem generated_wavevectors_physical (m : Fin 7) (j : Fin 2) :
    (arrayGet (arrayGet free_surface.complete_work.poloidal.WAVES m) j).val=
      Navier.Semantics.FreeSurfacePoloidalTriadConvection.wave m j := by
  fin_cases m <;> fin_cases j <;>
    norm_num [arrayGet,free_surface.complete_work.poloidal.WAVES,
      Array.make,Array.repeat,Navier.Semantics.FreeSurfacePoloidalTriadConvection.wave]

end Navier.PoloidalCompleteWork.Getters
