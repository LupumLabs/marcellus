import Navier.PoloidalCompleteWork.Profiles
import Navier.PoloidalCompleteWork.Getters

/-! Exact captured base amplitudes and signed physical wave entries, used by
both viscous assembly and the double primitive. -/
namespace Navier.PoloidalCompleteWork.BaseAmplitude
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem base_amplitude_spec (a : History.HistoryArray) (mode component time : Std.Usize)
    (hm : mode.val < 7) (hc : component.val < 3) (ht : time.val < 2) :
    free_surface.complete_work.poloidal.tensor.base_amplitude a mode component time ⦃ reply =>
      ReplyMeaning (fun out => (signedValue out:ℝ)=
        baseAmplitude (historyValue a) ⟨mode.val,hm⟩ ⟨component.val,hc⟩ ⟨time.val,ht⟩) reply ⦄ := by
  have a0 := Input.array_index a 0#usize (by decide)
  have a1 := Input.array_index a 1#usize (by decide)
  have a2 := Input.array_index a 2#usize (by decide)
  have r0 := Input.array_index (arrayGet a (⟨(0#usize).val,by decide⟩:Fin 4)) time ht
  have r1 := Input.array_index (arrayGet a (⟨(1#usize).val,by decide⟩:Fin 4)) time ht
  have r2 := Input.array_index (arrayGet a (⟨(2#usize).val,by decide⟩:Fin 4)) time ht
  unfold free_surface.complete_work.poloidal.tensor.base_amplitude
  interval_cases mode_value : mode.val <;> interval_cases component_value : component.val <;>
    simp only [a0,a1,a2,r0,r1,r2,Kernel.signed_clone,bind_tc_ok]
  all_goals
    first
    | solve
      | simp only [spec_ok,ReplyMeaning]
        rw [signed_zero_value]
        norm_num [baseAmplitude,Fin.ext_iff,mode_value,component_value]
    | solve
      | simp only [spec_ok,ReplyMeaning]
        norm_num [baseAmplitude,Fin.ext_iff,mode_value,component_value,historyValue,affineValue,arrayGet]
    | refine Steps.try_spec _ _ _ _ (Kernel.scale_spec _ (-2)#i64 (by scalar_tac) .Tensor)
        (by intro error; rfl) ?_
      intro out meaning
      simp only [spec_ok,ReplyMeaning]
      rw [meaning.2]
      push_cast
      norm_num [baseAmplitude,Fin.ext_iff,mode_value,component_value,historyValue,affineValue,arrayGet,
        Pi.smul_apply,smul_eq_mul]
      ring

end
end Navier.PoloidalCompleteWork.BaseAmplitude
