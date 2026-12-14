import Navier.FreeSurfaceResponseDetailBoundSource.Admission
import Navier.FreeSurfaceResponseDetailBoundSource.Assembly

/-! Successful emitted evaluate calls expose their actual admission,
reconstruction and signed common-denominator assembly calls. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.Evaluation

open ResultFacts
open free_surface.response.observation_bound

set_option autoImplicit false
set_option warningAsError true

def multiplier (mode : Usize) : U64 :=
  if mode.val = 0 then 1#u64 else if mode.val = 1 then 4#u64 else 5#u64

local macro "extract_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input,rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $actual:ident))

private theorem mapped_assemble (inputs : kernel.Inputs) (m : U64) (jets : kernel.Jets)
    (output : Components)
    (actual : (do
      let r ← kernel.assemble inputs m jets
      core.result.Result.map_err
        kernel.evaluate.closure_1.Insts.CoreOpsFunctionFnOnceTupleCapacityDetailPressureRefusal r ()) = ok (.Ok output)) :
    kernel.assemble inputs m jets = ok (.Ok output) := by
  obtain ⟨reply,called,tail⟩ := bind_success (kernel.assemble inputs m jets) _ _ actual
  have same := map_err_success _ reply () output tail
  simpa only [same] using called

theorem successful (words : DetailPressureWords) (output : Components)
    (actual : kernel.evaluate words = ok (.Ok output)) :
    ∃ inputs jets, kernel.admit_words words = ok (.Ok inputs) ∧
      kernel.reconstruct words inputs = ok (.Ok jets) ∧
      kernel.assemble inputs (multiplier words.mode) jets = ok (.Ok output) := by
  unfold kernel.evaluate at actual
  extract_checked (kernel.admit_words words) as inputs,inputsCall at actual
  have admitted := Admission.successful words inputs inputsCall
  obtain ⟨reply,reconstructed,actual⟩ := bind_success (kernel.reconstruct words inputs) _ _ actual
  extract_checked (core.result.Result.map_err
    kernel.evaluate.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityDetailPressureRefusal reply ()) as jets,mapped at actual
  have same := map_err_success _ reply () jets mapped
  rw [same] at reconstructed
  have choices : words.mode.val = 0 ∨ words.mode.val = 1 ∨ words.mode.val = 2 := by
    have := admitted.context.mode_bound
    omega
  rcases choices with zero | one | two
  · simp only [zero] at actual
    exact ⟨inputs,jets,inputsCall,reconstructed,by simpa [multiplier,zero] using mapped_assemble inputs 1#u64 jets output actual⟩
  · simp only [one] at actual
    exact ⟨inputs,jets,inputsCall,reconstructed,by simpa [multiplier,one] using mapped_assemble inputs 4#u64 jets output actual⟩
  · simp only [two] at actual
    exact ⟨inputs,jets,inputsCall,reconstructed,by simpa [multiplier,two] using mapped_assemble inputs 5#u64 jets output actual⟩

end Navier.FreeSurfaceResponseDetailBoundSource.Evaluation
