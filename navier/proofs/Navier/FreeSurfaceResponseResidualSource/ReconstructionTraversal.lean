import Navier.FreeSurfaceResponseResidualSource.ReconstructionPrefix
import Navier.FreeSurfaceResponseResidualSource.TraversalArithmetic

/-! The actual Reconstruction stage overwrites exactly one of sixty locations.
Successful calls retain their original receipt and reconstruction-call witness;
the prefix makes no claim about locations not yet overwritten this visit. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ReconstructionTraversal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore TraversalContext
open TraversalArithmetic

noncomputable section

private def decode (index : Usize) : Result (Usize × Usize × Usize) := do
  if index < 30#usize then
    let time ← index / 10#usize
    let depth ← index % 10#usize
    ok (0#usize, time, depth)
  else if index < 57#usize then
    let offset ← index - 30#usize
    let time ← offset / 9#usize
    let depth ← offset % 9#usize
    ok (1#usize, time, depth)
  else
    let time ← index - 57#usize
    ok (2#usize, time, 0#usize)

private def cword (index : Fin 60) : Usize :=
  word (ReconstructionPrefix.component index).val (by have := (ReconstructionPrefix.component index).isLt; omega)

private def tword (index : Fin 60) : Usize :=
  word (ReconstructionPrefix.time index).val (by have := (ReconstructionPrefix.time index).isLt; omega)

private def dword (index : Fin 60) : Usize :=
  word (ReconstructionPrefix.depth index) (by unfold ReconstructionPrefix.depth; split_ifs <;> omega)

private theorem decode_call (index : Usize) (inside : index.val < 60) :
    decode index = ok (cword ⟨index.val, inside⟩, tword ⟨index.val, inside⟩, dword ⟨index.val, inside⟩) := by
  unfold decode
  by_cases low : index.val < 30
  · have guard : index < 30#usize := by scalar_tac
    rw [if_pos guard, div_call index 10#usize (by omega) (by decide), bind_tc_ok,
      rem_call index 10#usize (by omega) (by decide), bind_tc_ok]
    simp only [cword, tword, dword, ReconstructionPrefix.component, ReconstructionPrefix.time,
      ReconstructionPrefix.depth, if_pos low, dif_pos low]
    rfl
  · have guard : ¬index < 30#usize := by scalar_tac
    rw [if_neg guard]
    by_cases middle : index.val < 57
    · have guard : index < 57#usize := by scalar_tac
      rw [if_pos guard, sub_call index 30#usize (by omega) (by scalar_tac), bind_tc_ok]
      rw [div_call _ 9#usize (by simp; omega) (by decide), bind_tc_ok,
        rem_call _ 9#usize (by simp; omega) (by decide), bind_tc_ok]
      simp only [cword, tword, dword, ReconstructionPrefix.component, ReconstructionPrefix.time,
        ReconstructionPrefix.depth, if_neg low, dif_neg low, if_pos middle, dif_pos middle, word_val]
      rfl
    · have guard : ¬index < 57#usize := by scalar_tac
      rw [if_neg guard, sub_call index 57#usize (by omega) (by scalar_tac), bind_tc_ok]
      simp only [cword, tword, dword, ReconstructionPrefix.component, ReconstructionPrefix.time,
        ReconstructionPrefix.depth, if_neg low, dif_neg low, if_neg middle, dif_neg middle]
      rfl

private def writeArrays (workspace : Workspace) (component time depth : Usize) (value : Integer64) :
    Result (PrimitiveAssembly.Polynomial 10#usize × PrimitiveAssembly.Polynomial 9#usize × Array Integer64 3#usize) := do
  if component = 0#usize then
    let _ ← Array.index_usize workspace.w time
    let (row, back) ← Array.index_mut_usize workspace.w time
    let updated ← Array.update row depth value
    ok (back updated, workspace.chi, workspace.eta)
  else
    let (chi, eta) ←
      if component = 1#usize then do
        let _ ← Array.index_usize workspace.chi time
        let (row, back) ← Array.index_mut_usize workspace.chi time
        let updated ← Array.update row depth value
        ok (back updated, workspace.eta)
      else do
        let updated ← Array.update workspace.eta time value
        ok (workspace.chi, updated)
    ok (workspace.w, chi, eta)

set_option backward.isDefEq.respectTransparency false in
private theorem writeArrays_call (workspace : Workspace) (index : Fin 60) (value : Integer64) :
    writeArrays workspace (cword index) (tword index) (dword index) value =
      ok ((ReconstructionPrefix.setStored workspace index value).w,
        (ReconstructionPrefix.setStored workspace index value).chi,
        (ReconstructionPrefix.setStored workspace index value).eta) := by
  have bound := index.isLt
  by_cases low : index.val < 30
  · have component : cword index = 0#usize := by simp [cword, ReconstructionPrefix.component, low]; rfl
    rw [writeArrays, component, if_pos rfl]
    have time_bound : (tword index).val < 3 := by simp [tword, ReconstructionPrefix.time, low]; omega
    have depth_bound : (dword index).val < 10 := by simp [dword, ReconstructionPrefix.depth, low]; omega
    rw [readAt_call workspace.w (tword index) time_bound, bind_tc_ok, Array.index_mut_usize,
      readAt_call workspace.w (tword index) time_bound, bind_tc_ok]
    simp only [bind_tc_ok]
    dsimp! only
    obtain ⟨updated, called, same⟩ := spec_imp_exists
      (Array.update_spec (readAt workspace.w ⟨(tword index).val, time_bound⟩)
        (dword index) value (by simpa using depth_bound))
    subst updated
    rw [called, bind_tc_ok]
    simp only [ReconstructionPrefix.setStored, dif_pos low, tword, dword, setRows,
      ReconstructionPrefix.time, ReconstructionPrefix.depth, if_pos low]
  · by_cases middle : index.val < 57
    · have component : cword index = 1#usize := by simp [cword, ReconstructionPrefix.component, low, middle]; rfl
      rw [writeArrays, component, if_neg (by decide : (1#usize : Usize) ≠ 0#usize), if_pos rfl]
      have time_bound : (tword index).val < 3 := by simp [tword, ReconstructionPrefix.time, low, middle]; omega
      have depth_bound : (dword index).val < 9 := by simp [dword, ReconstructionPrefix.depth, low, middle]; omega
      rw [readAt_call workspace.chi (tword index) time_bound, bind_tc_ok, Array.index_mut_usize,
        readAt_call workspace.chi (tword index) time_bound, bind_tc_ok]
      simp only [bind_tc_ok]
      dsimp! only
      obtain ⟨updated, called, same⟩ := spec_imp_exists
        (Array.update_spec (readAt workspace.chi ⟨(tword index).val, time_bound⟩)
          (dword index) value (by simpa using depth_bound))
      subst updated
      rw [called, bind_tc_ok]
      simp only [ReconstructionPrefix.setStored, dif_neg low, dif_pos middle, tword, dword, setRows,
        ReconstructionPrefix.time, ReconstructionPrefix.depth, if_neg low, if_pos middle]
      rfl
    · have component : cword index = 2#usize := by simp [cword, ReconstructionPrefix.component, low, middle]; rfl
      obtain ⟨updated, called, same⟩ := spec_imp_exists
        (Array.update_spec workspace.eta (tword index) value (by
          have time_bound : (tword index).val < 3 := by
            simp [tword, ReconstructionPrefix.time, low, middle]
            omega
          simpa using time_bound))
      subst updated
      rw [writeArrays, component, if_neg (by decide : (2#usize : Usize) ≠ 0#usize),
        if_neg (by decide : (2#usize : Usize) ≠ 1#usize), called, bind_tc_ok]
      simp only [ReconstructionPrefix.setStored, dif_neg low, dif_neg middle, tword,
        ReconstructionPrefix.time, bind_tc_ok]
      rfl

private def stageCall (receipt : Receipt) (state : State) (mode phase : Usize) :
    Result (core.result.Result Unit ResidualTerminal × State) := do
  let (component, time, depth) ← decode state.index
  let returned ← assembly.reconstruct receipt state.workspace.inputs mode phase component time depth
  let checked ← checked returned (.ArithmeticCapacity .Reconstruction)
  let branch ← core.result.Result.Insts.CoreOpsTry.branch checked
  match branch with
  | .Continue value => do
    let (w, chi, eta) ← writeArrays state.workspace component time depth value
    let index ← state.index + 1#usize
    let (stage, next_index) ←
      if index = 60#usize then ok (ResidualStage.Poloidal, 0#usize) else ok (ResidualStage.Reconstruction, index)
    let batches ← state.completed_batches + 1#u64
    ok (.Ok (), {state with
      workspace := {state.workspace with w := w, chi := chi, eta := eta}
      stage := stage, index := next_index, completed_batches := batches})
  | .Break residual => do
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame ResidualTerminal) residual
    ok (error, state)

private theorem source_step (receipt : Receipt) (state : State) (mode phase : Usize)
    (mode_call : state.mode_phase / 2#usize = ok mode)
    (phase_call : state.mode_phase % 2#usize = ok phase)
    (stage : state.stage = .Reconstruction) : step receipt state = stageCall receipt state mode phase := by
  unfold step
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, stage]
  rfl

def Frame (before after : State) : Prop :=
  after = {before with
    workspace := {before.workspace with w := after.workspace.w, chi := after.workspace.chi, eta := after.workspace.eta}
    stage := after.stage, index := after.index, completed_batches := after.completed_batches}

structure Advanced (receipt : Receipt) (before : State) (inside : before.index.val < 60) (after : State) : Prop where
  frame : Frame before after
  index : after.index.val = if before.index.val+1 = 60 then 0 else before.index.val+1
  stage : after.stage = if before.index.val+1 = 60 then .Poloidal else .Reconstruction
  batches : after.completed_batches.val = before.completed_batches.val+1
  counter : before.completed_batches.val < 18446744073709551615
  custody : ∃ mode phase value,
    before.mode_phase / 2#usize = ok mode ∧ before.mode_phase % 2#usize = ok phase ∧
    assembly.reconstruct receipt before.workspace.inputs mode phase
      (cword ⟨before.index.val, inside⟩) (tword ⟨before.index.val, inside⟩) (dword ⟨before.index.val, inside⟩) = ok (.Ok value) ∧
    after.workspace = ReconstructionPrefix.setStored before.workspace ⟨before.index.val, inside⟩ value

set_option backward.isDefEq.respectTransparency false in
theorem step_successful (receipt : Receipt) (before after : State)
    (context : SetupContext receipt before.workspace.inputs) (visit : before.mode_phase.val < 6)
    (stage : before.stage = .Reconstruction) (inside : before.index.val < 60)
    (invariant : ReconstructionPrefix.Prefix receipt before.workspace.inputs ⟨before.mode_phase.val, visit⟩
      before.workspace before.index.val)
    (called : step receipt before = ok (.Ok (), after)) :
    Advanced receipt before inside after ∧
      ReconstructionPrefix.Prefix receipt before.workspace.inputs ⟨before.mode_phase.val, visit⟩
        after.workspace (before.index.val+1) := by
  let mode := word (before.mode_phase.val / 2) (by omega)
  let phase := word (before.mode_phase.val % 2) (by omega)
  have mode_call : before.mode_phase / 2#usize = ok mode :=
    div_call _ _ (by omega) (by decide)
  have phase_call : before.mode_phase % 2#usize = ok phase :=
    rem_call _ _ (by omega) (by decide)
  rw [source_step receipt before mode phase mode_call phase_call stage, stageCall,
    decode_call before.index inside, bind_tc_ok] at called
  dsimp! only at called
  obtain ⟨returned, reconstructed, continued⟩ := bind_success called
  cases returned with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok value =>
    have exact_value : rational value = ReconstructionPrefix.target receipt before.workspace.inputs
        ⟨before.mode_phase.val, visit⟩ ⟨before.index.val, inside⟩ := by
      have meaning := ReconstructionAssembly.reconstruct_spec receipt before.workspace.inputs mode phase
        (cword ⟨before.index.val, inside⟩) (tword ⟨before.index.val, inside⟩) (dword ⟨before.index.val, inside⟩)
        (by dsimp [mode]; omega) (by dsimp [phase]; omega)
        (by simp only [cword, word_val]; exact (ReconstructionPrefix.component _).isLt)
        (by simp only [tword, word_val]; exact (ReconstructionPrefix.time _).isLt)
        context.order.poloidal_upper context.order.transverse_upper context.bits
        (ReconstructionPrefix.depth_valid ⟨before.index.val, inside⟩)
      rw [reconstructed, spec_ok] at meaning
      simpa only [SignedArithmetic.Meaning, rational, ReconstructionPrefix.target,
        ReconstructionPrefix.mode, ReconstructionPrefix.phase, mode, phase, cword, tword, dword, word_val] using meaning
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    rw [writeArrays_call, bind_tc_ok] at continued
    dsimp! only at continued
    obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
      (Usize.add_spec (x := before.index) (y := 1#usize) (by scalar_tac))
    have next_eq : next.val = before.index.val+1 := by scalar_tac
    rw [next_call, bind_tc_ok] at continued
    split_ifs at continued with final
    all_goals
      simp only [bind_tc_ok] at continued
      dsimp! only at continued
      obtain ⟨batches, batches_call, ended⟩ := bind_success continued
      have batch_equation := increment_success before.completed_batches batches batches_call
      cases ended
      have installed := ReconstructionPrefix.setStored_frame before.workspace ⟨before.index.val, inside⟩ value
      refine ⟨⟨rfl, ?_, ?_, batch_equation.2, batch_equation.1,
        ⟨mode, phase, value, mode_call, phase_call, reconstructed, installed⟩⟩, ?_⟩
      · split_ifs <;> first | rfl | exact next_eq | (exfalso; scalar_tac)
      · split_ifs <;> first | rfl | (exfalso; scalar_tac)
      · rw [installed]
        exact ReconstructionPrefix.advance invariant exact_value

theorem Advanced.inputs {receipt : Receipt} {before after : State} {inside : before.index.val < 60}
    (advanced : Advanced receipt before inside after) : after.workspace.inputs = before.workspace.inputs := by
  exact congrArg (fun state => state.workspace.inputs) advanced.frame

theorem Advanced.visit {receipt : Receipt} {before after : State} {inside : before.index.val < 60}
    (advanced : Advanced receipt before inside after) : after.mode_phase = before.mode_phase := by
  exact congrArg (fun state => state.mode_phase) advanced.frame

theorem step_complete (receipt : Receipt) (before after : State)
    (context : SetupContext receipt before.workspace.inputs) (visit : before.mode_phase.val < 6)
    (stage : before.stage = .Reconstruction) (inside : before.index.val < 60)
    (invariant : ReconstructionPrefix.Prefix receipt before.workspace.inputs ⟨before.mode_phase.val, visit⟩
      before.workspace before.index.val)
    (last : before.index.val+1 = 60) (called : step receipt before = ok (.Ok (), after)) :
    Advanced receipt before inside after ∧
      ReconstructionPrefix.Completed receipt before.workspace.inputs ⟨before.mode_phase.val, visit⟩ after.workspace ∧
      after.stage = .Poloidal ∧ after.index.val = 0 := by
  obtain ⟨advanced, invariant⟩ := step_successful receipt before after context visit stage inside invariant called
  refine ⟨advanced, ?_, ?_, ?_⟩
  · simpa only [last] using invariant
  · simpa only [last, ↓reduceIte] using advanced.stage
  · simpa only [last, ↓reduceIte] using advanced.index

set_option backward.isDefEq.respectTransparency false in
theorem step_refused (receipt : Receipt) (before after : State)
    (stage : before.stage = .Reconstruction) (refusal : ResidualTerminal)
    (called : step receipt before = ok (.Err refusal, after)) :
    after = before ∧ refusal = .ArithmeticCapacity .Reconstruction := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists
    (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists
    (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  rw [source_step receipt before mode phase mode_call phase_call stage, stageCall] at called
  obtain ⟨cursor, _, continued⟩ := bind_success called
  rcases cursor with ⟨component, time, depth⟩
  obtain ⟨returned, _, continued⟩ := bind_success continued
  cases returned with
  | Err capacity =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at continued
    cases continued
    exact ⟨rfl, rfl⟩
  | Ok value =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨arrays, _, continued⟩ := bind_success continued
    rcases arrays with ⟨w, chi, eta⟩
    obtain ⟨index, _, continued⟩ := bind_success continued
    obtain ⟨cursor, _, continued⟩ := bind_success continued
    rcases cursor with ⟨stage, next_index⟩
    obtain ⟨batches, _, ended⟩ := bind_success continued
    cases ended

end
end Navier.FreeSurfaceResponseResidualSource.ReconstructionTraversal
