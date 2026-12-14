import Navier.FreeSurfaceResponseResidualSource.TraversalContext
import Navier.FreeSurfaceResponseResidualSource.CombineAssembly

/-! Counter slack is extracted from the final checked increment of an observed
successful source call. These contacts promise no arithmetic availability. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ScaleObserved

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual TraversalContext

noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem scale_counter (receipt : Receipt) (before after : State)
    (stage : before.stage = .Scale) (called : step receipt before = ok (.Ok (), after)) :
    before.completed_batches.val < 18446744073709551615 ∧
      after.completed_batches.val = before.completed_batches.val+1 := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  unfold step at called
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, stage] at called
  obtain ⟨moment, _, continued⟩ := bind_success called
  split_ifs at continued
  · simp at continued
  · obtain ⟨scaled, _, continued⟩ := bind_success continued
    cases scaled with
    | Err capacity =>
      simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
    | Ok scaled =>
      simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
      obtain ⟨charge, _, continued⟩ := bind_success continued
      obtain ⟨sum, _, continued⟩ := bind_success continued
      cases sum with
      | Err capacity =>
        simp [
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
      | Ok sum =>
        simp only [ bind_tc_ok] at continued
        obtain ⟨charges, _, continued⟩ := bind_success continued
        obtain ⟨index, _, continued⟩ := bind_success continued
        obtain ⟨⟨moments, next_stage, visit, next_index⟩, _, continued⟩ := bind_success continued
        dsimp! only at continued
        obtain ⟨batches, batches_call, ended⟩ := bind_success continued
        have equation := increment_success before.completed_batches batches batches_call
        cases ended
        exact equation

set_option backward.isDefEq.respectTransparency false in
theorem scale_refused (receipt : Receipt) (before after : State)
    (stage : before.stage = .Scale) (refusal : ResidualTerminal)
    (called : step receipt before = ok (.Err refusal, after)) :
    after = before ∧ (refusal = .ArithmeticInvariant .Scale ∨ refusal = .ArithmeticCapacity .Scale) := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  unfold step at called
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, stage] at called
  obtain ⟨moment, _, continued⟩ := bind_success called
  split_ifs at continued
  · cases continued
    exact ⟨rfl, Or.inl rfl⟩
  · obtain ⟨scaled, _, continued⟩ := bind_success continued
    cases scaled with
    | Err capacity =>
      simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
      cases continued
      exact ⟨rfl, Or.inr rfl⟩
    | Ok scaled =>
      simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
      obtain ⟨charge, _, continued⟩ := bind_success continued
      obtain ⟨sum, _, continued⟩ := bind_success continued
      cases sum with
      | Err capacity =>
        simp only [ bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
        cases continued
        exact ⟨rfl, Or.inr rfl⟩
      | Ok sum =>
        simp only [ bind_tc_ok] at continued
        obtain ⟨charges, _, continued⟩ := bind_success continued
        obtain ⟨index, _, continued⟩ := bind_success continued
        obtain ⟨⟨moments, next_stage, visit, next_index⟩, _, continued⟩ := bind_success continued
        dsimp! only at continued
        obtain ⟨batches, _, ended⟩ := bind_success continued
        simp at ended

set_option backward.isDefEq.respectTransparency false in
theorem combine_counter (receipt : Receipt) (before after : State)
    (stage : before.stage = .Combine) (called : step receipt before = ok (.Ok (), after)) :
    before.completed_batches.val < 18446744073709551615 ∧
      after.completed_batches.val = before.completed_batches.val+1 := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  unfold step at called
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, stage] at called
  obtain ⟨charge0, _, continued⟩ := bind_success called
  obtain ⟨charge1, _, continued⟩ := bind_success continued
  obtain ⟨first, _, continued⟩ := bind_success continued
  cases first with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok first =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨charge2, _, continued⟩ := bind_success continued
    obtain ⟨total, _, continued⟩ := bind_success continued
    cases total with
    | Err capacity =>
      simp [
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
    | Ok total =>
      simp only [ bind_tc_ok] at continued
      obtain ⟨denominator, _, continued⟩ := bind_success continued
      obtain ⟨nonzero, _, continued⟩ := bind_success continued
      cases nonzero with
      | none => simp at continued
      | some denominator =>
        obtain ⟨batches, batches_call, ended⟩ := bind_success continued
        have equation := increment_success before.completed_batches batches batches_call
        cases ended
        exact equation

end
end Navier.FreeSurfaceResponseResidualSource.ScaleObserved
