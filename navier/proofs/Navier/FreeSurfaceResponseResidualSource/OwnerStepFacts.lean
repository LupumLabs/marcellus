import Navier.FreeSurfaceResponseResidualSource.OwnerStepFrame
import Navier.FreeSurfaceResponseResidualSource.OwnerPrelude
import Navier.FreeSurfaceResponseResidualSource.ClockTotality
import Navier.FreeSurfaceResponseResidualSource.MomentTraversal

/-! Observed success discharges checked-counter premises of the remaining
precursor and moment branches. These contacts do not promise that a source call
will return, or that an arbitrary state is reachable from an initialized owner. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerStepFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual TraversalContext

def CounterContact (before after : State) : Prop :=
  before.completed_batches + 1#u64 = ok after.completed_batches

theorem CounterContact.safe {before after : State} (contact : CounterContact before after) :
    before.completed_batches.val < 18446744073709551615 ∧
      after.completed_batches.val = before.completed_batches.val+1 :=
  increment_success before.completed_batches after.completed_batches contact

set_option backward.isDefEq.respectTransparency false in
theorem admission_counted (receipt : Receipt) (before after : State)
    (stage : before.stage = .Admission) (called : step receipt before = ok (.Ok (), after)) :
    CounterContact before after := by
  rw [OwnerAdmission.step_admission receipt before stage, OwnerAdmission.admission] at called
  obtain ⟨selected, _, continued⟩ := bind_success called
  cases selected with
  | none => cases continued
  | some word =>
    obtain ⟨decoded, _, continued⟩ := bind_success continued
    cases decoded with
    | none => cases continued
    | some part =>
      have update := (OwnerAdmission.admission_part_successful before part after continued).2
      unfold OwnerAdmission.admissionUpdate at update
      obtain ⟨⟨minimum, maximum⟩, _, continued⟩ := bind_success update
      dsimp! only at continued
      obtain ⟨index, _, continued⟩ := bind_success continued
      obtain ⟨⟨stage, next_index⟩, _, continued⟩ := bind_success continued
      dsimp! only at continued
      obtain ⟨batches, counted, ended⟩ := bind_success continued
      cases ended
      exact counted

set_option backward.isDefEq.respectTransparency false in
theorem clocks_counted (receipt : Receipt) (before after : State)
    (stage : before.stage = .Clocks) (called : step receipt before = ok (.Ok (), after)) :
    CounterContact before after := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  simp only [step, mode_call, bind_tc_ok, phase_call, stage] at called
  obtain ⟨clock_result, _, continued⟩ := bind_success called
  cases clock_result with
  | Err refusal =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok pair =>
    rcases pair with ⟨defect, order⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨defects, _, continued⟩ := bind_success continued
    obtain ⟨orders, _, continued⟩ := bind_success continued
    obtain ⟨index, _, continued⟩ := bind_success continued
    obtain ⟨⟨stage, next_index⟩, _, continued⟩ := bind_success continued
    dsimp! only at continued
    obtain ⟨batches, counted, ended⟩ := bind_success continued
    cases ended
    exact counted

set_option backward.isDefEq.respectTransparency false in
theorem factors_counted (receipt : Receipt) (before after : State)
    (stage : before.stage = .ModeFactors) (called : step receipt before = ok (.Ok (), after)) :
    CounterContact before after := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  simp only [step, mode_call, bind_tc_ok, phase_call, stage] at called
  obtain ⟨wave, _, continued⟩ := bind_success called
  obtain ⟨x, _, continued⟩ := bind_success continued
  simp only [lift, bind_tc_ok] at continued
  obtain ⟨xx, _, continued⟩ := bind_success continued
  obtain ⟨y, _, continued⟩ := bind_success continued
  obtain ⟨yy, _, continued⟩ := bind_success continued
  obtain ⟨sum, _, continued⟩ := bind_success continued
  obtain ⟨factors, _, continued⟩ := bind_success continued
  cases factors with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok factors =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨batches, counted, ended⟩ := bind_success continued
    cases ended
    exact counted

set_option backward.isDefEq.respectTransparency false in
theorem moments_counted (receipt : Receipt) (before after : State)
    (stage : before.stage = .Moments) (called : step receipt before = ok (.Ok (), after)) :
    CounterContact before after := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  simp only [step, mode_call, bind_tc_ok, phase_call, stage] at called
  obtain ⟨pair, _, continued⟩ := bind_success called
  cases pair with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok pair =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨moment, _, continued⟩ := bind_success continued
    obtain ⟨sum, _, continued⟩ := bind_success continued
    cases sum with
    | Err capacity =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
    | Ok sum =>
      simp only [bind_tc_ok] at continued
      obtain ⟨moments, _, continued⟩ := bind_success continued
      obtain ⟨second, _, continued⟩ := bind_success continued
      obtain ⟨size, _, continued⟩ := bind_success continued
      obtain ⟨⟨first, second⟩, _, continued⟩ := bind_success continued
      dsimp! only at continued
      obtain ⟨⟨channel, first, second⟩, _, continued⟩ := bind_success continued
      dsimp! only at continued
      obtain ⟨⟨stage, index, channel⟩, _, continued⟩ := bind_success continued
      dsimp! only at continued
      obtain ⟨batches, counted, ended⟩ := bind_success continued
      cases ended
      exact counted

/-- Direct Complete calls still perform the final checked increment. The
public owner loop skips this branch; no exact global count is asserted here. -/
theorem complete_successful (receipt : Receipt) (before after : State)
    (stage : before.stage = .Complete) (called : step receipt before = ok (.Ok (), after)) :
    CounterContact before after ∧
      after = {before with completed_batches := after.completed_batches} := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  simp only [step, mode_call, bind_tc_ok, phase_call, stage] at called
  obtain ⟨batches, counted, ended⟩ := bind_success called
  cases ended
  refine ⟨counted, ?_⟩
  simp only [stage]

def Remaining (stage : ResidualStage) : Prop :=
  stage = .Admission ∨ stage = .Setup ∨ stage = .Clocks ∨
    stage = .ModeFactors ∨ stage = .Moments ∨ stage = .Complete

theorem remaining_counted (receipt : Receipt) (before after : State)
    (remaining : Remaining before.stage) (called : step receipt before = ok (.Ok (), after)) :
    CounterContact before after := by
  rcases remaining with stage | stage | stage | stage | stage | stage
  · exact admission_counted receipt before after stage called
  · exact (OwnerPrelude.setup_successful receipt before after stage called).counted
  · exact clocks_counted receipt before after stage called
  · exact factors_counted receipt before after stage called
  · exact moments_counted receipt before after stage called
  · exact (complete_successful receipt before after stage called).1

theorem remaining_counter (receipt : Receipt) (before after : State)
    (remaining : Remaining before.stage) (called : step receipt before = ok (.Ok (), after)) :
    before.completed_batches.val < 18446744073709551615 ∧
      after.completed_batches.val = before.completed_batches.val+1 :=
  (remaining_counted receipt before after remaining called).safe

/-- Accepted clock framing uses safety recovered from this executed call. -/
theorem clocks_successful (receipt : Receipt) (before after : State)
    (stage : before.stage = .Clocks) (inside : before.index.val < 2)
    (called : step receipt before = ok (.Ok (), after)) :
    PreparationStages.Clocks.Advanced receipt before after :=
  (ClockTotality.step_successful receipt before after stage inside
    (clocks_counted receipt before after stage called).safe.1 called).1

theorem factors_successful (receipt : Receipt) (before after : State)
    (stage : before.stage = .ModeFactors) (valid : PreparationStages.ModeFactors.CursorValid before)
    (called : step receipt before = ok (.Ok (), after)) :
    PreparationStages.ModeFactors.Advanced before after :=
  PreparationStages.ModeFactors.step_successful receipt before after valid stage
    (factors_counted receipt before after stage called).safe.1 called

/-- The accepted moment branch specification is now instantiated using the
observed checked increment rather than a caller counter bound. -/
theorem moments_successful (receipt : Receipt) (before after : State)
    (invariant : MomentTraversal.MomentInvariant before)
    (called : step receipt before = ok (.Ok (), after)) :
    MomentTraversal.Advanced before invariant.toCursorValid after ∧
      (MomentTraversal.MomentInvariant after ∨ MomentTraversal.Completed after) :=
  MomentTraversal.step_successful receipt before after invariant
    (moments_counted receipt before after invariant.stage called).safe.1 called

end
end Navier.FreeSurfaceResponseResidualSource.OwnerStepFacts
