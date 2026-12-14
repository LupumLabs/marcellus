import Navier.FreeSurfaceResponseResidualSource.TraversalContext

/-! Actual initialized Admission and successful Setup retain the owner data
needed to seed the later traversal invariant. No history is invented for an
arbitrary or latched state, and no successful arithmetic call is postulated. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerPrelude

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual TraversalContext

def AdmissionFrame (receipt : Receipt) (state : State) : Prop :=
  state = {(Initialization.initial receipt).state with
    stage := state.stage
    index := state.index
    minimum_exponent := state.minimum_exponent
    maximum_top := state.maximum_top
    completed_batches := state.completed_batches}

/-- The initialized source history changes exactly the five Admission fields. -/
theorem history_frame (receipt : Receipt) (count : Nat) (state : State)
    (history : AdmissionPrefix.History receipt count state) : AdmissionFrame receipt state := by
  induction history with
  | initial => rfl
  | @advance count state next previous more called inherited =>
    have summary := AdmissionPrefix.history_prefix receipt count state previous
    have stage : state.stage = .Admission := by
      simpa only [if_neg (by omega : count ≠ 352)] using summary.stage
    have inside : state.index.val < 352 := by
      have index := summary.index
      simp only [if_neg (by omega : count ≠ 352)] at index
      omega
    obtain ⟨part, _, decoded, _, update_call⟩ :=
      OwnerAdmission.admission_successful receipt state next stage inside called
    have update := AdmissionTraversal.update_successful state _ part next decoded inside
      (by rw [summary.batches]; exact summary.count_bound) update_call
    change next = _
    calc
      next = {state with
          stage := next.stage
          index := next.index
          minimum_exponent := next.minimum_exponent
          maximum_top := next.maximum_top
          completed_batches := next.completed_batches} := update.frame
      _ = _ := by rw [show state = _ from inherited]

theorem admission_untouched (receipt : Receipt) (count : Nat) (state : State)
    (history : AdmissionPrefix.History receipt count state) :
    state.workspace = Initialization.zeroWorkspace ∧
      state.chart = (Initialization.initial receipt).state.chart ∧ state.terminal = none ∧
      state.mode_phase = 0#usize ∧ state.channel = 0#usize ∧
      state.first = 0#usize ∧ state.second = 0#usize := by
  have frame := history_frame receipt count state history
  change state = _ at frame
  rw [frame]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cursor and count are the actual prefix equations, including the final reset. -/
theorem admission_cursor (receipt : Receipt) (count : Nat) (state : State)
    (history : AdmissionPrefix.History receipt count state) :
    count ≤ 352 ∧ state.stage = (if count = 352 then .Setup else .Admission) ∧
      state.index.val = (if count = 352 then 0 else count) ∧
      state.completed_batches.val = count := by
  have summary := AdmissionPrefix.history_prefix receipt count state history
  exact ⟨summary.count_bound, summary.stage, summary.index, summary.batches⟩

def SetupFrame (before after : State) : Prop :=
  after = {before with
    workspace := {before.workspace with
      inputs := after.workspace.inputs, denominator := after.workspace.denominator}
    stage := .Clocks
    completed_batches := after.completed_batches}

structure SetupAdvanced (receipt : Receipt) (before after : State) : Prop where
  calls : ∃ bits,
    inputs receipt bits = ok (.Ok after.workspace.inputs) ∧
    assembly.denominator after.workspace.inputs = ok (.Ok after.workspace.denominator)
  frame : SetupFrame before after
  counted : before.completed_batches + 1#u64 = ok after.completed_batches

set_option backward.isDefEq.respectTransparency false in
/-- Source success retains its actual inputs/denominator and full unchanged-field
frame. The checked counter call is recovered from the executed tail. -/
theorem setup_successful (receipt : Receipt) (before after : State)
    (stage : before.stage = .Setup) (called : step receipt before = ok (.Ok (), after)) :
    SetupAdvanced receipt before after := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists
    (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists
    (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  simp only [step, mode_call, bind_tc_ok, phase_call, stage] at called
  split at called <;> try cases called
  split at called <;> try cases called
  split at called <;> try cases called
  split at called <;> try cases called
  obtain ⟨negative, _, continued⟩ := bind_success called
  simp only [lift, bind_tc_ok] at continued
  obtain ⟨width, _, continued⟩ := bind_success continued
  split at continued <;> try cases continued
  split at continued <;> try cases continued
  obtain ⟨input, input_call, continued⟩ := bind_success continued
  cases input with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok output =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨denominator, denominator_call, continued⟩ := bind_success continued
    cases denominator with
    | Err capacity =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
    | Ok denominator =>
      simp only [bind_tc_ok] at continued
      obtain ⟨batches, counted, ended⟩ := bind_success continued
      cases ended
      exact ⟨⟨_, input_call, denominator_call⟩, rfl, counted⟩

theorem SetupAdvanced.stage {receipt : Receipt} {before after : State}
    (advanced : SetupAdvanced receipt before after) : after.stage = .Clocks := by
  rw [advanced.frame]

theorem SetupAdvanced.counter {receipt : Receipt} {before after : State}
    (advanced : SetupAdvanced receipt before after) :
    before.completed_batches.val < 18446744073709551615 ∧
      after.completed_batches.val = before.completed_batches.val+1 :=
  increment_success before.completed_batches after.completed_batches advanced.counted

theorem SetupAdvanced.unchanged {receipt : Receipt} {before after : State}
    (advanced : SetupAdvanced receipt before after) :
    after.chart = before.chart ∧ after.terminal = before.terminal ∧
      after.mode_phase = before.mode_phase ∧ after.index = before.index ∧
      after.channel = before.channel ∧ after.first = before.first ∧ after.second = before.second ∧
      after.minimum_exponent = before.minimum_exponent ∧ after.maximum_top = before.maximum_top ∧
      after.workspace.charges = before.workspace.charges ∧
      after.workspace.moments = before.workspace.moments ∧
      after.workspace.checked_denominator = before.workspace.checked_denominator ∧
      after.workspace.total = before.workspace.total := by
  rw [advanced.frame]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The actual admitted Setup seeds the later owner invariant with untouched
zero charge/moment storage and the original chart; the source calls stay visible. -/
theorem admitted_setup (receipt : Receipt) (before after : State)
    (history : AdmissionPrefix.History receipt 352 before)
    (called : step receipt before = ok (.Ok (), after)) :
    SetupAdvanced receipt before after ∧
      after.workspace.charges = Initialization.zeroWorkspace.charges ∧
      after.workspace.moments = Initialization.zeroWorkspace.moments ∧
      after.chart = (Initialization.initial receipt).state.chart ∧ after.terminal = none ∧
      after.mode_phase = 0#usize ∧ after.index = 0#usize ∧
      after.channel = 0#usize ∧ after.first = 0#usize ∧ after.second = 0#usize ∧
      after.completed_batches.val = 353 := by
  have summary := AdmissionPrefix.history_prefix receipt 352 before history
  have stage : before.stage = .Setup := by simpa using summary.stage
  have advanced := setup_successful receipt before after stage called
  have frame := advanced.frame
  obtain ⟨workspace, chart, terminal, visit, channel, first, second⟩ :=
    admission_untouched receipt 352 before history
  have index : before.index = 0#usize := UScalar.eq_imp _ _ (by simpa using summary.index)
  have batches := advanced.counter.2
  rw [summary.batches] at batches
  refine ⟨advanced, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  all_goals rw [frame]
  · change before.workspace.charges = Initialization.zeroWorkspace.charges
    exact congrArg Workspace.charges workspace
  · change before.workspace.moments = Initialization.zeroWorkspace.moments
    exact congrArg Workspace.moments workspace
  · exact chart
  · exact terminal
  · exact visit
  · exact index
  · exact channel
  · exact first
  · exact second

end
end Navier.FreeSurfaceResponseResidualSource.OwnerPrelude
