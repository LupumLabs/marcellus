import Navier.FreeSurfaceResponseResidualSource.SetupInputs
import Navier.FreeSurfaceResponseResidualSource.FactorAssembly
import Mathlib.Tactic.FinCases

/-! Source-bound preparation transitions. Setup supplies its own order guard;
ModeFactors derives the captured catalogue number before factor assembly.
Clock continuation is conditional on the actual clock call returning. Totality
of the emitted triple-evaluation clock arithmetic remains a separate leaf. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PreparationStages

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
abbrev Receipt := free_surface.response.Receipt

private theorem bind_success {α β : Type} {input : Result α} {next : α → Result β}
    {returned : β} (called : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

structure OrderValid (receipt : Receipt) : Prop where
  poloidal_lower : 2 ≤ receipt.operator.order.poloidal.val
  poloidal_upper : receipt.operator.order.poloidal.val ≤ 8
  transverse_lower : 1 ≤ receipt.operator.order.transverse.val
  transverse_upper : receipt.operator.order.transverse.val ≤ 8

/-- These bounds come from the executed Setup guard, with no caller order or
admission premise. -/
theorem setup_order (receipt : Receipt) (state next : State)
    (stage : state.stage = .Setup)
    (called : step receipt state = ok (.Ok (), next)) : OrderValid receipt := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists
    (Usize.div_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists
    (Usize.rem_spec state.mode_phase (y := 2#usize) (by decide))
  simp only [step, mode_call, bind_tc_ok, phase_call, stage] at called
  by_cases poloidal_low : receipt.operator.order.poloidal < 2#usize
  · rw [if_pos poloidal_low] at called
    cases called
  rw [if_neg poloidal_low] at called
  by_cases poloidal_high : receipt.operator.order.poloidal > 8#usize
  · rw [if_pos poloidal_high] at called
    cases called
  rw [if_neg poloidal_high] at called
  by_cases transverse_low : receipt.operator.order.transverse < 1#usize
  · rw [if_pos transverse_low] at called
    cases called
  rw [if_neg transverse_low] at called
  by_cases transverse_high : receipt.operator.order.transverse > 8#usize
  · rw [if_pos transverse_high] at called
    cases called
  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩

theorem admitted_setup_order (receipt : Receipt) (state next : State)
    (history : AdmissionPrefix.History receipt 352 state)
    (called : step receipt state = ok (.Ok (), next)) : OrderValid receipt := by
  have admitted := AdmissionPrefix.history_prefix receipt 352 state history
  exact setup_order receipt state next (by simpa using admitted.stage) called

private def readAt {T : Type} {N : Usize} (values : Array T N) (index : Fin N.val) : T :=
  values.val[index.val]'(by rw [values.property]; exact index.isLt)

private theorem read_call {T : Type} {N : Usize} (values : Array T N) (index : Usize)
    (inside : index.val < N.val) :
    Array.index_usize values index = ok (readAt values ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec values index (by simpa using inside))
  have equal : read = readAt values ⟨index.val, inside⟩ := same
  simpa only [equal] using called

namespace ModeFactors

def catalogueNumber (mode : Nat) : Nat := if mode = 0 then 1 else if mode = 1 then 4 else 5

/-- The emitted catalogue lookup, integer squares and unsigned cast, before
the actual assembly call. -/
def waveNumber (mode : Usize) : Result U64 := do
  let wave ← Array.index_usize free_surface.response.WAVES mode
  let x ← Array.index_usize wave 0#usize
  let x1 ← lift (core.convert.num.FromI64I32.from x)
  let x2 ← lift (core.convert.num.FromI64I32.from x)
  let xx ← x1 * x2
  let y ← Array.index_usize wave 1#usize
  let y1 ← lift (core.convert.num.FromI64I32.from y)
  let y2 ← lift (core.convert.num.FromI64I32.from y)
  let yy ← y1 * y2
  let sum ← xx + yy
  lift (IScalar.hcast .U64 sum)

private theorem wave_bounds (mode : Fin 3) (axis : Fin 2) :
    0 ≤ (readAt (readAt free_surface.response.WAVES mode) axis).val ∧
      (readAt (readAt free_surface.response.WAVES mode) axis).val ≤ 2 := by
  fin_cases mode <;> fin_cases axis <;>
    norm_num [free_surface.response.WAVES, Array.make, readAt]

private theorem wave_square (mode : Fin 3) :
    (readAt (readAt free_surface.response.WAVES mode) ⟨0, by decide⟩).val ^ 2 +
      (readAt (readAt free_surface.response.WAVES mode) ⟨1, by decide⟩).val ^ 2 =
        (catalogueNumber mode.val : ℤ) := by
  fin_cases mode <;> norm_num [free_surface.response.WAVES, Array.make, readAt, catalogueNumber]

set_option backward.isDefEq.respectTransparency false in
theorem waveNumber_spec (mode : Usize) (inside : mode.val < 3) :
    waveNumber mode ⦃ returned => returned.val = catalogueNumber mode.val ⦄ := by
  let position : Fin 3 := ⟨mode.val, inside⟩
  let wave := readAt free_surface.response.WAVES position
  let x := readAt wave ⟨0, by decide⟩
  let y := readAt wave ⟨1, by decide⟩
  have x_bound : 0 ≤ x.val ∧ x.val ≤ 2 := wave_bounds position 0
  have y_bound : 0 ≤ y.val ∧ y.val ≤ 2 := wave_bounds position 1
  let x64 := core.convert.num.FromI64I32.from x
  let y64 := core.convert.num.FromI64I32.from y
  have x_value : x64.val = x.val := core.convert.num.FromI64I32.from_val_eq x
  have y_value : y64.val = y.val := core.convert.num.FromI64I32.from_val_eq y
  have x_product : 0 ≤ x64.val*x64.val ∧ x64.val*x64.val ≤ 4 := by
    rw [x_value]
    constructor <;> nlinarith [x_bound.1, x_bound.2]
  have y_product : 0 ≤ y64.val*y64.val ∧ y64.val*y64.val ≤ 4 := by
    rw [y_value]
    constructor <;> nlinarith [y_bound.1, y_bound.2]
  obtain ⟨xx, xx_call, xx_value⟩ := spec_imp_exists
    (I64.mul_spec (x := x64) (y := x64) (by scalar_tac) (by scalar_tac))
  obtain ⟨yy, yy_call, yy_value⟩ := spec_imp_exists
    (I64.mul_spec (x := y64) (y := y64) (by scalar_tac) (by scalar_tac))
  have xx_bound : 0 ≤ xx.val ∧ xx.val ≤ 4 := by
    rw [xx_value, x_value]
    constructor <;> nlinarith [x_bound.1, x_bound.2]
  have yy_bound : 0 ≤ yy.val ∧ yy.val ≤ 4 := by
    rw [yy_value, y_value]
    constructor <;> nlinarith [y_bound.1, y_bound.2]
  obtain ⟨sum, sum_call, sum_value⟩ := spec_imp_exists
    (I64.add_spec (x := xx) (y := yy) (by scalar_tac) (by scalar_tac))
  have exact_sum : sum.val = catalogueNumber mode.val := by
    rw [sum_value, xx_value, yy_value, x_value, y_value]
    simpa only [pow_two] using wave_square position
  have cast := IScalar.hcast_inBounds_spec .U64 sum (by scalar_tac)
  have cast_value : (IScalar.hcast .U64 sum).val = catalogueNumber mode.val := by
    have as_integer : ((IScalar.hcast .U64 sum).val : ℤ) = sum.val := by
      simpa only [lift, spec_ok] using cast
    omega
  unfold waveNumber
  rw [read_call free_surface.response.WAVES mode (by simpa using inside), bind_tc_ok,
    read_call wave 0#usize (by decide), bind_tc_ok]
  simp only [lift, bind_tc_ok]
  change (do
    let xx ← x64 * x64
    let y ← Array.index_usize wave 1#usize
    let y1 ← lift (core.convert.num.FromI64I32.from y)
    let y2 ← lift (core.convert.num.FromI64I32.from y)
    let yy ← y1 * y2
    let sum ← xx + yy
    lift (IScalar.hcast .U64 sum)) ⦃ _ ⦄
  rw [xx_call, bind_tc_ok, read_call wave 1#usize (by decide), bind_tc_ok]
  simp only [lift, bind_tc_ok]
  change (do
    let yy ← y64 * y64
    let sum ← xx + yy
    ok (IScalar.hcast .U64 sum)) ⦃ _ ⦄
  rw [yy_call, bind_tc_ok, sum_call, bind_tc_ok]
  simpa only [lift, spec_ok] using cast_value

theorem catalogue (mode : Nat) :
    catalogueNumber mode = 1 ∨ catalogueNumber mode = 4 ∨ catalogueNumber mode = 5 := by
  simp only [catalogueNumber]
  split_ifs <;> simp

structure CursorValid (state : State) : Prop where
  index : state.index = 0#usize
  mode_phase : state.mode_phase.val < 6
  even : state.mode_phase.val % 2 = 0

theorem reachable_visits (state : State) (valid : CursorValid state) :
    state.mode_phase = 0#usize ∨ state.mode_phase = 2#usize ∨ state.mode_phase = 4#usize := by
  have bound := valid.mode_phase
  have parity := valid.even
  scalar_tac

def Frame (before after : State) : Prop :=
  after = {before with
    workspace := {before.workspace with factors := after.workspace.factors}
    stage := after.stage
    index := after.index
    completed_batches := after.completed_batches}

structure Advanced (before after : State) : Prop where
  frame : Frame before after
  stage : after.stage = .Reconstruction
  index : after.index = 0#usize
  batches : after.completed_batches.val = before.completed_batches.val+1
  factors : ∃ mode m,
    before.mode_phase / 2#usize = ok mode ∧ mode.val = before.mode_phase.val/2 ∧
    waveNumber mode = ok m ∧ m.val = catalogueNumber mode.val ∧
    (m.val = 1 ∨ m.val = 4 ∨ m.val = 5) ∧
    assembly.factors before.workspace.inputs m = ok (.Ok after.workspace.factors) ∧
    FactorAssembly.FactorsMeaning before.workspace.inputs m after.workspace.factors

def StepMeaning (before : State)
    (returned : core.result.Result Unit ResidualTerminal × State) : Prop :=
  match returned.1 with
  | .Err refusal => returned.2 = before ∧ refusal = .ArithmeticCapacity .ModeFactors
  | .Ok _ => Advanced before returned.2

set_option backward.isDefEq.respectTransparency false in
theorem step_spec (receipt : Receipt) (state : State) (valid : CursorValid state)
    (stage : state.stage = .ModeFactors)
    (counter : state.completed_batches.val < 18446744073709551615) :
    step receipt state ⦃ returned => StepMeaning state returned ⦄ := by
  obtain ⟨mode, mode_call, mode_value⟩ := spec_imp_exists
    (Usize.div_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists
    (Usize.rem_spec state.mode_phase (y := 2#usize) (by decide))
  have mode_bound : mode.val < 3 := by have := valid.mode_phase; scalar_tac
  obtain ⟨m, m_call, m_value⟩ := spec_imp_exists (waveNumber_spec mode mode_bound)
  obtain ⟨factors, factors_call, factors_value⟩ := spec_imp_exists
    (FactorAssembly.factors_spec state.workspace.inputs m)
  simp only [step, mode_call, bind_tc_ok, phase_call, stage]
  suffices (do
    let m ← waveNumber mode
    let result ← assembly.factors state.workspace.inputs m
    let checked ← checked result (.ArithmeticCapacity .ModeFactors)
    let flow ← core.result.Result.Insts.CoreOpsTry.branch checked
    match flow with
    | .Continue output => do
      let batches ← state.completed_batches + 1#u64
      ok (core.result.Result.Ok (), {state with
        workspace := {state.workspace with factors := output}
        stage := .Reconstruction
        index := 0#usize
        completed_batches := batches})
    | .Break residual => do
      let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame ResidualTerminal) residual
      ok (error, state)) ⦃ returned => StepMeaning state returned ⦄ by
    simp only [waveNumber, bind_assoc_eq, lift, bind_tc_ok] at this ⊢
    convert this using 1
    rfl
  rw [m_call, bind_tc_ok, factors_call, bind_tc_ok]
  cases factors with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, StepMeaning]
  | Ok factors =>
    obtain ⟨batches, batches_call, batches_value⟩ := spec_imp_exists
      (U64.add_spec (x := state.completed_batches) (y := 1#u64) (by scalar_tac))
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, batches_call]
    refine ⟨rfl, rfl, rfl, by scalar_tac, ?_⟩
    exact ⟨mode, m, mode_call, by simpa using mode_value, m_call, m_value,
      by rw [m_value]; exact catalogue mode.val, factors_call, factors_value⟩

theorem step_successful (receipt : Receipt) (state next : State) (valid : CursorValid state)
    (stage : state.stage = .ModeFactors)
    (counter : state.completed_batches.val < 18446744073709551615)
    (called : step receipt state = ok (.Ok (), next)) : Advanced state next := by
  have correct := step_spec receipt state valid stage counter
  simpa only [called, spec_ok, StepMeaning] using correct

theorem step_refused (receipt : Receipt) (state next : State) (valid : CursorValid state)
    (stage : state.stage = .ModeFactors)
    (counter : state.completed_batches.val < 18446744073709551615)
    (refusal : ResidualTerminal) (called : step receipt state = ok (.Err refusal, next)) :
    next = state ∧ refusal = .ArithmeticCapacity .ModeFactors := by
  have correct := step_spec receipt state valid stage counter
  simpa only [called, spec_ok, StepMeaning] using correct

end ModeFactors

namespace Clocks

private def continuation (state : State)
    (returned : core.result.Result (Bool × Bool) ResidualTerminal) :
    Result (core.result.Result Unit ResidualTerminal × State) := do
  let flow ← core.result.Result.Insts.CoreOpsTry.branch returned
  match flow with
  | .Continue pair => do
    let defect ← Array.update state.chart.clock_defect_nonzero state.index pair.1
    let order ← Array.update state.chart.strict_recorded_order state.index pair.2
    let index ← state.index + 1#usize
    let (stage, index) ← if index = 2#usize then ok (ResidualStage.ModeFactors, 0#usize)
      else ok (ResidualStage.Clocks, index)
    let batches ← state.completed_batches + 1#u64
    ok (.Ok (), {state with
      stage := stage
      index := index
      completed_batches := batches
      chart := {state.chart with clock_defect_nonzero := defect, strict_recorded_order := order}})
  | .Break residual => do
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame ResidualTerminal) residual
    ok (error, state)

private theorem source_step (receipt : Receipt) (state : State) (stage : state.stage = .Clocks) :
    step receipt state = (do
      let returned ← clock receipt state.index
      continuation state returned) := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists
    (Usize.div_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists
    (Usize.rem_spec state.mode_phase (y := 2#usize) (by decide))
  simp only [step, mode_call, bind_tc_ok, phase_call, stage]
  apply congrArg (fun callback => clock receipt state.index >>= callback)
  funext returned
  cases returned with
  | Err _ => rfl
  | Ok pair => cases pair; rfl

def Frame (before after : State) : Prop :=
  after = {before with
    stage := after.stage
    index := after.index
    completed_batches := after.completed_batches
    chart := {before.chart with
      clock_defect_nonzero := after.chart.clock_defect_nonzero
      strict_recorded_order := after.chart.strict_recorded_order}}

structure Advanced (receipt : Receipt) (before after : State) : Prop where
  frame : Frame before after
  batches : after.completed_batches.val = before.completed_batches.val+1
  clock : ∃ defect order,
    free_surface.response.residual.clock receipt before.index = ok (.Ok (defect, order)) ∧
    after.chart.clock_defect_nonzero = before.chart.clock_defect_nonzero.set before.index defect ∧
    after.chart.strict_recorded_order = before.chart.strict_recorded_order.set before.index order
  index : after.index.val = if before.index.val+1 = 2 then 0 else before.index.val+1
  stage : after.stage = if before.index.val+1 = 2 then .ModeFactors else .Clocks

def StepMeaning (receipt : Receipt) (before : State)
    (returned : core.result.Result Unit ResidualTerminal × State) : Prop :=
  match returned.1 with
  | .Err refusal => returned.2 = before ∧ clock receipt before.index = ok (.Err refusal)
  | .Ok _ => Advanced receipt before returned.2

set_option backward.isDefEq.respectTransparency false in
/-- Exact continuation of an actual clock return. The call may return a source
refusal; no assumption about its booleans or arithmetic adequacy is made. -/
theorem of_clock_return (receipt : Receipt) (state : State)
    (stage : state.stage = .Clocks) (inside : state.index.val < 2)
    (counter : state.completed_batches.val < 18446744073709551615)
    (returned : core.result.Result (Bool × Bool) ResidualTerminal)
    (actual_clock_return : clock receipt state.index = ok returned) :
    step receipt state ⦃ result => StepMeaning receipt state result ⦄ := by
  rw [source_step receipt state stage, actual_clock_return, bind_tc_ok]
  cases returned with
  | Err refusal =>
    simp [continuation, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      StepMeaning, actual_clock_return]
  | Ok pair =>
    rcases pair with ⟨defect, order⟩
    obtain ⟨defects, defects_call, defects_value⟩ := spec_imp_exists
      (Array.update_spec state.chart.clock_defect_nonzero state.index defect (by simpa using inside))
    obtain ⟨orders, orders_call, orders_value⟩ := spec_imp_exists
      (Array.update_spec state.chart.strict_recorded_order state.index order (by simpa using inside))
    subst defects
    subst orders
    obtain ⟨index, index_call, index_value⟩ := spec_imp_exists
      (Usize.add_spec (x := state.index) (y := 1#usize) (by scalar_tac))
    obtain ⟨batches, batches_call, batches_value⟩ := spec_imp_exists
      (U64.add_spec (x := state.completed_batches) (y := 1#u64) (by scalar_tac))
    have index_eq : index.val = state.index.val+1 := by scalar_tac
    have batches_eq : batches.val = state.completed_batches.val+1 := by scalar_tac
    simp only [continuation, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      defects_call, orders_call, index_call]
    by_cases final : index = 2#usize
    · have last : state.index.val+1 = 2 := by scalar_tac
      simp only [if_pos final, bind_tc_ok, batches_call]
      exact ⟨rfl, batches_eq, ⟨defect, order, actual_clock_return, rfl, rfl⟩,
        by simp [last], by simp [last]⟩
    · have more : state.index.val+1 ≠ 2 := by scalar_tac
      simp only [if_neg final, bind_tc_ok, batches_call]
      exact ⟨rfl, batches_eq, ⟨defect, order, actual_clock_return, rfl, rfl⟩,
        by simpa [more] using index_eq, by simp [more]⟩

/-- Conditional total WP only: proving this actual clock call returns remains
the emitted clock/triple-evaluation totality obligation, not an owner premise. -/
theorem step_spec (receipt : Receipt) (state : State)
    (stage : state.stage = .Clocks) (inside : state.index.val < 2)
    (counter : state.completed_batches.val < 18446744073709551615)
    (actual_clock_total : clock receipt state.index ⦃ _ => True ⦄) :
    step receipt state ⦃ returned => StepMeaning receipt state returned ⦄ := by
  obtain ⟨returned, actual_return, _⟩ := spec_imp_exists actual_clock_total
  exact of_clock_return receipt state stage inside counter returned actual_return

/-- An executed successful step supplies its own actual clock return. -/
theorem step_successful (receipt : Receipt) (state next : State)
    (stage : state.stage = .Clocks) (inside : state.index.val < 2)
    (counter : state.completed_batches.val < 18446744073709551615)
    (called : step receipt state = ok (.Ok (), next)) : Advanced receipt state next := by
  have original := called
  rw [source_step receipt state stage] at called
  obtain ⟨returned, actual_return, _⟩ := bind_success called
  have correct := of_clock_return receipt state stage inside counter returned actual_return
  simpa only [original, spec_ok, StepMeaning] using correct

theorem step_refused (receipt : Receipt) (state next : State)
    (stage : state.stage = .Clocks) (inside : state.index.val < 2)
    (counter : state.completed_batches.val < 18446744073709551615)
    (refusal : ResidualTerminal) (called : step receipt state = ok (.Err refusal, next)) :
    next = state ∧ clock receipt state.index = ok (.Err refusal) := by
  have original := called
  rw [source_step receipt state stage] at called
  obtain ⟨returned, actual_return, _⟩ := bind_success called
  have correct := of_clock_return receipt state stage inside counter returned actual_return
  simpa only [original, spec_ok, StepMeaning] using correct

theorem original_words_preserved (before after : State) (framed : Frame before after) :
    after.chart.start_bits = before.chart.start_bits ∧
    after.chart.duration_bits = before.chart.duration_bits ∧
    after.chart.stage_time_bits = before.chart.stage_time_bits ∧
    after.chart.active_stages = before.chart.active_stages ∧
    after.workspace = before.workspace ∧ after.mode_phase = before.mode_phase := by
  rw [framed]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Clocks

end
end Navier.FreeSurfaceResponseResidualSource.PreparationStages
