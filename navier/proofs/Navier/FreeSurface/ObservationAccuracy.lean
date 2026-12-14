import Navier.FreeSurface.Observation
import Navier.FreeSurface.ObservationShutter
import Navier.FreeSurface.ObservationStateRadius

/-! The numerical meaning of a successful emitted accuracy decision. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceObservationSource

namespace Navier.FreeSurface.ObservationAccuracy

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

abbrev History := free_surface.observation.History
abbrev Request := free_surface.observation.Request
abbrev Data := free_surface.observation.AccuracyData

def Null (request : Request) : Prop :=
  request.footprint = .WholePeriod ∨ request.observable = .SlopeY

structure NumericCore (history : History) (request : Request) (initial mismatch : Std.U32)
    (jumps : Std.U128) (physical state : Std.U64) (data : Data) : Prop where
  state_present : data.state_q32 = some state
  root : initial.val ^ 2 * 2 ^ 17 + history.accumulation.residual_q80.val ≤
    request.premises.residual_root_q32.val ^ 2 * 2 ^ 17
  state_exact : state.val = request.premises.residual_root_q32.val +
    ObservationArithmetic.ceilQuotient (history.accumulation.kinematic_q64.val + jumps.val) (2 ^ 32) + mismatch.val
  covered : data.covered_q32.val = 2 * ObservationArithmetic.ceilQuotient
    (state.val * history.shutter.covered.val) history.shutter.original.val
  missing : data.missing_q32.val = 2 * ObservationArithmetic.ceilQuotient
    ((history.accumulation.height_q32.val + state.val) *
      (history.shutter.original.val - history.shutter.covered.val)) history.shutter.original.val
  physical : data.physical_q32 = physical
  total : data.total_q32.val = data.covered_q32.val + data.missing_q32.val + data.physical_q32.val

private theorem bind_success {α β : Type} (call : Result α) (next : α → Result β)
    {returned : β} (actual : call >>= next = ok returned) :
    ∃ input, call = ok input ∧ next input = ok returned := by
  cases call <;> simp_all [bind_tc_ok, bind_tc_fail, bind_tc_div]

local macro "unpack_checked " input:ident called:ident rest:ident " from " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $rest⟩ := bind_success _ _ saved
     clear saved
     have has_value : ∃ value, reply = core.result.Result.Ok value := by
       cases reply with
       | Ok value => exact ⟨value, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $rest:ident
     obtain ⟨$input, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $rest:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $rest:ident))

private theorem two_value : (2#u128).val = 2 := rfl

private theorem subtract_success (x y z : Std.U64) (actual : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have spec := UScalar.sub_equiv x y
  rw [actual] at spec
  exact ⟨spec.1, by omega⟩

local macro "finish_numeric " actual:ident " denominator " positive:ident : tactic =>
  `(tactic|
    (unpack_checked state stateCall rest from $actual
     have stateNumeric := ObservationStateRadius.state_radius_success _ _ _ _ _ _ stateCall
     unpack_checked coveredNumerator coveredNumeratorCall rest from rest
     unpack_checked coveredRound coveredRoundCall rest from rest
     unpack_checked covered coveredCall rest from rest
     unpack_checked missingState missingStateCall rest from rest
     obtain ⟨missingMass, missingMassCall, rest⟩ := bind_success _ _ rest
     have massv := subtract_success _ _ _ missingMassCall
     unpack_checked missingNumerator missingNumeratorCall rest from rest
     unpack_checked missingRound missingRoundCall rest from rest
     unpack_checked missing missingCall rest from rest
     unpack_checked components componentsCall rest from rest
     unpack_checked total totalCall rest from rest
     unpack_checked stateNarrow stateNarrowCall rest from rest
     unpack_checked coveredNarrow coveredNarrowCall rest from rest
     unpack_checked missingNarrow missingNarrowCall rest from rest
     unpack_checked totalNarrow totalNarrowCall rest from rest
     have cnv := ObservationArithmetic.multiply_success _ _ _ coveredNumeratorCall
     have crv := ObservationArithmetic.ceil_div_value _ _ _ (by simpa only [ObservationArithmetic.cast64_128] using $positive) coveredRoundCall
     have cv := ObservationArithmetic.multiply_success _ _ _ coveredCall
     have msv := ObservationArithmetic.add_success _ _ _ missingStateCall
     have mnv := ObservationArithmetic.multiply_success _ _ _ missingNumeratorCall
     have mrv := ObservationArithmetic.ceil_div_value _ _ _ (by simpa only [ObservationArithmetic.cast64_128] using $positive) missingRoundCall
     have mv := ObservationArithmetic.multiply_success _ _ _ missingCall
     have componentv := ObservationArithmetic.add_success _ _ _ componentsCall
     have tv := ObservationArithmetic.add_success _ _ _ totalCall
     have snv := ObservationArithmetic.narrow_success _ _ stateNarrowCall
     have cnarrowv := ObservationArithmetic.narrow_success _ _ coveredNarrowCall
     have mnarrowv := ObservationArithmetic.narrow_success _ _ missingNarrowCall
     have tnv := ObservationArithmetic.narrow_success _ _ totalNarrowCall
     cases rest
     refine ⟨stateNarrow, ?_⟩
     constructor
     · rfl
     · exact stateNumeric.root_bound
     · exact snv.trans stateNumeric.state_exact
     · simpa only [cv, crv, cnv, snv, ObservationArithmetic.cast64_128, two_value, Nat.mul_comm] using cnarrowv
     · simpa only [mv, mrv, mnv, msv, snv, ObservationArithmetic.cast64_128, massv.2, two_value, Nat.mul_comm] using mnarrowv
     · rfl
     · simpa only [tv, componentv, cnarrowv, mnarrowv, ObservationArithmetic.cast64_128] using tnv))

theorem nonnull_success (history : History) (request : Request) (data : Data)
    (nonnull : ¬Null request) (positive : 0 < history.shutter.original.val)
    (actual : free_surface.observation.History.accuracy_data history request = ok (.Ok data)) :
    history.completed = history.shutter.length ∧
    ∃ (initial mismatch physical : Std.U32) (jumps : Std.U128),
      request.premises.physical_discrepancy_q32 = some physical ∧
      request.premises.load_mismatch_q32 = some mismatch ∧
      ((request.premises.initial = some (.BeforeFirstEvent initial) ∧ jumps = history.accumulation.jump_q64) ∨
       (request.premises.initial = some (.AfterFirstEvent initial) ∧
        history.accumulation.first_jump_q64.val ≤ history.accumulation.jump_q64.val ∧
        jumps.val = history.accumulation.jump_q64.val - history.accumulation.first_jump_q64.val)) ∧
      ∃ state, NumericCore history request initial mismatch jumps (core.convert.num.FromU64U32.from physical) state data := by
  simp only [free_surface.observation.History.accuracy_data] at actual
  split at actual
  · cases actual
  · have completed : history.completed = history.shutter.length := by scalar_tac
    refine ⟨completed, ?_⟩
    cases hp : request.premises.physical_discrepancy_q32 with
    | none => simp only [hp] at actual; cases actual
    | some physical =>
      cases hf : request.footprint
      all_goals try exact False.elim (nonnull (Or.inl hf))
      all_goals cases ho : request.observable
      all_goals try exact False.elim (nonnull (Or.inr ho))
      all_goals simp only [hp, hf, ho, lift, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] at actual
      all_goals
        unpack_checked selected selectedCall rest from actual
        rcases selected with ⟨initial, jumps⟩
        have selection := ObservationStateRadius.selected_initial_success history request.premises.initial initial jumps selectedCall
        cases hm : request.premises.load_mismatch_q32 with
        | none => simp only [hm] at rest; cases rest
        | some mismatch =>
          simp only [hm] at rest
          refine ⟨initial, mismatch, physical, jumps, rfl, rfl, selection, ?_⟩
          finish_numeric rest denominator positive

theorem null_success (history : History) (request : Request) (data : Data)
    (null : Null request)
    (actual : free_surface.observation.History.accuracy_data history request = ok (.Ok data)) :
    history.completed = history.shutter.length ∧ ∃ physical : Std.U32,
      request.premises.physical_discrepancy_q32 = some physical ∧
      data.state_q32 = none ∧ data.covered_q32 = 0#u64 ∧ data.missing_q32 = 0#u64 ∧
      data.physical_q32 = core.convert.num.FromU64U32.from physical ∧
      data.total_q32 = data.physical_q32 := by
  simp only [free_surface.observation.History.accuracy_data] at actual
  split at actual
  · cases actual
  · have completed : history.completed = history.shutter.length := by scalar_tac
    refine ⟨completed, ?_⟩
    cases hp : request.premises.physical_discrepancy_q32 with
    | none => simp only [hp] at actual; cases actual
    | some physical =>
      cases hf : request.footprint <;> cases ho : request.observable
      all_goals try { simp only [Null, hf, ho, or_self, reduceCtorEq] at null }
      all_goals simp only [hp, hf, ho, lift, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] at actual
      all_goals cases actual
      all_goals exact ⟨physical, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pass_success (history : History) (request : Request)
    (reading : free_surface.observation.Reading)
    (actual : free_surface.observation.History.accuracy history request = ok (.Pass reading)) :
    ∃ data, free_surface.observation.History.accuracy_data history request = ok (.Ok data) ∧
      reading = ⟨history, request, data⟩ ∧ data.total_q32.val < request.tolerance_q32.val := by
  unfold free_surface.observation.History.accuracy at actual
  obtain ⟨reply, computed, rest⟩ := bind_success _ _ actual
  cases reply with
  | Err error => cases rest
  | Ok data =>
    change (if data.total_q32 < request.tolerance_q32
      then ok (free_surface.observation.Accuracy.Pass ⟨history, request, data⟩)
      else ok (free_surface.observation.Accuracy.Inconclusive ⟨history, request, data⟩)) =
        ok (free_surface.observation.Accuracy.Pass reading) at rest
    by_cases within : data.total_q32 < request.tolerance_q32
    · rw [if_pos within] at rest
      cases rest
      exact ⟨data, computed, rfl, by scalar_tac⟩
    · rw [if_neg within] at rest
      cases rest

theorem inconclusive_success (history : History) (request : Request)
    (reading : free_surface.observation.Reading)
    (actual : free_surface.observation.History.accuracy history request = ok (.Inconclusive reading)) :
    ∃ data, free_surface.observation.History.accuracy_data history request = ok (.Ok data) ∧
      reading = ⟨history, request, data⟩ ∧ request.tolerance_q32.val ≤ data.total_q32.val := by
  unfold free_surface.observation.History.accuracy at actual
  obtain ⟨reply, computed, rest⟩ := bind_success _ _ actual
  cases reply with
  | Err error => cases rest
  | Ok data =>
    change (if data.total_q32 < request.tolerance_q32
      then ok (free_surface.observation.Accuracy.Pass ⟨history, request, data⟩)
      else ok (free_surface.observation.Accuracy.Inconclusive ⟨history, request, data⟩)) =
        ok (free_surface.observation.Accuracy.Inconclusive reading) at rest
    by_cases within : data.total_q32 < request.tolerance_q32
    · rw [if_pos within] at rest
      cases rest
    · rw [if_neg within] at rest
      cases rest
      exact ⟨data, computed, rfl, by scalar_tac⟩

theorem state_projection (reading : free_surface.observation.Reading) :
    free_surface.observation.Reading.state_error_q32 reading = ok reading.data.state_q32 := rfl

theorem component_projections (reading : free_surface.observation.Reading) :
    free_surface.observation.Reading.covered_error_q32 reading = ok reading.data.covered_q32 ∧
    free_surface.observation.Reading.missing_error_q32 reading = ok reading.data.missing_q32 ∧
    free_surface.observation.Reading.physical_error_q32 reading = ok reading.data.physical_q32 ∧
    free_surface.observation.Reading.accuracy_radius_q32 reading = ok reading.data.total_q32 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every public reading projection denotes the same owned receipt fold and
accuracy data used by the source correspondence theorem. -/
structure ReadingProjections (reading : free_surface.observation.Reading) : Prop where
  history : free_surface.observation.Reading.impl.history reading = ok reading.history
  request : free_surface.observation.Reading.impl.request reading = ok reading.request
  phases : free_surface.observation.Reading.phase_numerators reading = ok
    (Array.make 2#usize [
      ⟨reading.history.accumulation.phase0.negative, reading.history.accumulation.phase0.magnitude⟩,
      ⟨reading.history.accumulation.phase1.negative, reading.history.accumulation.phase1.magnitude⟩])
  forcing : free_surface.observation.Reading.source_forcing_squared_q80 reading =
    ok reading.history.accumulation.forcing_q80
  residual : free_surface.observation.Reading.source_residual_squared_q80 reading =
    ok reading.history.accumulation.residual_q80
  state : free_surface.observation.Reading.state_error_q32 reading = ok reading.data.state_q32
  covered : free_surface.observation.Reading.covered_error_q32 reading = ok reading.data.covered_q32
  missing : free_surface.observation.Reading.missing_error_q32 reading = ok reading.data.missing_q32
  physical : free_surface.observation.Reading.physical_error_q32 reading = ok reading.data.physical_q32
  total : free_surface.observation.Reading.accuracy_radius_q32 reading = ok reading.data.total_q32

theorem reading_projections (reading : free_surface.observation.Reading) : ReadingProjections reading :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Navier.FreeSurface.ObservationAccuracy
