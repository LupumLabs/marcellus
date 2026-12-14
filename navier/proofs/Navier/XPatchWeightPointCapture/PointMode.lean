import Navier.XPatchWeightPointCapture.Funs
import Navier.Grid3.XPatchPointWeights

/-! Exact source effects of a point mode on success and each debit refusal. -/

open Aeneas Aeneas.Std Result WP NavierXPatchWeightPointCapture

namespace Navier.XPatchWeightPointCapture.PointMode

open cartesian.stokes3 (Stokes3Budget Stokes3Error)
open cartesian.stokes3.stress.patch (RationalTurn3)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (WeightWork point_mode)
open Navier.Grid3.XPatchPressure

set_option autoImplicit false

theorem turn_exact (plane : RationalTurn3) :
    ∃ ratio : Ratio, cartesian.stokes3.stress.patch.geometry.Ratio.turn plane = ok ratio ∧
      ratio.n.val = plane.numerator.val ∧ ratio.d.val = plane.denominator.val := by
  refine ⟨⟨core.convert.num.FromU128U32.from plane.numerator,
    core.convert.num.FromU128U32.from plane.denominator⟩, rfl, ?_, ?_⟩
  · exact core.convert.num.FromU128U32.from_val_eq _
  · exact core.convert.num.FromU128U32.from_val_eq _

theorem first_refusal (relative : Ratio) (mode : Usize) (work : WeightWork)
    (error : Stokes3Error) (after : Stokes3Budget)
    (charged : cartesian.stokes3.Stokes3Budget.charge work.budget 1#usize = ok (.Err error,after)) :
    point_mode relative mode work = ok (.Err (.Stokes error), {work with budget := after},
      fun restored => {work with budget := restored.budget}) := by
  unfold point_mode
  rw [charged, bind_tc_ok]
  rfl

theorem second_refusal (relative : Ratio) (mode : Usize) (work : WeightWork)
    (error : Stokes3Error) (middle after : Stokes3Budget)
    (first : cartesian.stokes3.Stokes3Budget.charge work.budget 1#usize = ok (.Ok (),middle))
    (second : cartesian.stokes3.Stokes3Budget.charge middle 1#usize = ok (.Err error,after))
    (modeCounterFits : work.modes.val + 1 ≤ U64.max) :
    ∃ updated : WeightWork,
      point_mode relative mode work = ok (.Err (.Stokes error), updated,
        fun restored => {work with budget := restored.budget}) ∧
      updated.budget = after ∧ updated.modes.val = work.modes.val + 1 ∧ updated.calls = work.calls := by
  obtain ⟨modes, incremented, modeValue⟩ := spec_imp_exists
    (U64.add_spec (x := work.modes) (y := 1#u64) modeCounterFits)
  refine ⟨{work with budget := after, modes := modes}, ?_, rfl, modeValue, rfl⟩
  simp! only [point_mode, first, second, incremented, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error.from]

theorem mode_success (turn relative : Ratio) (count index mode : Usize) (work : WeightWork)
    (middle after : Stokes3Budget)
    (reduced : turn.n.val < turn.d.val) (bounded : turn.d.val ≤ 2 ^ 64)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2 ^ 53) (inside : index.val < count.val)
    (relativeCall : cartesian.stokes3.stress.patch.geometry.Ratio.relative turn index count 1#u8 =
      ok (.Ok relative))
    (first : cartesian.stokes3.Stokes3Budget.charge work.budget 1#usize = ok (.Ok (),middle))
    (second : cartesian.stokes3.Stokes3Budget.charge middle 1#usize = ok (.Ok (),after))
    (modeCounterFits : work.modes.val + 1 ≤ U64.max) (callCounterFits : work.calls.val + 1 ≤ U64.max) :
    ∃ cosine updated, point_mode relative mode work = ok (.Ok cosine, updated,
        fun restored => {work with budget := restored.budget}) ∧
      updated.budget = after ∧ updated.modes.val = work.modes.val + 1 ∧
      updated.calls.val = work.calls.val + 1 ∧
      let target := Real.cos (angle count.val mode.val ((turn.n.val : ℝ) / turn.d.val)
        ⟨index.val,inside⟩)
      (cosine.lower.val : ℝ) / 2 ^ 48 ≤ target ∧ target ≤ (cosine.upper.val : ℝ) / 2 ^ 48 := by
  obtain ⟨rotated, modeCall, cosine, sine, trigCall, enclosed⟩ :=
    Navier.Grid3.XPatchPointWeights.cosine_of_relative turn relative count index mode reduced bounded
      countMin countCap inside relativeCall
  obtain ⟨modes, modesCall, modesValue⟩ := spec_imp_exists
    (U64.add_spec (x := work.modes) (y := 1#u64) modeCounterFits)
  obtain ⟨calls, callsCall, callsValue⟩ := spec_imp_exists
    (U64.add_spec (x := work.calls) (y := 1#u64) callCounterFits)
  refine ⟨cosine, ⟨after,modes,calls⟩, ?_, rfl, modesValue, callsValue, enclosed⟩
  have read : Array.index_usize (Array.make 2#usize [cosine,sine]) 0#usize = ok cosine := rfl
  simp! only [point_mode, first, second, modesCall, callsCall, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, modeCall, trigCall, read]

end Navier.XPatchWeightPointCapture.PointMode

/-- info: 'Navier.XPatchWeightPointCapture.PointMode.first_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchWeightPointCapture.PointMode.first_refusal

/-- info: 'Navier.XPatchWeightPointCapture.PointMode.second_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchWeightPointCapture.PointMode.second_refusal

/-- info: 'Navier.XPatchWeightPointCapture.PointMode.mode_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchWeightPointCapture.PointMode.mode_success
