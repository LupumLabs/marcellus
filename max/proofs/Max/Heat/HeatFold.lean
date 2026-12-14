import Max.Generated.HeatEnclosureSource.Funs
import Max.Heat.EnclosureSumExport
import Max.Arithmetic.Accumulator

/-! Successful heat subtotal folds sum the actual endpoint words, in order. -/

namespace Max.HeatFold

open Aeneas Aeneas.Std Result WP ControlFlow Max.CompactBinary64 Max.RootOrder
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open Max.EnclosureArithmetic (Contains unitsValue)
open Max.HeatWord
open scoped max.binary64

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

abbrev Allocation := Usize → Bool
abbrev Represents (exact : Int) (state : sum.ExactSum) :=
  Max.Accumulator.Represents exact state.asAccumulator

abbrev HeatResult (α : Type) := core.result.Result α heat.HeatCertificateError

def statusAt (face : Option Usize) : Max.Accumulator.NativeResult → HeatResult Unit
  | .Ok () => .Ok ()
  | .Err .Allocation => .Err .Allocation
  | .Err _ => .Err (.EnclosureRange face)

theorem add_term_execution (available : Allocation) (state : sum.ExactSum) {exact : Int}
    (valid : Represents exact state) (word : U64) (face : Option Usize) :
    ∃ status next, add_term available state word face = ok (status, next) ∧
      (status = .Ok () → Represents (exact + valueUnits word) next) := by
  let index := face.getD (0#usize)
  obtain ⟨status, next, ran, report⟩ :=
    Max.Accumulator.add_for_total_execution (available index) state.asAccumulator valid word index
  refine ⟨statusAt face status, MaxRescanSource.sum.ExactSum.ofAccumulator next, ?_, ?_⟩
  · cases face <;> dsimp only [index, Option.getD] at ran
    all_goals cases status with
    | Ok units => cases units; simp [add_term, sum.ExactSum.add_for_total,
        MaxRescanSource.sum.ExactSum.add_for_total, statusAt, ran, lift]
    | Err error => cases error <;> simp [add_term, sum.ExactSum.add_for_total,
        MaxRescanSource.sum.ExactSum.add_for_total, statusAt, ran, lift,
        MaxRescanSource.error.Error.ofAccumulator]
  · intro accepted
    have good : status = .Ok () := by
      cases status with
      | Ok units => cases units; rfl
      | Err error => cases error <;> cases accepted
    change Max.Accumulator.Represents _ (MaxRescanSource.sum.ExactSum.ofAccumulator next).asAccumulator
    rw [MaxRescanSource.sum.ExactSum.accumulator_roundtrip]
    exact report.success valid good

theorem default_represents :
    Represents 0 (MaxRescanSource.sum.Representation.Compact 0#u64 0#u64) := by
  exact Max.Accumulator.default_execution.2

theorem successor {index : Usize} {count : Nat} (bound : index.val < count)
    (size : count ≤ Usize.max) :
    ∃ next : Usize, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  apply WP.spec_imp_exists
  apply Usize.add_spec
  change index.val + 1 ≤ Usize.max
  omega

theorem sum_export {state : sum.ExactSum} {exact : Int} {bounds : Bounds}
    (valid : Represents exact state) (accepted : exact_sum_bounds state = ok (some bounds)) :
    Contains bounds (unitsValue exact) := by
  exact Max.EnclosureArithmetic.exact_sum_bounds_sound valid accepted

theorem units_add (left right : Int) :
    unitsValue (left + right) = unitsValue left + unitsValue right := by
  simp [unitsValue, add_div]

private theorem units_list_sum (words : List U64) :
    unitsValue (words.map valueUnits).sum = (words.map wordValue).sum := by
  induction words with
  | nil => simp [unitsValue]
  | cons word words ih =>
      simp only [List.map_cons, List.sum_cons, units_add, ih]
      rfl

private theorem add_bounds_loop_sound (available : Allocation) (words : Slice U64)
    (face : Option Usize) (state : sum.ExactSum) (index : Usize) {exact : Int} {bounds : Bounds}
    (valid : Represents exact state)
    (accepted : add_bounds_if_finite_loop available words face state index = ok (.Ok (some bounds))) :
    Contains bounds (unitsValue (exact + ((words.val.drop index.val).map valueUnits).sum)) := by
  rw [add_bounds_if_finite_loop] at accepted
  rw [loop.eq_1] at accepted
  by_cases within : index.val < words.length
  · have condition : index < Slice.len words := (UScalar.lt_equiv _ _).mpr within
    obtain ⟨word, read, same⟩ := spec_imp_exists (Slice.index_usize_spec words index within)
    obtain ⟨status, next, ran, nextExact⟩ := add_term_execution available state valid word face
    obtain ⟨nextIndex, step, nextVal⟩ := successor within words.length_ineq
    cases status with
    | Err error =>
      simp [add_bounds_if_finite_loop.body, condition, read, ran, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame, bind_tc_ok] at accepted
    | Ok units =>
      cases units
      have rest : add_bounds_if_finite_loop available words face next nextIndex = ok (.Ok (some bounds)) := by
        simpa [add_bounds_if_finite_loop, add_bounds_if_finite_loop.body, condition, read, ran, step,
          core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using accepted
      have hl : index.val < words.val.length := within
      have sound := add_bounds_loop_sound available words face next nextIndex (nextExact rfl) rest
      simpa only [nextVal, List.drop_eq_getElem_cons hl, List.map_cons, List.sum_cons, ← same,
        add_assoc] using sound
  · have condition : ¬ index < Slice.len words := by
      simpa only [UScalar.lt_equiv, Slice.len_val] using within
    have exported : exact_sum_bounds state = ok (some bounds) := by
      cases h : exact_sum_bounds state <;>
        simp_all [add_bounds_if_finite_loop.body, bind_tc_ok]
    have done : words.val.drop index.val = [] :=
      List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt within)
    simpa [done] using sum_export valid exported
termination_by words.length - index.val
decreasing_by omega

/-- A successful finite export of an ordered list contains its exact real sum. -/
theorem add_bounds_if_finite_sound {available : Allocation} {words : Slice U64}
    {face : Option Usize} {bounds : Bounds}
    (accepted : add_bounds_if_finite available words face = ok (.Ok (some bounds))) :
    Contains bounds (words.val.map wordValue).sum := by
  simp only [add_bounds_if_finite, sum.ExactSum.Insts.CoreDefaultDefault.default, bind_tc_ok] at accepted
  simpa [units_list_sum] using add_bounds_loop_sound available words face _ 0#usize
    default_represents accepted

theorem add_bounds_sound {available : Allocation} {words : Slice U64}
    {face : Option Usize} {bounds : Bounds}
    (accepted : add_bounds available words face = ok (.Ok bounds)) :
    Contains bounds (words.val.map wordValue).sum := by
  rw [add_bounds] at accepted
  cases step : add_bounds_if_finite available words face with
  | fail | div => simp [step] at accepted
  | ok answer =>
    cases answer with
    | Err error => simp [step, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame] at accepted
    | Ok value =>
      cases value with
      | none => simp [step, core.result.Result.Insts.CoreOpsTry.branch,
          MaxHeatEnclosureSource.core.option.Option.ok_or] at accepted
      | some proposed =>
        have same : proposed = bounds := by
          simpa [step, core.result.Result.Insts.CoreOpsTry.branch,
            MaxHeatEnclosureSource.core.option.Option.ok_or] using accepted
        subst proposed
        exact add_bounds_if_finite_sound step

theorem upper_sum_sound {available : Allocation} {words : Slice U64} {word : U64}
    (accepted : upper_sum available words = ok (.Ok word)) :
    UpperCandidate word (words.val.map wordValue).sum := by
  rw [upper_sum] at accepted
  cases step : add_bounds_if_finite available words none with
  | fail | div => simp [step] at accepted
  | ok answer =>
    cases answer with
    | Err error => simp [step, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame] at accepted
    | Ok value =>
      cases value with
      | none =>
        exact Or.inl (by simpa [step, core.result.Result.Insts.CoreOpsTry.branch,
          MaxHeatEnclosureSource.core.f64.U64.INFINITY, eq_comm] using accepted)
      | some bounds =>
        have same : bounds.upper = word := by
          simpa [step, core.result.Result.Insts.CoreOpsTry.branch] using accepted
        subst word
        have bound := add_bounds_if_finite_sound step
        exact Or.inr ⟨bound.upperFinite, bound.le_upper⟩

end Max.HeatFold
