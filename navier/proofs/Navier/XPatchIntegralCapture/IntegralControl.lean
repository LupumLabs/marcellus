import Navier.XPatchIntegralCapture.Funs
import Navier.Grid3.XPatchIntegralWeights
import Navier.XPatchWeightPointCapture.PointCharge

/-! Source loop bounds, divisibility, and one observation per reached debit. -/

open Aeneas Aeneas.Std Result ControlFlow WP NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.IntegralControl

open cartesian.stokes3 (Stokes3Budget Stokes3Error)
open cartesian.stokes3.stress.patch (TurnSpan3)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (integral_loop)
open Navier.XPatchWeightPointCapture.PointCharge (Covers)
open Navier.Grid3.MomentumStep (DebitOutcome debit_actual)
open Navier.PeriodicPatchTractionSource

set_option autoImplicit false

def band (count : Usize) : ℕ := (count.val - 1) / 2

theorem band_words (count : Usize) (positive : 0 < count.val) :
    ∃ less limit : Usize, count - 1#usize = ok less ∧ less / 2#usize = ok limit ∧ limit.val = band count := by
  obtain ⟨less, sub, subValue,_⟩ := spec_imp_exists
    (Usize.sub_spec (x := count) (y := 1#usize) (by change 1 ≤ count.val; omega))
  obtain ⟨limit, div, divValue⟩ := spec_imp_exists (Usize.div_spec less (y := 2#usize) (by decide))
  exact ⟨less,limit,sub,div,by rw [divValue,subValue]; rfl⟩

def wholePeriod (span : TurnSpan3) (m : ℕ) : Prop := m * span.numerator.val % span.denominator.val = 0

instance (span : TurnSpan3) (m : ℕ) : Decidable (wholePeriod span m) := by unfold wholePeriod; infer_instance

theorem period_words (span : TurnSpan3) (m : Usize) (small : m.val ≤ 2 ^ 52) :
    ∃ product whole,
      UScalar.cast .U128 m * core.convert.num.FromU128U32.from span.numerator = ok product ∧
      core.num.U128.is_multiple_of product (core.convert.num.FromU128U32.from span.denominator) = ok whole ∧
      (whole = true ↔ wholePeriod span m.val) := by
  obtain ⟨whole,checked,meaning⟩ := Navier.Grid3.XPatchIntegralWeights.whole_period_returns
    m span.numerator span.denominator small
  obtain ⟨product,multiplied,tested⟩ := SharedArithmetic.bind_success _ _ _ checked
  exact ⟨product,whole,multiplied,tested,meaning⟩

def Credit (before : Stokes3Budget) (amount : Usize)
    (result : core.result.Result Unit Stokes3Error) (after : Stokes3Budget) : Prop :=
  match result with
  | .Ok _ => after.remaining.val + amount.val = before.remaining.val
  | .Err _ => after.remaining = before.remaining

/-- Each call consumes one replay observation. Its allowance decreases by
    the original requested amount exactly on ordinary success. -/
structure Debit (before : Stokes3Budget) (amount : Usize)
    (result : core.result.Result Unit Stokes3Error) (after : Stokes3Budget) : Prop where
  actual : Stokes3Budget.charge before amount = ok (result,after)
  observation : after.observations = before.observations.map (List.drop 1)
  remaining : Credit before amount result after

private def status : core.result.Result Unit NavierMomentumStepSource.cartesian.stokes3.work.DebitError →
    core.result.Result Unit Stokes3Error
  | .Ok () => .Ok ()
  | .Err .Work => .Err .Work
  | .Err .Cancelled => .Err .Cancelled

private theorem remaining_of_debit (budget : Stokes3Budget) (amount : Usize) (observed : Bool)
    (result : core.result.Result Unit NavierMomentumStepSource.cartesian.stokes3.work.DebitError)
    (remaining : U64) (outcome : DebitOutcome budget.remaining amount observed (result,remaining)) :
    match status result with
    | .Ok _ => remaining.val + amount.val = budget.remaining.val
    | .Err _ => remaining = budget.remaining := by
  cases result with
  | Ok value => exact outcome.2.2
  | Err reason => cases reason with
    | Work => exact outcome.2.2
    | Cancelled => exact outcome.2

theorem debit_returns (budget : Stokes3Budget) (amount : Usize) (covered : Covers budget 1) :
    ∃ result after, Debit budget amount result after := by
  cases trace : budget.observations with
  | none =>
    obtain ⟨⟨result,remaining⟩, called, outcome⟩ := debit_actual budget.remaining amount false
    refine ⟨status result, ⟨remaining,none⟩, ?_, by simp [trace], remaining_of_debit _ _ _ _ _ outcome⟩
    unfold Stokes3Budget.charge NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge
    rw [trace]
    change (do
      let (r,new) ← NavierMomentumStepSource.cartesian.stokes3.work.debit budget.remaining amount false
      ok (status r, (⟨new,none⟩ : Stokes3Budget))) = _
    rw [called, bind_tc_ok]
  | some observations =>
    cases observations with
    | nil => have := covered [] trace; simp at this
    | cons observed rest =>
      obtain ⟨⟨result,remaining⟩, called, outcome⟩ := debit_actual budget.remaining amount observed
      refine ⟨status result, ⟨remaining,some rest⟩, ?_, by simp [trace],
        remaining_of_debit _ _ _ _ _ outcome⟩
      unfold Stokes3Budget.charge NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge
      rw [trace]
      change (do
        let (r,new) ← NavierMomentumStepSource.cartesian.stokes3.work.debit budget.remaining amount observed
        ok (status r, (⟨new,some rest⟩ : Stokes3Budget))) = _
      rw [called, bind_tc_ok]

theorem observe_again {initial current after : Stokes3Budget} {amount : Usize}
    {result : core.result.Result Unit Stokes3Error} {used : ℕ}
    (prior : current.observations = initial.observations.map (List.drop used))
    (charged : Debit current amount result after) :
    after.observations = initial.observations.map (List.drop (used+1)) := by
  rw [charged.observation, prior, Option.map_map]
  congr 1
  funext flags
  exact List.drop_drop

theorem first_refused (scale numerator denominator lower upper : I128) (span : TurnSpan3)
    (beginRelative endRelative : Ratio) (count m : Usize) (modes calls : U64)
    (before after : Stokes3Budget) (error : Stokes3Error)
    (positive : 0 < count.val) (active : m.val ≤ band count)
    (debited : Debit before 1#usize (.Err error) after) :
    integral_loop.body scale count span numerator denominator beginRelative endRelative before modes calls lower upper m =
      ok (done (.Err (.Stokes error),after,modes,calls)) := by
  obtain ⟨less,limit,sub,div,value⟩ := band_words count positive
  have inBand : m ≤ limit := (UScalar.le_equiv _ _).2 (value.symm ▸ active)
  simp! only [integral_loop.body, sub, div, bind_tc_ok, if_pos inBand, debited.actual,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error.from]

theorem second_refused (scale numerator denominator lower upper : I128) (span : TurnSpan3)
    (beginRelative endRelative : Ratio) (count m : Usize) (modes calls : U64)
    (before middle after : Stokes3Budget) (error : Stokes3Error)
    (positive : 0 < count.val) (active : m.val ≤ band count) (small : m.val ≤ 2 ^ 52)
    (nonwhole : ¬wholePeriod span m.val) (modesFit : modes.val + 1 ≤ U64.max)
    (first : Debit before 1#usize (.Ok ()) middle) (second : Debit middle 2#usize (.Err error) after) :
    ∃ nextModes : U64,
      integral_loop.body scale count span numerator denominator beginRelative endRelative before modes calls lower upper m =
        ok (done (.Err (.Stokes error),after,nextModes,calls)) ∧ nextModes.val = modes.val + 1 := by
  obtain ⟨less,limit,sub,div,value⟩ := band_words count positive
  have inBand : m ≤ limit := (UScalar.le_equiv _ _).2 (value.symm ▸ active)
  obtain ⟨product,flag,multiplied,tested,meaning⟩ := period_words span m small
  have go : flag = false := Bool.eq_false_iff.mpr (fun eq => nonwhole (meaning.mp eq))
  rw [go] at tested
  obtain ⟨nextModes,advance,value⟩ := spec_imp_exists
    (U64.add_spec (x := modes) (y := 1#u64) modesFit)
  refine ⟨nextModes,?_,value⟩
  simp! only [integral_loop.body, sub, div, bind_tc_ok, if_pos inBand, first.actual, second.actual,
    core.result.Result.Insts.CoreOpsTry.branch, advance, lift,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator, multiplied, tested, Bool.false_eq_true, if_false,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    cartesian.stokes3.stress.patch.PatchTraction3Error.Insts.CoreConvertFromStokes3Error.from]

end Navier.XPatchIntegralCapture.IntegralControl

/-- info: 'Navier.XPatchIntegralCapture.IntegralControl.debit_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralControl.debit_returns

/-- info: 'Navier.XPatchIntegralCapture.IntegralControl.first_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralControl.first_refused

/-- info: 'Navier.XPatchIntegralCapture.IntegralControl.second_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralControl.second_refused
