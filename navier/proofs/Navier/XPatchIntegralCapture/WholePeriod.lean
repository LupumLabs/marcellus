import Navier.XPatchIntegralCapture.Funs
import Navier.Grid3.XPatchIntegralWeights

/-! A whole-period iteration of the original integral loop. -/

open Aeneas Aeneas.Std Result ControlFlow WP NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.WholePeriod

open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (TurnSpan3)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (integral_loop)
open Navier.PeriodicPatchTractionSource
open Navier.Grid3

set_option autoImplicit false

/-- After one successful debit, this actual iteration increases only the
    mode count and leaves both signed sums unchanged. The exact mode is zero. -/
theorem loop_skip (scale numerator denominator lower upper : I128) (span : TurnSpan3)
    (beginRelative endRelative : Ratio) (count m : Usize) (modes calls : U64)
    (before after : Stokes3Budget) (start : ℝ) (index : Fin count.val)
    (countCap : count.val ≤ 2 ^ 53) (inside : m.val ≤ (count.val - 1) / 2)
    (denPositive : 0 < span.denominator.val)
    (whole : (m.val * span.numerator.val) % span.denominator.val = 0)
    (debited : Stokes3Budget.charge before 1#usize = ok (.Ok (),after))
    (modesFit : modes.val + 1 ≤ U64.max) :
    ∃ modesNext : U64, ∃ mNext : Usize,
      integral_loop.body scale count span numerator denominator beginRelative endRelative
        before modes calls lower upper m = ok (cont (after,modesNext,calls,lower,upper,mNext)) ∧
      modesNext.val = modes.val + 1 ∧ mNext.val = m.val + 1 ∧
      XPatchPressure.integratedMode count.val m.val start
        ((span.numerator.val : ℝ) / span.denominator.val) index = 0 := by
  have countPositive : 0 < count.val := Nat.zero_lt_of_lt index.isLt
  obtain ⟨smaller, subtract, smallerValue, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := count) (y := 1#usize) (by change 1 ≤ count.val; omega))
  obtain ⟨last, halve, lastValue⟩ := spec_imp_exists
    (Usize.div_spec smaller (y := 2#usize) (by decide))
  have inBand : m ≤ last := by
    apply (UScalar.le_equiv _ _).2
    rw [lastValue, smallerValue]
    exact inside
  have mSmall : m.val ≤ 2 ^ 52 := by omega
  obtain ⟨skip, tested, skipMeaning⟩ :=
    XPatchIntegralWeights.whole_period_returns m span.numerator span.denominator mSmall
  have skipTrue : skip = true := skipMeaning.mpr whole
  rw [skipTrue] at tested
  obtain ⟨product, productCall, skipCall⟩ := SharedArithmetic.bind_success _ _ _ tested
  obtain ⟨modesNext, advanceModes, modesValue⟩ := spec_imp_exists
    (U64.add_spec (x := modes) (y := 1#u64) modesFit)
  have mFits : m.val + 1 ≤ Usize.max := by
    have below : m.val + 1 ≤ count.val := by omega
    exact below.trans (by scalar_tac)
  obtain ⟨mNext, advanceMode, mValue⟩ := spec_imp_exists
    (Usize.add_spec (x := m) (y := 1#usize) mFits)
  refine ⟨modesNext,mNext,?_,modesValue,mValue,
    XPatchIntegralWeights.skipped_mode_zero m _ _ start index denPositive whole⟩
  simp! only [integral_loop.body, subtract, bind_tc_ok, halve, if_pos inBand, debited,
    core.result.Result.Insts.CoreOpsTry.branch, advanceModes, lift,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator,
    cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator, productCall, skipCall,
    if_true, advanceMode]

end Navier.XPatchIntegralCapture.WholePeriod

/-- info: 'Navier.XPatchIntegralCapture.WholePeriod.loop_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.WholePeriod.loop_skip
