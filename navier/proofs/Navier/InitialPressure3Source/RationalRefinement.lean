import Navier.InitialPressure3Source.Euclid

/-! A successful call of the actual emitted constructor supplies its own
admission and arithmetic witnesses. The value statement is an integer cross
product, so no floating or rational coercion is part of the interface.
-/

open Aeneas Aeneas.Std Result WP NavierInitialPressure3Source

namespace Navier.InitialPressure3Source.RationalRefinement

open cartesian.stokes3.stress.patch.initial_pressure
open rational

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def Valid (value : ExactRational3) : Prop :=
  0 < value.d.val ∧ value.n.val ≠ I128.min ∧ Int.gcd value.n.val value.d.val = 1

def ConstructorProvenance (numerator denominator : I128) (output : ExactRational3) : Prop :=
  ∃ magnitude common : I128,
    core.num.I128.checked_abs numerator = ok (some magnitude) ∧
    magnitude.val = (numerator.val.natAbs : Int) ∧
    rational.gcd magnitude denominator = ok common ∧
    common.val = (Int.gcd numerator.val denominator.val : Int) ∧
    0 < common.val ∧
    numerator / common = ok output.n ∧ denominator / common = ok output.d

theorem checked_abs_successful (value output : I128)
    (actual : core.num.I128.checked_abs value = ok (some output)) :
    output.val = (value.val.natAbs : Int) := by
  change ok (IScalar.tryMkOpt .I128 (Int.ofNat value.val.natAbs)) = ok (some output) at actual
  change output.val = Int.ofNat value.val.natAbs
  generalize magnitude : (Int.ofNat value.val.natAbs) = integer at actual ⊢
  have classified := IScalar.tryMkOpt_eq .I128 integer
  rw [Result.ok.inj actual] at classified
  exact classified.1

theorem checked_abs_successful_non_min (value output : I128)
    (actual : core.num.I128.checked_abs value = ok (some output)) :
    value.val ≠ I128.min := by
  intro atMin
  have same : value = Aeneas.Std.core.num.I128.MIN := by
    apply IScalar.eq_of_val_eq
    calc
      value.val = I128.min := atMin
      _ = Aeneas.Std.core.num.I128.MIN.val := by
        simp [Aeneas.Std.core.num.I128.MIN, I128.min_eq, I128.rMin]
  rw [same, Library.checked_abs_min128] at actual
  cases actual

theorem scalar_lower (value : I128) : I128.min ≤ value.val := by
  have lower := value.hmin
  norm_num [IScalarTy.numBits] at lower
  simpa only [I128.min_eq] using lower

theorem reduced_quotients (numerator denominator common quotientNumerator quotientDenominator : I128)
    (denominatorPositive : 0 < denominator.val)
    (numeratorNonMin : numerator.val ≠ I128.min)
    (commonMeaning : common.val = (Int.gcd numerator.val denominator.val : Int))
    (commonPositive : 0 < common.val)
    (numeratorMeaning : quotientNumerator.val = Int.tdiv numerator.val common.val)
    (denominatorMeaning : quotientDenominator.val = Int.tdiv denominator.val common.val) :
    Valid ⟨quotientNumerator,quotientDenominator⟩ ∧
    quotientNumerator.val = numerator.val / (Int.gcd numerator.val denominator.val : Int) ∧
    quotientDenominator.val = denominator.val / (Int.gcd numerator.val denominator.val : Int) ∧
    quotientNumerator.val * denominator.val = numerator.val * quotientDenominator.val := by
  have dividesNumerator : common.val ∣ numerator.val := by
    rw [commonMeaning]
    exact Int.gcd_dvd_left _ _
  have dividesDenominator : common.val ∣ denominator.val := by
    rw [commonMeaning]
    exact Int.gcd_dvd_right _ _
  have numeratorProduct : quotientNumerator.val * common.val = numerator.val := by
    rw [numeratorMeaning]
    exact Int.tdiv_mul_cancel dividesNumerator
  have denominatorProduct : quotientDenominator.val * common.val = denominator.val := by
    rw [denominatorMeaning]
    exact Int.tdiv_mul_cancel dividesDenominator
  have quotientPositive : 0 < quotientDenominator.val := by
    nlinarith
  have numeratorExact : quotientNumerator.val =
      numerator.val / (Int.gcd numerator.val denominator.val : Int) := by
    rw [numeratorMeaning, Int.tdiv_eq_ediv_of_dvd dividesNumerator, commonMeaning]
  have denominatorExact : quotientDenominator.val =
      denominator.val / (Int.gcd numerator.val denominator.val : Int) := by
    rw [denominatorMeaning, Int.tdiv_eq_ediv_of_dvd dividesDenominator, commonMeaning]
  have reduced : Int.gcd quotientNumerator.val quotientDenominator.val = 1 := by
    rw [numeratorExact, denominatorExact]
    exact Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right (ne_of_gt denominatorPositive)
  have quotientNonMin : quotientNumerator.val ≠ I128.min := by
    intro atMin
    have inputLower := scalar_lower numerator
    have inputStrict : I128.min < numerator.val := lt_of_le_of_ne inputLower (Ne.symm numeratorNonMin)
    have commonAtLeastOne : 1 ≤ common.val := by omega
    have minimumNegative : I128.min < 0 := by norm_num [I128.min_eq]
    rw [atMin] at numeratorProduct
    nlinarith
  refine ⟨⟨quotientPositive,quotientNonMin,reduced⟩,numeratorExact,denominatorExact,?_⟩
  rw [← denominatorProduct, ← numeratorProduct]
  ring

theorem new_successful (numerator denominator : I128) (output : ExactRational3)
    (actual : ExactRational3.new numerator denominator = ok (.Ok output)) :
    0 < denominator.val ∧ numerator.val ≠ I128.min ∧ Valid output ∧
    output.n.val = numerator.val / (Int.gcd numerator.val denominator.val : Int) ∧
    output.d.val = denominator.val / (Int.gcd numerator.val denominator.val : Int) ∧
    output.n.val * denominator.val = numerator.val * output.d.val ∧
    ConstructorProvenance numerator denominator output := by
  have denominatorAccepted : ¬ denominator ≤ 0#i128 := by
    intro rejected
    simp only [ExactRational3.new, if_pos rejected] at actual
    cases actual
  have denominatorPositive : 0 < denominator.val := by
    have accepted : ¬ denominator.val ≤ 0 := by simpa using denominatorAccepted
    omega
  cases absoluteCall : core.num.I128.checked_abs numerator with
  | fail error =>
    simp only [ExactRational3.new, if_neg denominatorAccepted, absoluteCall, bind_tc_fail] at actual
    cases actual
  | div =>
    simp only [ExactRational3.new, if_neg denominatorAccepted, absoluteCall, bind_tc_div] at actual
    cases actual
  | ok option =>
    cases option with
    | none =>
      simp [ExactRational3.new, denominatorAccepted, absoluteCall,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | some magnitude =>
      have magnitudeMeaning := checked_abs_successful numerator magnitude absoluteCall
      have numeratorNonMin := checked_abs_successful_non_min numerator magnitude absoluteCall
      have magnitudeNonnegative : 0 ≤ magnitude.val := by rw [magnitudeMeaning]; omega
      obtain ⟨common,commonCall,commonNonnegative,commonMeaningMagnitude⟩ := spec_imp_exists
        (Euclid.gcd_spec magnitude denominator magnitudeNonnegative (le_of_lt denominatorPositive))
      have commonMeaning : common.val = (Int.gcd numerator.val denominator.val : Int) := by
        simpa only [magnitudeMeaning, Int.gcd, Int.natAbs_natCast] using commonMeaningMagnitude
      have commonPositive : 0 < common.val :=
        Euclid.gcd_positive_right magnitude denominator common magnitudeNonnegative denominatorPositive commonCall
      obtain ⟨quotientNumerator,numeratorCall,numeratorMeaning⟩ :=
        IScalar.div_spec (x := numerator) (y := common) (by omega) (by omega)
      obtain ⟨quotientDenominator,denominatorCall,denominatorMeaning⟩ :=
        IScalar.div_spec (x := denominator) (y := common) (by omega) (by omega)
      have outputEquality : (⟨quotientNumerator,quotientDenominator⟩ : ExactRational3) = output := by
        simpa only [ExactRational3.new, if_neg denominatorAccepted, absoluteCall,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          commonCall, numeratorCall, denominatorCall, bind_tc_ok,
          Result.ok.injEq, core.result.Result.Ok.injEq] using actual
      obtain ⟨valid,numeratorExact,denominatorExact,valuePreserved⟩ :=
        reduced_quotients numerator denominator common quotientNumerator quotientDenominator
          denominatorPositive numeratorNonMin commonMeaning commonPositive numeratorMeaning denominatorMeaning
      rw [outputEquality] at valid
      cases outputEquality
      exact ⟨denominatorPositive,numeratorNonMin,valid,numeratorExact,denominatorExact,valuePreserved,
        magnitude,common,absoluteCall,magnitudeMeaning,commonCall,commonMeaning,commonPositive,
        numeratorCall,denominatorCall⟩

end Navier.InitialPressure3Source.RationalRefinement
