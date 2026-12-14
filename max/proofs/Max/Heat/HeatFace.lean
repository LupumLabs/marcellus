import Max.Heat.HeatFold
import Max.Heat.EnclosureArithmetic

/-! One successful replay iteration encloses the exact voltage/current, heat
and resistance gap of the represented face. -/

namespace Max.HeatFace

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder Max.HeatWord
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open Max.EnclosureArithmetic Max.HeatFold
open MaxEnclosureArithmeticSource (FloatOps)

set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  core.convert.FromSame MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

theorem absolute_execution (bounds : Bounds) :
    ∃ out, Bounds.absolute bounds = ok out ∧
      ∀ {value}, Contains bounds value → Contains out |value| ∧ 0 ≤ wordValue out.lower := by
  let lower := absWord bounds.lower
  let upper := absWord bounds.upper
  let low := if valueUnits bounds.lower ≤ 0 ∧ 0 ≤ valueUnits bounds.upper
    then 0#u64 else minWord lower upper
  refine ⟨⟨low, maxWord lower upper⟩, ?_, ?_⟩
  · by_cases a : valueUnits bounds.lower ≤ 0 <;> by_cases b : 0 ≤ valueUnits bounds.upper <;>
      simp [Bounds.absolute, binary64.less_equal, binary64.abs, binary64.max,
        binary64.min, low, lower, upper, a, b, show valueUnits 0#u64 = 0 from rfl]
  intro value inside
  have lf : FiniteWord lower := abs_finite inside.lowerFinite
  have uf : FiniteWord upper := abs_finite inside.upperFinite
  have maxProof : |value| ≤ wordValue (maxWord lower upper) := by
    rw [max_value, value_abs, value_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans inside.lower_le),
      inside.le_upper.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  refine ⟨⟨?_, max_finite lf uf, ?_, maxProof⟩, ?_⟩
  · by_cases insideZero : valueUnits bounds.lower ≤ 0 ∧ 0 ≤ valueUnits bounds.upper
    · simpa [low, insideZero] using zero_finite
    · simpa [low, insideZero] using min_finite lf uf
  · by_cases insideZero : valueUnits bounds.lower ≤ 0 ∧ 0 ≤ valueUnits bounds.upper
    · simpa [low, insideZero] using abs_nonneg value
    · rw [show low = minWord lower upper by simp [low, insideZero], min_value lf uf]
      by_cases lowerPositive : 0 < wordValue bounds.lower
      · apply (min_le_left _ _).trans
        rw [value_abs, abs_of_nonneg lowerPositive.le,
          abs_of_nonneg (lowerPositive.le.trans inside.lower_le)]
        exact inside.lower_le
      · have upperNegative : wordValue bounds.upper < 0 := by
          apply lt_of_not_ge
          intro contradicts
          apply insideZero
          constructor
          · exact (value_le_iff _ 0#u64).mp (by simpa using le_of_not_gt lowerPositive)
          · exact (value_le_iff 0#u64 _).mp (by simpa using contradicts)
        apply (min_le_right _ _).trans
        rw [value_abs, abs_of_nonpos upperNegative.le,
          abs_of_nonpos (inside.le_upper.trans upperNegative.le)]
        exact neg_le_neg inside.le_upper
  · by_cases insideZero : valueUnits bounds.lower ≤ 0 ∧ 0 ≤ valueUnits bounds.upper
    · simp [low, insideZero]
    · rw [show low = minWord lower upper by simp [low, insideZero], min_value lf uf]
      exact le_min (by rw [value_abs]; exact abs_nonneg _) (by rw [value_abs]; exact abs_nonneg _)

@[simp] theorem sum_pair (a b : U64) :
    ((Array.make 2#usize [a, b]).to_slice.val.map wordValue).sum = wordValue a + wordValue b := by
  simp [Array.to_slice, Array.make]

@[simp] theorem sum_three (a b d : U64) :
    ((Array.make 3#usize [a, b, d]).to_slice.val.map wordValue).sum =
      wordValue a + wordValue b + wordValue d := by
  simp [Array.to_slice, Array.make, add_assoc]

@[simp] theorem sum_four (a b d e : U64) :
    ((Array.make 4#usize [a, b, d, e]).to_slice.val.map wordValue).sum =
      wordValue a + wordValue b + wordValue d + wordValue e := by
  simp [Array.to_slice, Array.make, add_assoc]

theorem face_replay_sound {available : Allocation} {float : FloatOps} (rounding : RoundsCorrectly float)
    {tail head motion g : U64} {position : Option Usize} {returned : FaceReplay}
    (finite : FiniteWord g) (positive : 0 < wordValue g)
    (accepted : enclose_face_replay available float tail head motion g position = ok (.Ok returned)) :
    let voltage := wordValue tail - wordValue head + wordValue motion
    Contains returned.current (wordValue g * voltage) ∧
      Contains returned.heat (wordValue g * voltage ^ 2) := by
  simp only [enclose_face_replay, lift, bind_tc_ok] at accepted
  let voltageWords := (Array.make 3#usize [tail, head ^^^ 9223372036854775808#u64, motion]).to_slice
  let voltageExact := wordValue tail - wordValue head + wordValue motion
  change (do
    let r ← add_bounds available voltageWords position
    _ ) = _ at accepted
  cases voltageEq : add_bounds available voltageWords position <;> simp [voltageEq] at accepted
  rename_i voltageResult
  cases vResult : voltageResult <;> simp [vResult] at accepted
  rename_i v
  have voltage : Contains v voltageExact := by
    simpa only [voltageWords, sum_three, value_opposite, voltageExact, sub_eq_add_neg] using
      (add_bounds_sound (voltageEq.trans (congrArg ok vResult)))
  cases lCurrent : product_bounds float g v.lower <;> simp [lCurrent] at accepted
  rename_i lCurrentOption
  cases lFound : lCurrentOption <;> simp [lFound] at accepted
  rename_i l
  cases uCurrent : product_bounds float g v.upper <;> simp [uCurrent] at accepted
  rename_i uCurrentOption
  cases uFound : uCurrentOption <;> simp [uFound] at accepted
  rename_i u
  have lBound := product_bounds_sound rounding finite voltage.lowerFinite
    (lCurrent.trans (congrArg ok lFound))
  have uBound := product_bounds_sound rounding finite voltage.upperFinite
    (uCurrent.trans (congrArg ok uFound))
  let current : Bounds := { l with upper := u.upper }
  have currentInside : Contains current (wordValue g * voltageExact) :=
    ⟨lBound.lowerFinite, uBound.upperFinite,
      lBound.lower_le.trans (mul_le_mul_of_nonneg_left voltage.lower_le positive.le),
      (mul_le_mul_of_nonneg_left voltage.le_upper positive.le).trans uBound.le_upper⟩
  obtain ⟨aCurrent, gotCurrent, soundCurrent⟩ := absolute_execution current
  obtain ⟨aVoltage, gotVoltage, soundVoltage⟩ := absolute_execution v
  obtain ⟨iBounds, iNonnegative⟩ := soundCurrent currentInside
  obtain ⟨vBounds, vNonnegative⟩ := soundVoltage voltage
  change Bounds.absolute { l with upper := u.upper } = ok aCurrent at gotCurrent
  simp only [gotCurrent, gotVoltage, bind_tc_ok] at accepted
  cases low : product_bounds float aCurrent.lower aVoltage.lower <;> simp [low] at accepted
  rename_i lowOption
  cases lowFound : lowOption <;> simp [lowFound] at accepted
  rename_i heatLow
  cases high : product_bounds float aCurrent.upper aVoltage.upper <;> simp [high] at accepted
  rename_i highOption
  cases highFound : highOption <;> simp [highFound] at accepted
  rename_i heatHigh
  subst returned
  have lowBound := product_bounds_sound rounding iBounds.lowerFinite vBounds.lowerFinite
    (low.trans (congrArg ok lowFound))
  have highBound := product_bounds_sound rounding iBounds.upperFinite vBounds.upperFinite
    (high.trans (congrArg ok highFound))
  have heatExact : |wordValue g * voltageExact| * |voltageExact| =
      wordValue g * voltageExact ^ 2 := by
    rw [abs_mul, abs_of_pos positive, mul_assoc, ← pow_two, sq_abs]
  refine ⟨currentInside, lowBound.lowerFinite, highBound.upperFinite, ?_, ?_⟩
  · rw [← heatExact]
    exact lowBound.lower_le.trans
      (mul_le_mul iBounds.lower_le vBounds.lower_le vNonnegative (abs_nonneg _))
  · rw [← heatExact]
    exact (mul_le_mul iBounds.le_upper vBounds.le_upper (abs_nonneg _)
      ((abs_nonneg _).trans iBounds.le_upper)).trans highBound.le_upper

theorem face_gap_sound {available : Allocation} {float : FloatOps} (rounding : RoundsCorrectly float)
    {current : Bounds} {exactCurrent : ℝ} (currentInside : Contains current exactCurrent)
    {witness : sum.ExactSum} {exactWitness : Int} (valid : Represents exactWitness witness)
    {g word : U64} (finite : FiniteWord g) (positive : 0 < wordValue g)
    {position : Option Usize}
    (accepted : enclose_face_gap available float current witness g position = ok (.Ok word)) :
    FiniteWord word ∧ (exactCurrent - unitsValue exactWitness) ^ 2 / wordValue g ≤ wordValue word := by
  rw [enclose_face_gap] at accepted
  cases exported : exact_sum_bounds witness <;> simp [exported] at accepted
  rename_i witnessOption
  cases witnessFound : witnessOption <;> simp [witnessFound, lift] at accepted
  rename_i w
  have wInside := sum_export valid (exported.trans (congrArg ok witnessFound))
  let lowerWords := (Array.make 2#usize [w.lower, current.upper ^^^ 9223372036854775808#u64]).to_slice
  let upperWords := (Array.make 2#usize [w.upper, current.lower ^^^ 9223372036854775808#u64]).to_slice
  change (do let r ← add_bounds available lowerWords position; _) = _ at accepted
  cases lb : add_bounds available lowerWords position <;> simp [lb] at accepted
  rename_i lResult
  cases lr : lResult <;> simp [lr, lift] at accepted
  rename_i l
  change (do let r ← add_bounds available upperWords position; _) = _ at accepted
  cases ub : add_bounds available upperWords position <;> simp [ub] at accepted
  rename_i uResult
  cases ur : uResult <;> simp [ur] at accepted
  rename_i u
  have lbSound : Contains l (wordValue w.lower - wordValue current.upper) := by
    simpa only [lowerWords, sum_pair, value_opposite, sub_eq_add_neg] using add_bounds_sound (lb.trans (congrArg ok lr))
  have ubSound : Contains u (wordValue w.upper - wordValue current.lower) := by
    simpa only [upperWords, sum_pair, value_opposite, sub_eq_add_neg] using add_bounds_sound (ub.trans (congrArg ok ur))
  have diff : Contains { l with upper := u.upper } (unitsValue exactWitness - exactCurrent) :=
    ⟨lbSound.lowerFinite, ubSound.upperFinite,
      lbSound.lower_le.trans (sub_le_sub wInside.lower_le currentInside.le_upper),
      (sub_le_sub wInside.le_upper currentInside.lower_le).trans ubSound.le_upper⟩
  obtain ⟨radius, radiusEq, radiusProof⟩ := absolute_execution { l with upper := u.upper }
  obtain ⟨radiusInside, _⟩ := radiusProof diff
  simp only [radiusEq, bind_tc_ok] at accepted
  cases energy : square_div_upper float radius.upper g <;> simp [energy] at accepted
  rename_i energyOption
  cases value : energyOption <;> simp [value] at accepted
  rename_i got
  subst word
  have nonnegative : 0 ≤ wordValue radius.upper := (abs_nonneg _).trans radiusInside.le_upper
  obtain ⟨upperFinite, energyBound⟩ := square_div_upper_sound rounding radiusInside.upperFinite
    finite nonnegative positive (energy.trans (congrArg ok value))
  refine ⟨upperFinite, ?_⟩
  have monotone := pow_le_pow_left₀ (abs_nonneg _) radiusInside.le_upper 2
  rw [sq_abs, ← neg_sub exactCurrent] at monotone
  simp only [neg_sq] at monotone
  exact (div_le_div_of_nonneg_right monotone positive.le).trans energyBound

end Max.HeatFace
