import Navier.FreeSurfacePhaseSource.Funs
import Navier.FreeSurface.PhaseModel

/-! Total execution and exact integer meanings of the emitted phase source. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfacePhaseSource

namespace Navier.FreeSurface.PhaseSource

open PhaseModel

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

abbrev Coordinate := free_surface.phase.TurnCoordinate
abbrev Interval := free_surface.phase.Q48Interval
abbrev Enclosure := free_surface.phase.PhaseEnclosure

@[simp] theorem period_value : free_surface.phase.PERIOD.val = period := by
  norm_num [free_surface.phase.PERIOD, period]

@[simp] theorem scale_value : free_surface.phase.SCALE.val = scale := by
  norm_num [free_surface.phase.SCALE, scale]

@[simp] theorem root_value : free_surface.phase.SQRT_TWO_Q48.val = rootWord := by
  norm_num [free_surface.phase.SQRT_TWO_Q48, rootWord]

def arrayWord {α : Type} (words : Array α 2#usize) (index : Fin 2) : α :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

theorem array_read {α : Type} (words : Array α 2#usize) (index : Std.Usize)
    (inside : index.val < 2) :
    Array.index_usize words index = ok (arrayWord words ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by simpa using inside))
  simpa only [same, arrayWord] using called

theorem unsigned_to_signed (word : Std.U128) (small : word.val ≤ scale) :
    (UScalar.hcast .I64 word).val = (word.val : ℤ) := by
  simpa only [lift, spec_ok] using
    (UScalar.hcast_inBounds_spec .I64 word (by norm_num [scale] at small; scalar_tac))

theorem magnitude_total (value : Std.I64) (lower : -(2147483648 : ℤ) ≤ value.val)
    (upper : value.val ≤ 2147483648) :
    ∃ magnitude,
      (if value < 0#i64 then do
        let positive ← -. value
        ok (IScalar.hcast .U128 positive)
      else ok (IScalar.hcast .U128 value)) = ok magnitude ∧
      magnitude.val = value.val.natAbs ∧ magnitude.val ≤ 2147483648 := by
  by_cases negative : value < 0#i64
  · have negativeValue : value.val < 0 := by scalar_tac
    obtain ⟨positive, negated, positiveValue⟩ := spec_imp_exists
      (IScalar.neg_step value (by scalar_tac))
    let magnitude := IScalar.hcast .U128 positive
    have cast : (magnitude.val : ℤ) = positive.val := by
      simpa only [lift, spec_ok] using
        (IScalar.hcast_inBounds_spec .U128 positive ⟨by omega, by scalar_tac⟩)
    have absoluteValue := Int.ofNat_natAbs_of_nonpos negativeValue.le
    have valueMeaning : magnitude.val = value.val.natAbs := by omega
    exact ⟨magnitude, by simp only [if_pos negative, HNeg.hNeg, negated, bind_tc_ok]; rfl, valueMeaning, by omega⟩
  · have nonnegative : 0 ≤ value.val := by scalar_tac
    let magnitude := IScalar.hcast .U128 value
    have cast : (magnitude.val : ℤ) = value.val := by
      simpa only [lift, spec_ok] using
        (IScalar.hcast_inBounds_spec .U128 value ⟨nonnegative, by scalar_tac⟩)
    have absoluteValue := Int.natAbs_of_nonneg nonnegative
    have valueMeaning : magnitude.val = value.val.natAbs := by omega
    exact ⟨magnitude, by simp only [if_neg negative]; rfl, valueMeaning, by omega⟩

theorem modular_product_total (mode : Std.I32) (coordinate : Std.U64) :
    ∃ residue, free_surface.phase.modular_product mode coordinate = ok residue ∧
      residue.val = modularProduct mode.val coordinate.val ∧ residue.val < period := by
  let widened := core.convert.num.FromI64I32.from mode
  have widenedValue : widened.val = mode.val := core.convert.num.FromI64I32.from_val_eq mode
  have modeBounds := mode.hBounds
  obtain ⟨magnitude, magnitudeCall, magnitudeValue, magnitudeBound⟩ :=
    magnitude_total widened (by scalar_tac) (by scalar_tac)
  have coordinateValue := core.convert.num.FromU128U64.from_val_eq coordinate
  have coordinateBound := coordinate.bv.isLt
  have productBound := Nat.mul_le_mul magnitudeBound (Nat.le_of_lt coordinateBound)
  obtain ⟨product, multiplied, productValue⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := magnitude)
      (y := core.convert.num.FromU128U64.from coordinate) (by scalar_tac))
  obtain ⟨remainder, reduced, remainderValue⟩ := spec_imp_exists
    (Std.U128.rem_spec product (y := free_surface.phase.PERIOD) (by norm_num [free_surface.phase.PERIOD]))
  have remainderMeaning : remainder.val = mode.val.natAbs * coordinate.val % period := by
    rw [remainderValue, productValue, coordinateValue, magnitudeValue, widenedValue]
    rw [period_value]
  have remainderBound : remainder.val < period := by
    rw [remainderMeaning]
    exact Nat.mod_lt _ (by norm_num [period])
  have unrolled : free_surface.phase.modular_product mode coordinate = (do
      let product ← magnitude * core.convert.num.FromU128U64.from coordinate
      let remainder ← product % free_surface.phase.PERIOD
      if widened < 0#i64 then
        if remainder != 0#u128 then free_surface.phase.PERIOD - remainder else ok remainder
      else ok remainder) := by
    unfold free_surface.phase.modular_product
    simp only [lift, bind_tc_ok]
    rw [magnitudeCall]
    simp only [bind_tc_ok]
    rfl
  by_cases negative : widened < 0#i64
  · have modeNegative : mode.val < 0 := by scalar_tac
    have model := modularProduct_negative mode.val coordinate.val modeNegative
    by_cases zero : remainder = 0#u128
    · have zeroValue : mode.val.natAbs * coordinate.val % period = 0 := by
        rw [← remainderMeaning, zero]
        rfl
      exact ⟨remainder, by simp only [unrolled, multiplied, bind_tc_ok, reduced,
          if_pos negative]; simp [zero],
        by rw [model, if_pos zeroValue, zero]; rfl, remainderBound⟩
    · obtain ⟨residue, subtracted, residueValue, _⟩ := spec_imp_exists
        (Std.U128.sub_spec (x := free_surface.phase.PERIOD) (y := remainder) (by
          rw [period_value]
          omega))
      have nonzero : mode.val.natAbs * coordinate.val % period ≠ 0 := by
        intro hypothesis
        have : remainder = 0#u128 := by rw [← remainderMeaning] at hypothesis; scalar_tac
        exact zero this
      have residueMeaning : residue.val = modularProduct mode.val coordinate.val := by
        rw [model, if_neg nonzero, residueValue, remainderMeaning]
        rw [period_value]
      exact ⟨residue, by simp only [unrolled, multiplied, bind_tc_ok, reduced,
          if_pos negative]; simp [zero, subtracted],
        residueMeaning, by rw [residueMeaning]; exact modularProduct_lt _ _⟩
  · have modeNonnegative : 0 ≤ mode.val := by scalar_tac
    have residueMeaning : remainder.val = modularProduct mode.val coordinate.val := by
      rw [modularProduct_nonnegative _ _ modeNonnegative, remainderMeaning]
    exact ⟨remainder, by simp only [unrolled, multiplied, bind_tc_ok, reduced, if_neg negative],
      residueMeaning, remainderBound⟩

theorem reduced_phase_total (mode : Array Std.I32 2#usize)
    (coordinates : Array Coordinate 2#usize) :
    ∃ phase, free_surface.phase.reduced_phase mode coordinates = ok phase ∧
      phase.val = reducedPhase (arrayWord mode 0).val (arrayWord mode 1).val
        (arrayWord coordinates 0).word.val (arrayWord coordinates 1).word.val ∧ phase.val < period := by
  obtain ⟨first, firstCall, firstValue, firstBound⟩ :=
    modular_product_total (arrayWord mode 0) (arrayWord coordinates 0).word
  obtain ⟨second, secondCall, secondValue, secondBound⟩ :=
    modular_product_total (arrayWord mode 1) (arrayWord coordinates 1).word
  obtain ⟨sum, added, sumValue⟩ := spec_imp_exists
    (Std.U128.add_spec (x := first) (y := second) (by norm_num [period] at *; scalar_tac))
  obtain ⟨phase, reduced, phaseValue⟩ := spec_imp_exists
    (Std.U128.rem_spec sum (y := free_surface.phase.PERIOD) (by norm_num [free_surface.phase.PERIOD]))
  refine ⟨phase, ?_, ?_, ?_⟩
  · simp only [free_surface.phase.reduced_phase, array_read mode 0#usize (by decide),
      array_read mode 1#usize (by decide), array_read coordinates 0#usize (by decide),
      array_read coordinates 1#usize (by decide), bind_tc_ok]
    change (do
      let first ← free_surface.phase.modular_product (arrayWord mode 0) (arrayWord coordinates 0).word
      let second ← free_surface.phase.modular_product (arrayWord mode 1) (arrayWord coordinates 1).word
      let sum ← first + second
      sum % free_surface.phase.PERIOD) = ok phase
    rw [firstCall]
    simp only [bind_tc_ok]
    rw [secondCall]
    simp only [bind_tc_ok, added, reduced]
  · rw [phaseValue, sumValue, firstValue, secondValue, reducedPhase_add]
    rw [period_value]
  · rw [phaseValue]
    simpa only [period_value] using Nat.mod_lt sum.val (by norm_num [period] : 0 < period)

theorem next_term_total (value square divisor : Std.U128)
    (valueBound : value.val ≤ scale) (squareBound : square.val ≤ scale)
    (divisorBound : scale ≤ divisor.val) :
    ∃ next, free_surface.phase.next_term value square divisor = ok next ∧
      next.val = value.val * square.val / divisor.val ∧ next.val ≤ value.val := by
  have productBound := Nat.mul_le_mul valueBound squareBound
  obtain ⟨product, multiplied, productValue⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := value) (y := square) (by
      norm_num [scale] at productBound
      scalar_tac))
  obtain ⟨next, divided, nextValue⟩ := spec_imp_exists
    (Std.U128.div_spec product (by have := scale_pos; omega : divisor.val ≠ 0))
  refine ⟨next, by simp [free_surface.phase.next_term, multiplied, divided, bind_tc_ok], ?_, ?_⟩
  · simpa only [productValue] using nextValue
  · rw [nextValue, productValue]
    exact term_step_le _ _ _ (squareBound.trans divisorBound)

theorem normalize_total (value : Std.I64) (lower : 0 ≤ value.val)
    (upper : value.val ≤ scale) :
    ∃ normalized, free_surface.phase.normalize value = ok normalized ∧
      normalized.val = PhaseModel.normalize value.val ∧ 0 ≤ normalized.val ∧ normalized.val ≤ rootWord := by
  have sign : ¬value < 0#i64 := by scalar_tac
  let magnitude := IScalar.hcast .U128 value
  have magnitudeValue : magnitude.val = value.val.toNat := by
    have cast : (magnitude.val : ℤ) = value.val := by
      simpa only [lift, spec_ok] using
        (IScalar.hcast_inBounds_spec .U128 value ⟨lower, by
          norm_num [scale] at upper
          scalar_tac⟩)
    omega
  have magnitudeBound : magnitude.val ≤ scale := by omega
  have productBound := Nat.mul_le_mul_left rootWord magnitudeBound
  obtain ⟨product, multiplied, productValue⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := free_surface.phase.SQRT_TWO_Q48) (y := magnitude) (by
      norm_num [free_surface.phase.SQRT_TWO_Q48, scale, rootWord] at *
      scalar_tac))
  obtain ⟨quotient, divided, quotientValue⟩ := spec_imp_exists
    (Std.U128.div_spec product (y := free_surface.phase.SCALE) (by norm_num [free_surface.phase.SCALE]))
  have quotientMeaning : quotient.val = rootWord * value.val.natAbs / scale := by
    rw [quotientValue, productValue]
    rw [root_value, scale_value, magnitudeValue]
    have absoluteValue := Int.natAbs_of_nonneg lower
    congr 2
    omega
  have quotientBound : quotient.val ≤ rootWord := by
    rw [quotientMeaning]
    have absoluteValue := Int.natAbs_of_nonneg lower
    exact term_step_le _ _ _ (by omega)
  let normalized := UScalar.hcast .I64 quotient
  have normalizedValue : normalized.val = (quotient.val : ℤ) := by
    simpa only [lift, spec_ok] using
      (UScalar.hcast_inBounds_spec .I64 quotient (by
        norm_num [rootWord] at quotientBound
        scalar_tac))
  refine ⟨normalized, ?_, ?_, ?_, ?_⟩
  · dsimp only [magnitude] at multiplied
    simp only [free_surface.phase.normalize, if_neg sign, lift, bind_tc_ok,
      multiplied, divided]
    rfl
  · rw [normalizedValue, quotientMeaning]
    simp only [PhaseModel.normalize, if_neg (not_lt.mpr lower)]
  · rw [normalizedValue]
    positivity
  · rw [normalizedValue]
    exact_mod_cast quotientBound

theorem negate_total (value : Std.I64)
    (lower : -(rootWord : ℤ) ≤ value.val) (upper : value.val ≤ rootWord) :
    ∃ negated, -. value = ok negated ∧ negated.val = -value.val ∧
      -(rootWord : ℤ) ≤ negated.val ∧ negated.val ≤ rootWord := by
  obtain ⟨negated, called, meaning⟩ := spec_imp_exists
    (IScalar.neg_step value (by norm_num [rootWord] at *; scalar_tac))
  exact ⟨negated, called, meaning, by omega, by omega⟩

theorem interval_total (center : Std.I64)
    (lower : -(rootWord : ℤ) ≤ center.val) (upper : center.val ≤ rootWord) :
    ∃ interval, free_surface.phase.interval center = ok interval ∧
      interval.lower.val = center.val - 64 ∧ interval.upper.val = center.val + 64 := by
  obtain ⟨lo, subtracted, loValue⟩ := spec_imp_exists
    (Std.I64.sub_spec (x := center) (y := free_surface.phase.RADIUS)
      (by norm_num [rootWord, free_surface.phase.RADIUS] at *; scalar_tac)
      (by norm_num [rootWord, free_surface.phase.RADIUS] at *; scalar_tac))
  obtain ⟨hi, added, hiValue⟩ := spec_imp_exists
    (Std.I64.add_spec (x := center) (y := free_surface.phase.RADIUS)
      (by norm_num [rootWord, free_surface.phase.RADIUS] at *; scalar_tac)
      (by norm_num [rootWord, free_surface.phase.RADIUS] at *; scalar_tac))
  exact ⟨⟨lo, hi⟩, by simp [free_surface.phase.interval, subtracted, added, bind_tc_ok],
    by simpa [free_surface.phase.RADIUS] using loValue,
    by simpa [free_surface.phase.RADIUS] using hiValue⟩

end Navier.FreeSurface.PhaseSource
