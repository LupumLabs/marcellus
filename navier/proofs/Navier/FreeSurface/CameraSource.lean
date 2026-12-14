import Navier.FreeSurfaceCameraSource.Funs
import Navier.FreeSurface.CameraModel

/-! Exact execution of the emitted camera constructors and integer helpers. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceCameraSource

namespace Navier.FreeSurface.CameraSource

open CameraModel

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Interval := free_surface.camera.ClosedQ32
abbrev Branch := free_surface.camera.AffineBranch
abbrev Window := free_surface.camera.TimeWindow
abbrev Receipt := free_surface.camera.AdmittedAffineCamera
abbrev Error := free_surface.camera.CameraAdmissionError

def arrayElement {α : Type} {n : Std.Usize} (words : Array α n) (index : Fin n.val) : α :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

theorem array_read {α : Type} {n : Std.Usize} (words : Array α n) (index : Std.Usize)
    (inside : index.val < n.val) :
    Array.index_usize words index = ok (arrayElement words ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by simpa using inside))
  simpa only [same, arrayElement] using called

def arrayWord {α : Type} (words : Array α 2#usize) (index : Fin 2) : α :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

def coefficient (branch : Branch) (index : Fin 6) : Interval :=
  branch.coefficients.val[index.val]'(by rw [branch.coefficients.property]; exact index.isLt)

theorem coefficient_read (branch : Branch) (index : Std.Usize) (inside : index.val < 6) :
    Array.index_usize branch.coefficients index = ok (coefficient branch ⟨index.val, inside⟩) := by
  simpa only [arrayElement, coefficient] using array_read branch.coefficients index inside

def box (interval : Interval) : Box := ⟨interval.lower.val, interval.upper.val⟩
def coefficients (branch : Branch) : Coefficients := fun i => box (coefficient branch i)

@[simp] theorem scale_value : free_surface.camera.Q32_ONE.val = scale := by
  norm_num [free_surface.camera.Q32_ONE, scale]

@[simp] theorem numerator_value : free_surface.camera.DENSITY_NUMERATOR.val = densityNumerator := by
  norm_num [free_surface.camera.DENSITY_NUMERATOR, densityNumerator]

@[simp] theorem limit_value : free_surface.camera.MAX_AFFINE_BRANCHES.val = 16 := by
  norm_num [free_surface.camera.MAX_AFFINE_BRANCHES]

theorem coefficient_valid_total (interval : Interval) :
    free_surface.camera.coefficient_valid interval = ok (decide (box interval).Valid) := by
  obtain ⟨negative, negated, value⟩ := spec_imp_exists
    (IScalar.neg_step free_surface.camera.Q32_ONE (by norm_num [free_surface.camera.Q32_ONE]; scalar_tac))
  have negativeValue : negative.val = -scale := by simpa only [scale_value] using value
  have equivalence : (negative ≤ interval.lower ∧ interval.lower ≤ interval.upper ∧
      interval.upper ≤ free_surface.camera.Q32_ONE) ↔ (box interval).Valid := by
    dsimp only [box, Box.Valid]
    have := scale_value
    scalar_tac
  simp only [free_surface.camera.coefficient_valid, HNeg.hNeg, negated, bind_tc_ok]
  by_cases first : negative ≤ interval.lower
  · by_cases second : interval.lower ≤ interval.upper
    · by_cases third : interval.upper ≤ free_surface.camera.Q32_ONE
      · simp [first, second, third, equivalence.mp ⟨first, second, third⟩]
      · have invalid : ¬(box interval).Valid := by rw [← equivalence]; tauto
        simp [first, second, third, invalid]
    · have invalid : ¬(box interval).Valid := by rw [← equivalence]; tauto
      simp [first, second, invalid]
  · have invalid : ¬(box interval).Valid := by rw [← equivalence]; tauto
    simp [first, invalid]

theorem interval_new_total (lower upper : Std.I64) :
    free_surface.camera.ClosedQ32.new lower upper = ok
      (if (box (⟨lower, upper⟩ : Interval)).Valid then .Ok ⟨lower, upper⟩
        else .Err .InvalidCoefficient) := by
  simp only [free_surface.camera.ClosedQ32.new, coefficient_valid_total, bind_tc_ok]
  split <;> simp_all

theorem window_new_total (first last : Std.U64) :
    free_surface.camera.TimeWindow.new first last = ok
      (if first.val ≤ last.val then .Ok ⟨first, last⟩ else .Err .InvalidTimeWindow) := by
  unfold free_surface.camera.TimeWindow.new
  by_cases ordered : first ≤ last
  · have : first.val ≤ last.val := by scalar_tac
    simp only [if_pos ordered, if_pos this]
  · have : ¬first.val ≤ last.val := by scalar_tac
    simp only [if_neg ordered, if_neg this]

theorem min_total (first second : Std.I128) :
    ∃ value, free_surface.camera.min_i128 first second = ok value ∧
      value.val = min first.val second.val := by
  by_cases less : first < second
  · exact ⟨first, by simp [free_surface.camera.min_i128, less],
      (min_eq_left (by scalar_tac : first.val ≤ second.val)).symm⟩
  · exact ⟨second, by simp [free_surface.camera.min_i128, less],
      (min_eq_right (by scalar_tac : second.val ≤ first.val)).symm⟩

theorem max_total (first second : Std.I128) :
    ∃ value, free_surface.camera.max_i128 first second = ok value ∧
      value.val = max first.val second.val := by
  by_cases greater : first > second
  · exact ⟨first, by simp [free_surface.camera.max_i128, greater],
      (max_eq_left (by scalar_tac : second.val ≤ first.val)).symm⟩
  · exact ⟨second, by simp [free_surface.camera.max_i128, greater],
      (max_eq_right (by scalar_tac : first.val ≤ second.val)).symm⟩

theorem widened_product_total (first second : Std.I64)
    (firstBound : -scale ≤ first.val ∧ first.val ≤ scale)
    (secondBound : -scale ≤ second.val ∧ second.val ≤ scale) :
    ∃ value, core.convert.num.FromI128I64.from first * core.convert.num.FromI128I64.from second = ok value ∧
      value.val = first.val * second.val := by
  have bound := product_bound firstBound secondBound
  have firstValue := core.convert.num.FromI128I64.from_val_eq first
  have secondValue := core.convert.num.FromI128I64.from_val_eq second
  obtain ⟨value, called, meaning⟩ := spec_imp_exists
    (Std.I128.mul_spec (x := core.convert.num.FromI128I64.from first)
      (y := core.convert.num.FromI128I64.from second)
      (by norm_num [scale] at bound; scalar_tac)
      (by norm_num [scale] at bound; scalar_tac))
  exact ⟨value, called, by simpa only [firstValue, secondValue] using meaning⟩

theorem product_bounds_total (first second : Interval)
    (firstValid : (box first).Valid) (secondValid : (box second).Valid) :
    ∃ result, free_surface.camera.product_bounds first second = ok result ∧
      (arrayWord result 0).val = productLower (box first) (box second) ∧
      (arrayWord result 1).val = productUpper (box first) (box second) := by
  obtain ⟨ll, llCall, llValue⟩ := widened_product_total first.lower second.lower
    firstValid.lower_bounds secondValid.lower_bounds
  obtain ⟨lu, luCall, luValue⟩ := widened_product_total first.lower second.upper
    firstValid.lower_bounds secondValid.upper_bounds
  obtain ⟨ul, ulCall, ulValue⟩ := widened_product_total first.upper second.lower
    firstValid.upper_bounds secondValid.lower_bounds
  obtain ⟨uu, uuCall, uuValue⟩ := widened_product_total first.upper second.upper
    firstValid.upper_bounds secondValid.upper_bounds
  obtain ⟨l1, l1Call, l1Value⟩ := min_total ll lu
  obtain ⟨l2, l2Call, l2Value⟩ := min_total ul uu
  obtain ⟨lower, lowerCall, lowerValue⟩ := min_total l1 l2
  obtain ⟨u1, u1Call, u1Value⟩ := max_total ll lu
  obtain ⟨u2, u2Call, u2Value⟩ := max_total ul uu
  obtain ⟨upper, upperCall, upperValue⟩ := max_total u1 u2
  refine ⟨Array.make 2#usize [lower, upper], ?_, ?_, ?_⟩
  · simp only [free_surface.camera.product_bounds, lift, llCall, luCall, ulCall, uuCall,
      l1Call, l2Call, lowerCall, u1Call, u2Call, upperCall, bind_tc_ok]
  · change lower.val = _
    simp only [productLower, box, lowerValue, l1Value, l2Value, llValue, luValue, ulValue, uuValue]
  · change upper.val = _
    simp only [productUpper, box, upperValue, u1Value, u2Value, llValue, luValue, ulValue, uuValue]

theorem small_add_total (first second : Std.I128)
    (lower : -(73786976294838206464 : ℤ) ≤ first.val + second.val)
    (upper : first.val + second.val ≤ 73786976294838206464) :
    ∃ result, first + second = ok result ∧ result.val = first.val + second.val := by
  exact spec_imp_exists (Std.I128.add_spec (x := first) (y := second)
    (by rw [Std.I128.min_eq]; omega) (by rw [Std.I128.max_eq]; omega))

theorem small_sub_total (first second : Std.I128)
    (lower : -(73786976294838206464 : ℤ) ≤ first.val - second.val)
    (upper : first.val - second.val ≤ 73786976294838206464) :
    ∃ result, first - second = ok result ∧ result.val = first.val - second.val := by
  exact spec_imp_exists (Std.I128.sub_spec (x := first) (y := second)
    (by rw [Std.I128.min_eq]; omega) (by rw [Std.I128.max_eq]; omega))

theorem row_inside_total (first second offset : Interval)
    (firstValid : (box first).Valid) (secondValid : (box second).Valid)
    (offsetValid : (box offset).Valid) :
    free_surface.camera.row_inside first second offset =
      ok (decide (RowInside (box first) (box second) (box offset))) := by
  have fl := firstValid.lower_bounds
  have fu := firstValid.upper_bounds
  have sl := secondValid.lower_bounds
  have su := secondValid.upper_bounds
  have ol := offsetValid.lower_bounds
  have ou := offsetValid.upper_bounds
  dsimp only [box] at fl fu sl su ol ou
  norm_num only [scale] at fl fu sl su ol ou
  obtain ⟨l0, l0Call, l0Value⟩ := min_total 0#i128 (core.convert.num.FromI128I64.from first.lower)
  obtain ⟨l1, l1Call, l1Value⟩ := min_total 0#i128 (core.convert.num.FromI128I64.from second.lower)
  obtain ⟨u0, u0Call, u0Value⟩ := max_total 0#i128 (core.convert.num.FromI128I64.from first.upper)
  obtain ⟨u1, u1Call, u1Value⟩ := max_total 0#i128 (core.convert.num.FromI128I64.from second.upper)
  simp only [core.convert.num.FromI128I64.from_val_eq] at l0Value l1Value u0Value u1Value
  have l0Bound : -(4294967296 : ℤ) ≤ l0.val ∧ l0.val ≤ 0 := by rw [l0Value]; scalar_tac
  have l1Bound : -(4294967296 : ℤ) ≤ l1.val ∧ l1.val ≤ 0 := by rw [l1Value]; scalar_tac
  have u0Bound : (0 : ℤ) ≤ u0.val ∧ u0.val ≤ 4294967296 := by rw [u0Value]; scalar_tac
  have u1Bound : (0 : ℤ) ≤ u1.val ∧ u1.val ≤ 4294967296 := by rw [u1Value]; scalar_tac
  have offsetLower := core.convert.num.FromI128I64.from_val_eq offset.lower
  have offsetUpper := core.convert.num.FromI128I64.from_val_eq offset.upper
  obtain ⟨lp, lpCall, lpValue⟩ := small_add_total (core.convert.num.FromI128I64.from offset.lower) l0
    (by omega) (by omega)
  obtain ⟨lower, lowerCall, lowerValue⟩ := small_add_total lp l1 (by omega) (by omega)
  obtain ⟨up, upCall, upValue⟩ := small_add_total (core.convert.num.FromI128I64.from offset.upper) u0
    (by omega) (by omega)
  obtain ⟨upper, upperCall, upperValue⟩ := small_add_total up u1 (by omega) (by omega)
  have lowerMeaning : lower.val = rowLower (box first) (box second) (box offset) := by
    simp only [lowerValue, lpValue, l0Value, l1Value, offsetLower, rowLower, box]
    rfl
  have upperMeaning : upper.val = rowUpper (box first) (box second) (box offset) := by
    simp only [upperValue, upValue, u0Value, u1Value, offsetUpper, rowUpper, box]
    rfl
  have lowerTest : (lower >= 0#i128) ↔ 0 ≤ rowLower (box first) (box second) (box offset) := by
    rw [← lowerMeaning]
    scalar_tac
  have upperTest : (upper <= core.convert.num.FromI128I64.from free_surface.camera.Q32_ONE) ↔
      rowUpper (box first) (box second) (box offset) ≤ scale := by
    rw [← upperMeaning]
    have cast := core.convert.num.FromI128I64.from_val_eq free_surface.camera.Q32_ONE
    have scaleWord := scale_value
    scalar_tac
  simp only [free_surface.camera.row_inside, lift, l0Call, l1Call, u0Call, u1Call,
    lpCall, lowerCall, upCall, upperCall, bind_tc_ok]
  by_cases lowerGood : lower >= 0#i128
  · by_cases upperGood : upper <= core.convert.num.FromI128I64.from free_surface.camera.Q32_ONE
    · simp [lowerGood, upperGood, RowInside, lowerTest.mp lowerGood, upperTest.mp upperGood]
    · have upperBad := mt upperTest.mpr upperGood
      simp [lowerGood, upperGood, RowInside, upperBad]
  · have lowerBad := mt lowerTest.mpr lowerGood
    simp [lowerGood, RowInside, lowerBad]

structure BranchValid (branch : Branch) (window : Window) : Prop where
  boxes : Valid (coefficients branch)
  retention : branch.retained_weight.val ≤ branch.original_weight.val
  time_lower : window.first_q32.val ≤ branch.time_q32.val
  time_upper : branch.time_q32.val ≤ window.last_q32.val

theorem validate_branch_total (branch : Branch) (index : Std.Usize) (window : Window) :
    ∃ reply, free_surface.camera.validate_branch branch index window = ok reply ∧
      (match reply with | .Ok _ => BranchValid branch window | .Err _ => True) := by
  have c0 : Array.index_usize branch.coefficients 0#usize = ok (coefficient branch 0) :=
    coefficient_read branch 0#usize (by decide)
  have c1 : Array.index_usize branch.coefficients 1#usize = ok (coefficient branch 1) :=
    coefficient_read branch 1#usize (by decide)
  have c2 : Array.index_usize branch.coefficients 2#usize = ok (coefficient branch 2) :=
    coefficient_read branch 2#usize (by decide)
  have c3 : Array.index_usize branch.coefficients 3#usize = ok (coefficient branch 3) :=
    coefficient_read branch 3#usize (by decide)
  have c4 : Array.index_usize branch.coefficients 4#usize = ok (coefficient branch 4) :=
    coefficient_read branch 4#usize (by decide)
  have c5 : Array.index_usize branch.coefficients 5#usize = ok (coefficient branch 5) :=
    coefficient_read branch 5#usize (by decide)
  simp only [free_surface.camera.validate_branch, c0, c1, c2, c3, c4, c5,
    coefficient_valid_total, bind_tc_ok]
  by_cases v0 : (box (coefficient branch 0)).Valid
  · simp only [v0, decide_true, ↓reduceIte]
    by_cases v1 : (box (coefficient branch 1)).Valid
    · simp only [v1, decide_true, ↓reduceIte]
      by_cases v2 : (box (coefficient branch 2)).Valid
      · simp only [v2, decide_true, ↓reduceIte]
        by_cases v3 : (box (coefficient branch 3)).Valid
        · simp only [v3, decide_true, ↓reduceIte]
          by_cases v4 : (box (coefficient branch 4)).Valid
          · simp only [v4, decide_true, ↓reduceIte]
            by_cases v5 : (box (coefficient branch 5)).Valid
            · simp only [v5, decide_true, ↓reduceIte]
              split
              · exact ⟨_, rfl, trivial⟩
              · split
                · exact ⟨_, rfl, trivial⟩
                · split
                  · exact ⟨_, rfl, trivial⟩
                  · refine ⟨_, rfl, ?_, by scalar_tac, by scalar_tac, by scalar_tac⟩
                    intro i
                    fin_cases i <;> assumption
            · simp only [v5, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, rfl, trivial⟩
          · simp only [v4, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, rfl, trivial⟩
        · simp only [v3, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, trivial⟩
      · simp only [v2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, trivial⟩
    · simp only [v1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, trivial⟩
  · simp only [v0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, trivial⟩

end Navier.FreeSurface.CameraSource
