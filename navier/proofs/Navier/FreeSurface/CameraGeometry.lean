import Navier.FreeSurface.CameraSource

/-! Total exact execution of the determinant, containment and density checks. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceCameraSource

namespace Navier.FreeSurface.CameraSource

open CameraModel

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem array_read_two {α : Type} (words : Array α 2#usize) (index : Std.Usize)
    (inside : index.val < 2) :
    Array.index_usize words index = ok (arrayWord words ⟨index.val, inside⟩) := by
  simpa only [arrayElement, arrayWord] using array_read words index inside

def roundedDensity (floor : Std.U128) : Result (core.result.Result Std.U128 Error) := do
  let quotient ← free_surface.camera.DENSITY_NUMERATOR / floor
  let remainder ← free_surface.camera.DENSITY_NUMERATOR % floor
  if remainder = 0#u128 then ok (.Ok quotient) else
    let cap ← quotient + 1#u128
    ok (.Ok cap)

theorem rounded_density_total (floor : Std.U128) (positive : 0 < floor.val) :
    ∃ cap, roundedDensity floor = ok (.Ok cap) ∧ cap.val = ceilDensity floor.val ∧
      cap.val ≤ densityNumerator + 1 := by
  have nonzero : floor.val ≠ 0 := Nat.ne_of_gt positive
  obtain ⟨quotient, divided, quotientValue⟩ := spec_imp_exists
    (Std.U128.div_spec free_surface.camera.DENSITY_NUMERATOR (y := floor) nonzero)
  obtain ⟨remainder, reduced, remainderValue⟩ := spec_imp_exists
    (Std.U128.rem_spec free_surface.camera.DENSITY_NUMERATOR (y := floor) nonzero)
  have quotientMeaning : quotient.val = densityNumerator / floor.val := by
    simpa only [numerator_value] using quotientValue
  have remainderMeaning : remainder.val = densityNumerator % floor.val := by
    simpa only [numerator_value] using remainderValue
  have quotientBound : quotient.val ≤ densityNumerator := by
    rw [quotientMeaning]
    exact Nat.div_le_self _ _
  by_cases zero : remainder = 0#u128
  · have remainderZero : densityNumerator % floor.val = 0 := by scalar_tac
    refine ⟨quotient, ?_, ?_, by omega⟩
    · simp only [roundedDensity, divided, reduced, bind_tc_ok, if_pos zero]
    · simp only [ceilDensity, if_pos remainderZero, Nat.add_zero, quotientMeaning]
  · have remainderNonzero : densityNumerator % floor.val ≠ 0 := by scalar_tac
    obtain ⟨cap, increment, capValue⟩ := spec_imp_exists
      (Std.U128.add_spec (x := quotient) (y := 1#u128)
        (by norm_num [densityNumerator] at quotientBound; scalar_tac))
    refine ⟨cap, ?_, ?_, ?_⟩
    · simp only [roundedDensity, divided, reduced, bind_tc_ok, if_neg zero, increment]
    · have incrementMeaning : cap.val = quotient.val + 1 := by simpa using capValue
      simpa only [ceilDensity, if_neg remainderNonzero, quotientMeaning] using incrementMeaning
    · scalar_tac

def densityTail (first second third fourth offset0 offset1 : Interval)
    (index : Std.Usize) (floor : Std.U128) : Result (core.result.Result Std.U128 Error) := do
  let firstInside ← free_surface.camera.row_inside first second offset0
  if firstInside then
    let secondInside ← free_surface.camera.row_inside third fourth offset1
    if secondInside then roundedDensity floor
    else ok (.Err (.ChartUncertified index))
  else ok (.Err (.ChartUncertified index))

theorem density_tail_total (branch : Branch) (index : Std.Usize) (floor : Std.U128)
    (valid : Valid (coefficients branch)) (positive : 0 < floor.val) :
    ∃ reply, densityTail (coefficient branch 0) (coefficient branch 1)
      (coefficient branch 2) (coefficient branch 3) (coefficient branch 4) (coefficient branch 5)
      index floor = ok reply ∧
      (match reply with
       | .Ok cap => RowInside (coefficients branch 0) (coefficients branch 1) (coefficients branch 4) ∧
           RowInside (coefficients branch 2) (coefficients branch 3) (coefficients branch 5) ∧
           cap.val = ceilDensity floor.val ∧ cap.val ≤ densityNumerator + 1
       | .Err _ => True) := by
  have row0 := row_inside_total (coefficient branch 0) (coefficient branch 1) (coefficient branch 4)
    (valid 0) (valid 1) (valid 4)
  have row1 := row_inside_total (coefficient branch 2) (coefficient branch 3) (coefficient branch 5)
    (valid 2) (valid 3) (valid 5)
  simp only [densityTail, row0, row1, bind_tc_ok]
  by_cases first : RowInside (coefficients branch 0) (coefficients branch 1) (coefficients branch 4)
  · have firstBox : RowInside (box (coefficient branch 0)) (box (coefficient branch 1))
        (box (coefficient branch 4)) := first
    simp only [firstBox, decide_true, ↓reduceIte]
    by_cases second : RowInside (coefficients branch 2) (coefficients branch 3) (coefficients branch 5)
    · have secondBox : RowInside (box (coefficient branch 2)) (box (coefficient branch 3))
          (box (coefficient branch 5)) := second
      obtain ⟨cap, called, meaning, bound⟩ := rounded_density_total floor positive
      simp only [secondBox, decide_true, ↓reduceIte, called]
      exact ⟨.Ok cap, rfl, first, second, meaning, bound⟩
    · have secondBox : ¬RowInside (box (coefficient branch 2)) (box (coefficient branch 3))
          (box (coefficient branch 5)) := second
      simp only [secondBox, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, trivial⟩
  · have firstBox : ¬RowInside (box (coefficient branch 0)) (box (coefficient branch 1))
        (box (coefficient branch 4)) := first
    simp only [firstBox, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, trivial⟩

def GeometryMeaning (branch : Branch) : core.result.Result Std.U128 Error → Prop
  | .Ok cap => Geometry (coefficients branch) ∧ cap.val = density (coefficients branch) ∧
      cap.val ≤ densityNumerator + 1
  | .Err _ => True

theorem geometry_density_total (branch : Branch) (index : Std.Usize)
    (valid : Valid (coefficients branch)) :
    ∃ reply, free_surface.camera.geometry_density branch index = ok reply ∧ GeometryMeaning branch reply := by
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
  obtain ⟨diagonal, diagonalCall, diagonalLower, diagonalUpper⟩ :=
    product_bounds_total (coefficient branch 0) (coefficient branch 3) (valid 0) (valid 3)
  obtain ⟨offDiagonal, offDiagonalCall, offDiagonalLower, offDiagonalUpper⟩ :=
    product_bounds_total (coefficient branch 1) (coefficient branch 2) (valid 1) (valid 2)
  have d0 : Array.index_usize diagonal 0#usize = ok (arrayWord diagonal 0) :=
    array_read_two diagonal 0#usize (by decide)
  have d1 : Array.index_usize diagonal 1#usize = ok (arrayWord diagonal 1) :=
    array_read_two diagonal 1#usize (by decide)
  have o0 : Array.index_usize offDiagonal 0#usize = ok (arrayWord offDiagonal 0) :=
    array_read_two offDiagonal 0#usize (by decide)
  have o1 : Array.index_usize offDiagonal 1#usize = ok (arrayWord offDiagonal 1) :=
    array_read_two offDiagonal 1#usize (by decide)
  have lowerRaw : (arrayWord diagonal 0).val - (arrayWord offDiagonal 1).val =
      determinantLower (coefficients branch) := by
    rw [diagonalLower, offDiagonalUpper]
    rfl
  have upperRaw : (arrayWord diagonal 1).val - (arrayWord offDiagonal 0).val =
      determinantUpper (coefficients branch) := by
    rw [diagonalUpper, offDiagonalLower]
    rfl
  have detBounds := determinant_bounds valid
  obtain ⟨lower, lowerCall, lowerValue⟩ := small_sub_total (arrayWord diagonal 0) (arrayWord offDiagonal 1)
    (by rw [lowerRaw]; norm_num [scale] at detBounds; omega)
    (by rw [lowerRaw]; norm_num [scale] at detBounds; omega)
  obtain ⟨upper, upperCall, upperValue⟩ := small_sub_total (arrayWord diagonal 1) (arrayWord offDiagonal 0)
    (by rw [upperRaw]; norm_num [scale] at detBounds; omega)
    (by rw [upperRaw]; norm_num [scale] at detBounds; omega)
  have lowerMeaning : lower.val = determinantLower (coefficients branch) := lowerValue.trans lowerRaw
  have upperMeaning : upper.val = determinantUpper (coefficients branch) := upperValue.trans upperRaw
  simp only [free_surface.camera.geometry_density, c0, c1, c2, c3, c4, c5,
    diagonalCall, offDiagonalCall, d0, d1, o0, o1, lowerCall, upperCall, bind_tc_ok]
  by_cases positive : lower > 0#i128
  · have positiveValue : 0 < lower.val := by scalar_tac
    let floor := IScalar.hcast .U128 lower
    have cast : (floor.val : ℤ) = lower.val := by
      simpa only [floor, lift, spec_ok] using
        (IScalar.hcast_inBounds_spec .U128 lower ⟨by omega, by have := lower.hBounds; scalar_tac⟩)
    have floorPositive : 0 < floor.val := by omega
    have floorMeaning : floor.val = determinantFloor (coefficients branch) := by
      unfold determinantFloor
      rw [if_pos (by omega)]
      omega
    obtain ⟨reply, called, meaning⟩ := density_tail_total branch index floor valid floorPositive
    refine ⟨reply, ?_, ?_⟩
    · simp only [if_pos positive, lift, bind_tc_ok]
      change densityTail _ _ _ _ _ _ index floor = ok reply
      exact called
    · cases reply with
      | Err error => trivial
      | Ok cap =>
        exact ⟨⟨Or.inl (by omega), meaning.1, meaning.2.1⟩,
          by simpa only [density, floorMeaning] using meaning.2.2.1, meaning.2.2.2⟩
  · by_cases negative : upper < 0#i128
    · have negativeValue : upper.val < 0 := by scalar_tac
      obtain ⟨negated, negatedCall, negatedValue⟩ := spec_imp_exists
        (IScalar.neg_step upper (by norm_num [scale] at detBounds; scalar_tac))
      let floor := IScalar.hcast .U128 negated
      have cast : (floor.val : ℤ) = negated.val := by
        simpa only [floor, lift, spec_ok] using
          (IScalar.hcast_inBounds_spec .U128 negated ⟨by omega, by have := negated.hBounds; scalar_tac⟩)
      have floorPositive : 0 < floor.val := by omega
      have notPositive : ¬0 < determinantLower (coefficients branch) := by scalar_tac
      have floorMeaning : floor.val = determinantFloor (coefficients branch) := by
        unfold determinantFloor
        rw [if_neg notPositive]
        omega
      obtain ⟨reply, called, meaning⟩ := density_tail_total branch index floor valid floorPositive
      refine ⟨reply, ?_, ?_⟩
      · simp only [if_neg positive, if_pos negative, HNeg.hNeg, negatedCall, bind_tc_ok, lift]
        change densityTail _ _ _ _ _ _ index floor = ok reply
        exact called
      · cases reply with
        | Err error => trivial
        | Ok cap =>
          exact ⟨⟨Or.inr (by omega), meaning.1, meaning.2.1⟩,
            by simpa only [density, floorMeaning] using meaning.2.2.1, meaning.2.2.2⟩
    · simp only [if_neg positive, if_neg negative]
      exact ⟨_, rfl, trivial⟩

end Navier.FreeSurface.CameraSource
