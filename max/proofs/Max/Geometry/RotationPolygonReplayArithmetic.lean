import Max.Geometry.RotationPolygonReplayGeometry

/-! Exact signed coordinates and checked transport from the captured row accumulator. -/

namespace Max.RotationPolygonReplay

open Aeneas Aeneas.Std Result
open AttenuatedPolygonCertificate (damping transform)
open MaxRotationPolygonSource.rotation_polygon
open MaxRotationPolygonSource.rotation_polygon.replay
open MaxRotationPolygonSource.rotation_polygon.words
open RotationPolygonWords

set_option autoImplicit false

def coordinateValue (coordinate : CoordinateSum) : ℚ :=
  railValue (wideValue coordinate.positive) (wideValue coordinate.negative)

@[simp] theorem coordinateValue_zero : coordinateValue CoordinateSum.ZERO = 0 := by
  simp [CoordinateSum.ZERO, coordinateValue, railValue]

private theorem coordinate_scale (before after : CoordinateSum) (factor : PolygonWord)
    (run : before.scale factor = ok (some after)) :
    coordinateValue after = coordinateValue before * (wordValue factor : ℚ) := by
  unfold CoordinateSum.scale at run
  obtain ⟨positive, hp, run⟩ := checked_option_success run (by simp)
  obtain ⟨negative, hn, run⟩ := checked_option_success run (by simp)
  simp only [ok.injEq, Option.some.injEq] at run
  subst after
  simp only [coordinateValue, railValue, mul_sound _ _ _ hp, mul_sound _ _ _ hn, Nat.cast_mul]
  ring

private theorem coordinate_extend (before after : CoordinateSum) (scale : Wide)
    (coordinate : PolygonInteger) (run : before.extend scale coordinate = ok (some after)) :
    coordinateValue after = coordinateValue before + (wideValue scale : ℚ) * (integerValue coordinate : ℚ) := by
  unfold CoordinateSum.extend at run
  obtain ⟨term, termRun, run⟩ := checked_option_success run (by simp)
  have termValue := mul_sound _ _ _ termRun
  cases sign : coordinate.negative
  · simp only [sign, Bool.false_eq_true, if_false] at run
    obtain ⟨positive, hp, run⟩ := checked_option_success run (by simp)
    simp only [ok.injEq, Option.some.injEq] at run
    subst after
    simp only [coordinateValue, railValue, add_sound _ _ _ hp, termValue,
      Nat.cast_add, Nat.cast_mul, integerValue, signedMagnitude, sign, Bool.false_eq_true,
      if_false, Int.cast_natCast]
    ring
  · simp only [sign, if_true] at run
    obtain ⟨negative, hn, run⟩ := checked_option_success run (by simp)
    simp only [ok.injEq, Option.some.injEq] at run
    subst after
    simp only [coordinateValue, railValue, add_sound _ _ _ hn, termValue,
      Nat.cast_add, Nat.cast_mul, integerValue, signedMagnitude, sign, if_true,
      Int.cast_neg, Int.cast_natCast]
    ring

private theorem coordinate_matches (left right : CoordinateSum)
    (run : left.matches right = ok (some true)) : coordinateValue left = coordinateValue right := by
  unfold CoordinateSum.matches at run
  obtain ⟨a, ha, run⟩ := checked_option_success run (by simp)
  obtain ⟨b, hb, run⟩ := checked_option_success run (by simp)
  simp only [equal_spec, bind_tc_ok, ok.injEq, Option.some.injEq, decide_eq_true_eq] at run
  rw [add_sound _ _ _ ha, add_sound _ _ _ hb] at run
  have crossed : (wideValue left.positive : ℚ) + (wideValue right.negative : ℚ) =
      (wideValue right.positive : ℚ) + (wideValue left.negative : ℚ) := by exact_mod_cast run
  unfold coordinateValue railValue
  linarith only [crossed]

theorem row_sum_push_sound (before after : RowSum) (vertex : PolygonVertex) (numerator : PolygonWord)
    (hD : 0 < wideValue before.denominator) (hd : 0 < wordValue vertex.denominator)
    (run : before.push vertex numerator = ok (some after)) :
    wideValue after.denominator = wideValue before.denominator * wordValue vertex.denominator ∧
    wideValue after.weight = wideValue before.weight + wordValue numerator ∧
    coordinateValue after.x / (wideValue after.denominator : ℚ) =
      coordinateValue before.x / (wideValue before.denominator : ℚ) + (wordValue numerator : ℚ) * (vertexValue vertex).1 ∧
    coordinateValue after.y / (wideValue after.denominator : ℚ) =
      coordinateValue before.y / (wideValue before.denominator : ℚ) + (wordValue numerator : ℚ) * (vertexValue vertex).2 := by
  obtain ⟨weightWord, weightWordRun, weightWordValue⟩ := from_word_spec numerator
  simp only [RowSum.push, weightWordRun, bind_tc_ok] at run
  obtain ⟨denominator, denominatorRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨weight, weightRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨scale, scaleRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨x, xScale, run⟩ := checked_option_success run (by simp)
  obtain ⟨newX, xExtend, run⟩ := checked_option_success run (by simp)
  obtain ⟨y, yScale, run⟩ := checked_option_success run (by simp)
  obtain ⟨newY, yExtend, run⟩ := checked_option_success run (by simp)
  simp only [ok.injEq, Option.some.injEq] at run
  subst after
  have dValue := mul_sound _ _ _ denominatorRun
  have wValue := add_sound _ _ _ weightRun
  have scaleValue := mul_sound _ _ _ scaleRun
  refine ⟨dValue, weightWordValue ▸ wValue, ?_, ?_⟩
  · dsimp only
    rw [coordinate_extend _ _ _ _ xExtend, coordinate_scale _ _ _ xScale, scaleValue, dValue,
      Nat.cast_mul]
    exact update_affine _ _ _ _ _ hD hd
  · dsimp only
    rw [coordinate_extend _ _ _ _ yExtend, coordinate_scale _ _ _ yScale, scaleValue, dValue,
      Nat.cast_mul]
    exact update_affine _ _ _ _ _ hD hd

private theorem rotation_component_sound (scale : Wide) (a b : PolygonInteger) (out : CoordinateSum)
    (run : rotation_component scale a b = ok (some out)) :
    coordinateValue out = (wideValue scale : ℚ) * (3 * (integerValue a : ℚ) + 4 * (integerValue b : ℚ)) := by
  obtain ⟨threeWord, threeRun, threeValue⟩ := from_u64_spec 3#u64
  obtain ⟨fourWord, fourRun, fourValue⟩ := from_u64_spec 4#u64
  simp only [rotation_component, threeRun, fourRun, bind_tc_ok] at run
  obtain ⟨three, threeMul, run⟩ := checked_option_success run (by simp)
  obtain ⟨four, fourMul, run⟩ := checked_option_success run (by simp)
  obtain ⟨sum, firstTerm, run⟩ := checked_option_success run (by simp)
  rw [coordinate_extend _ _ _ _ run, coordinate_extend _ _ _ _ firstTerm, coordinateValue_zero,
    mul_sound _ _ _ threeMul, mul_sound _ _ _ fourMul, threeValue, fourValue]
  change 0 + (↑(wideValue scale * 3) : ℚ) * (integerValue a : ℚ) +
    (↑(wideValue scale * 4) : ℚ) * (integerValue b : ℚ) = _
  push_cast
  ring

theorem transport_matches_sound (total : RowSum) (source : PolygonVertex) (weightDenominator : PolygonWord)
    (powers : Damping) (b : ℕ) (numerator : powers.numerator.val = 2 ^ b - 1)
    (denominator : powers.rotation_denominator.val = 5 * 2 ^ b)
    (hD : 0 < wideValue total.denominator) (hd : 0 < wordValue source.denominator)
    (hW : 0 < wordValue weightDenominator)
    (run : total.transport_matches source weightDenominator powers = ok (some true)) :
    coordinateValue total.x / (wideValue total.denominator : ℚ) / (wordValue weightDenominator : ℚ) =
      (transform (damping b) (vertexValue source)).1 ∧
    coordinateValue total.y / (wideValue total.denominator : ℚ) / (wordValue weightDenominator : ℚ) =
      (transform (damping b) (vertexValue source)).2 := by
  obtain ⟨n, nRun, nValue⟩ := from_u64_spec powers.numerator
  obtain ⟨d, dRun, dValue⟩ := from_u64_spec powers.rotation_denominator
  simp only [RowSum.transport_matches, nRun, dRun, bind_tc_ok] at run
  obtain ⟨weightScale, weightScaleRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨scale, scaleRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨x, xSource, run⟩ := checked_option_success run (by simp)
  obtain ⟨xScaled, xDamping, run⟩ := checked_option_success run (by simp)
  obtain ⟨targetX, targetXRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨xOk, xMatch, run⟩ := checked_option_success run (by simp)
  have xPass : xOk = true := by
    cases hx : xOk <;> simp_all
  subst xOk
  simp only [if_true] at run
  obtain ⟨y, ySource, run⟩ := checked_option_success run (by simp)
  obtain ⟨yScaled, yDamping, run⟩ := checked_option_success run (by simp)
  obtain ⟨targetY, targetYRun, run⟩ := checked_option_success run (by simp)
  have hx := coordinate_matches _ _ xMatch
  have hy := coordinate_matches _ _ run
  have rn : (wordValue n : ℚ) = (2 : ℚ) ^ b - 1 := by
    rw [nValue, numerator, Nat.cast_sub (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))]
    push_cast
    rfl
  have rd : (wordValue d : ℚ) = 5 * (2 : ℚ) ^ b := by
    rw [dValue, denominator]
    push_cast
    rfl
  have hs : (wideValue scale : ℚ) =
      (wideValue total.denominator : ℚ) * (wordValue weightDenominator : ℚ) * ((2 : ℚ) ^ b - 1) := by
    rw [mul_sound _ _ _ scaleRun, mul_sound _ _ _ weightScaleRun, Nat.cast_mul, Nat.cast_mul, rn]
  rw [coordinate_scale _ _ _ xDamping, coordinate_scale _ _ _ xSource, rd,
    rotation_component_sound _ _ _ _ targetXRun, hs] at hx
  rw [coordinate_scale _ _ _ yDamping, coordinate_scale _ _ _ ySource, rd,
    rotation_component_sound _ _ _ _ targetYRun, hs] at hy
  have hflip : (integerValue {
      negative := decide (source.x.negative ≠ true)
      magnitude := source.x.magnitude } : ℚ) = -(integerValue source.x : ℚ) := by
    cases sign : source.x.negative <;> simp [integerValue, signedMagnitude, sign]
  rw [hflip] at hy
  have crossX : 5 * (2 : ℚ) ^ b * (wordValue source.denominator : ℚ) * coordinateValue total.x =
      ((2 : ℚ) ^ b - 1) * (wideValue total.denominator : ℚ) * (wordValue weightDenominator : ℚ) *
        (3 * (integerValue source.x : ℚ) + 4 * (integerValue source.y : ℚ)) := by
    linear_combination hx
  have crossY : 5 * (2 : ℚ) ^ b * (wordValue source.denominator : ℚ) * coordinateValue total.y =
      ((2 : ℚ) ^ b - 1) * (wideValue total.denominator : ℚ) * (wordValue weightDenominator : ℚ) *
        (-4 * (integerValue source.x : ℚ) + 3 * (integerValue source.y : ℚ)) := by
    linear_combination hy
  constructor
  · rw [affine_of_cross hd hD hW crossX]
    simp only [transform, vertexValue, rationalVertex, add_div, mul_div_assoc]
  · rw [affine_of_cross hd hD hW crossY]
    simp only [transform, vertexValue, rationalVertex, add_div, mul_div_assoc]

end Max.RotationPolygonReplay
