import Navier.SharedPriorContrast.AffineChart

/-! Division-free nonnegativity on the unit segment. Integer coefficients
may be obtained by clearing one positive common denominator. -/

namespace Navier.IntervalPriorContrast.SegmentKernel

open Navier.SharedPriorContrast (ScalarQuadratic)

set_option autoImplicit false

/-- Endpoints are inclusive. Only an upward parabola with its stationary
point strictly inside the segment needs the discriminant check. -/
def check {R : Type*} [CommRing R] [LinearOrder R] (q : ScalarQuadratic R) : Bool :=
  decide (0 ≤ q.constant ∧ 0 ≤ q.constant + q.linear + q.quadratic ∧
    (0 < q.quadratic → -(2 * q.quadratic) < q.linear → q.linear < 0 →
      0 ≤ 4 * q.quadratic * q.constant - q.linear ^ 2))

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem stationary_inside (q : ScalarQuadratic R) (opens : 0 < q.quadratic) :
    (0 < q.stationary ∧ q.stationary < 1) ↔ (-(2 * q.quadratic) < q.linear ∧ q.linear < 0) := by
  have scale : 0 < 2 * q.quadratic := mul_pos (by norm_num) opens
  rw [ScalarQuadratic.stationary, lt_div_iff₀ scale, div_lt_iff₀ scale, zero_mul, one_mul]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

private theorem stationary_nonnegative (q : ScalarQuadratic R) (opens : 0 < q.quadratic) :
    0 ≤ q.eval q.stationary ↔ 0 ≤ 4 * q.quadratic * q.constant - q.linear ^ 2 := by
  have scale : 0 < 4 * q.quadratic := mul_pos (by norm_num) opens
  have value : q.eval q.stationary =
      (4 * q.quadratic * q.constant - q.linear ^ 2) / (4 * q.quadratic) := by
    unfold ScalarQuadratic.eval ScalarQuadratic.stationary
    field_simp [opens.ne']
    ring
  rw [value, le_div_iff₀ scale, zero_mul]

theorem agrees_with_quadratic_check (q : ScalarQuadratic R) :
    check q = true ↔ q.check 0 1 = true := by
  have zero : q.eval 0 = q.constant := by simp [ScalarQuadratic.eval]
  have one : q.eval 1 = q.constant + q.linear + q.quadratic := by simp [ScalarQuadratic.eval]
  simp only [check, ScalarQuadratic.check, decide_eq_true_eq, zero, one, zero_le_one, true_and]
  constructor
  · rintro ⟨left, right, interior⟩
    refine ⟨left, right, fun opens after before => ?_⟩
    obtain ⟨start, stop⟩ := (stationary_inside q opens).1 ⟨after, before⟩
    exact (stationary_nonnegative q opens).2 (interior opens start stop)
  · rintro ⟨left, right, interior⟩
    refine ⟨left, right, fun opens start stop => ?_⟩
    obtain ⟨after, before⟩ := (stationary_inside q opens).2 ⟨start, stop⟩
    exact (stationary_nonnegative q opens).1 (interior opens after before)

theorem check_iff (q : ScalarQuadratic R) :
    check q = true ↔ ∀ t ∈ Set.Icc (0 : R) 1, 0 ≤ q.eval t := by
  rw [agrees_with_quadratic_check, ScalarQuadratic.check_eq_true_iff, and_iff_right zero_le_one]

end OrderedField

/-- A positive common denominator preserves the integer check's meaning
for the original rational quadratic. -/
theorem integer_check_iff (c b a : ℤ) {denominator : ℚ} (positive : 0 < denominator) :
    check (⟨c, b, a⟩ : ScalarQuadratic ℤ) = true ↔
      ∀ t ∈ Set.Icc (0 : ℚ) 1,
        0 ≤ (c : ℚ) / denominator + (b : ℚ) / denominator * t + (a : ℚ) / denominator * t ^ 2 := by
  have castCheck : check (⟨c, b, a⟩ : ScalarQuadratic ℤ) = true ↔
      check (⟨c, b, a⟩ : ScalarQuadratic ℚ) = true := by
    simp only [check, decide_eq_true_eq]
    norm_cast
  rw [castCheck, check_iff]
  have scaled (t : ℚ) :
      (c : ℚ) / denominator + (b : ℚ) / denominator * t + (a : ℚ) / denominator * t ^ 2 =
        (⟨c, b, a⟩ : ScalarQuadratic ℚ).eval t / denominator := by
    simp only [ScalarQuadratic.eval, div_eq_mul_inv]
    ring
  constructor
  · intro checked t inUnit
    rw [scaled t]
    exact div_nonneg (checked t inUnit) positive.le
  · intro checked t inUnit
    have bound := checked t inUnit
    rwa [scaled t, le_div_iff₀ positive, zero_mul] at bound

/-- Both endpoints are strictly positive, but the interior value fails. -/
theorem interior_failure :
    check (⟨1, -6, 6⟩ : ScalarQuadratic ℤ) = false ∧
      0 < (⟨1, -6, 6⟩ : ScalarQuadratic ℚ).eval 0 ∧
      0 < (⟨1, -6, 6⟩ : ScalarQuadratic ℚ).eval 1 := by
  decide +kernel

theorem inclusive_tangency : check (⟨1, -4, 4⟩ : ScalarQuadratic ℤ) = true := by decide +kernel

end Navier.IntervalPriorContrast.SegmentKernel

/-- info: 'Navier.IntervalPriorContrast.SegmentKernel.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.SegmentKernel.check_iff

/-- info: 'Navier.IntervalPriorContrast.SegmentKernel.integer_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.SegmentKernel.integer_check_iff
