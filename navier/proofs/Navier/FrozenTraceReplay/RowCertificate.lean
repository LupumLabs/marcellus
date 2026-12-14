import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact row and offset certificates for frozen affine observations on the unit cube. -/

namespace Navier.FrozenTraceReplay

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

structure AffineRow (K ι : Type*) where
  coefficient : ι → K
  offset : K

namespace AffineRow

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

def eval (row : AffineRow K ι) (input : ι → K) : K :=
  (∑ i, row.coefficient i * input i) + row.offset

def error (row approximation : AffineRow K ι) : K :=
  (∑ i, |row.coefficient i - approximation.coefficient i|) + |row.offset - approximation.offset|

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_sub (row approximation : AffineRow K ι) (input : ι → K) :
    row.eval input - approximation.eval input =
      (∑ i, (row.coefficient i - approximation.coefficient i) * input i) +
        (row.offset - approximation.offset) := by
  simp only [eval, sub_mul, Finset.sum_sub_distrib]
  ring

theorem abs_eval_sub_le_error (row approximation : AffineRow K ι) {input : ι → K}
    (cube : ∀ i, |input i| ≤ 1) : |row.eval input - approximation.eval input| ≤ row.error approximation := by
  rw [row.eval_sub]
  have linear : |∑ i, (row.coefficient i - approximation.coefficient i) * input i| ≤
      ∑ i, |row.coefficient i - approximation.coefficient i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (cube i)
  exact (abs_add_le _ _).trans (add_le_add linear le_rfl)

private def maximizingSign (x : K) : K := if 0 ≤ x then 1 else -1

private theorem maximizingSign_abs (x : K) : |maximizingSign x| = 1 := by
  unfold maximizingSign
  split_ifs <;> simp

private theorem mul_maximizingSign (x : K) : x * maximizingSign x = |x| := by
  unfold maximizingSign
  split_ifs with hx
  · rw [mul_one, abs_of_nonneg hx]
  · rw [mul_neg, mul_one, abs_of_neg (lt_of_not_ge hx)]

private theorem maximizingSign_mul_abs (x : K) : maximizingSign x * |x| = x := by
  unfold maximizingSign
  split_ifs with hx
  · rw [one_mul, abs_of_nonneg hx]
  · rw [neg_mul, one_mul, abs_of_neg (lt_of_not_ge hx), neg_neg]

/-- A cube vertex aligns the linear error with the sign of the offset error. -/
theorem exists_cube_attains_error (row approximation : AffineRow K ι) :
    ∃ input : ι → K, (∀ i, |input i| ≤ 1) ∧
      |row.eval input - approximation.eval input| = row.error approximation := by
  let off := row.offset - approximation.offset
  let diff (i : ι) := row.coefficient i - approximation.coefficient i
  let input (i : ι) := maximizingSign off * maximizingSign (diff i)
  have vertex (i : ι) : |input i| = 1 := by
    simp only [input, abs_mul, maximizingSign_abs, mul_one]
  have term (i : ι) : diff i * input i = maximizingSign off * |diff i| := by
    change diff i * (maximizingSign off * maximizingSign (diff i)) = _
    rw [mul_left_comm, mul_maximizingSign]
  have exactEval : row.eval input - approximation.eval input =
      maximizingSign off * row.error approximation := by
    rw [row.eval_sub]
    change (∑ i, diff i * input i) + off = maximizingSign off * ((∑ i, |diff i|) + |off|)
    simp only [term, Finset.mul_sum, mul_add, maximizingSign_mul_abs]
  have radius : 0 ≤ row.error approximation :=
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  exact ⟨input, fun i => (vertex i).le, by rw [exactEval, abs_mul, maximizingSign_abs, one_mul,
    abs_of_nonneg radius]⟩

theorem error_le_iff_cube (row approximation : AffineRow K ι) (radius : K) :
    row.error approximation ≤ radius ↔
      ∀ input : ι → K, (∀ i, |input i| ≤ 1) → |row.eval input - approximation.eval input| ≤ radius := by
  constructor
  · exact fun bound _ cube => (row.abs_eval_sub_le_error approximation cube).trans bound
  · intro bound
    obtain ⟨input, cube, attained⟩ := row.exists_cube_attains_error approximation
    exact attained ▸ bound input cube

/-- A readout shared by two traces needs at least half their affine separation in error budget. -/
theorem common_readout_error_bound (first second : AffineRow K ι) (readout : (ι → K) → K)
    {radius : K}
    (firstBound : ∀ input, (∀ i, |input i| ≤ 1) → |first.eval input - readout input| ≤ radius)
    (secondBound : ∀ input, (∀ i, |input i| ≤ 1) → |second.eval input - readout input| ≤ radius) :
    first.error second ≤ 2 * radius := by
  apply (error_le_iff_cube _ _ _).2
  intro input cube
  have opposite := secondBound input cube
  rw [abs_sub_comm (second.eval input) (readout input)] at opposite
  rw [show first.eval input - second.eval input =
    (first.eval input - readout input) + (readout input - second.eval input) by ring, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (firstBound input cube) opposite)

def interpolate (start finish : AffineRow K ι) (fraction : K) : AffineRow K ι where
  coefficient i := (1 - fraction) * start.coefficient i + fraction * finish.coefficient i
  offset := (1 - fraction) * start.offset + fraction * finish.offset

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_interpolate (start finish : AffineRow K ι) (fraction : K) (input : ι → K) :
    (start.interpolate finish fraction).eval input =
      (1 - fraction) * start.eval input + fraction * finish.eval input := by
  simp only [eval, interpolate, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  ring

/-- The same elapsed fraction interpolates both the true and approximate trace rows and offsets. -/
theorem interpolate_error_le (start finish startApprox finishApprox : AffineRow K ι)
    {fraction : K} (nonnegative : 0 ≤ fraction) (atMostOne : fraction ≤ 1) :
    (start.interpolate finish fraction).error (startApprox.interpolate finishApprox fraction) ≤
      (1 - fraction) * start.error startApprox + fraction * finish.error finishApprox := by
  apply (error_le_iff_cube _ _ _).2
  intro input cube
  rw [eval_interpolate, eval_interpolate]
  have mix := show
      (1 - fraction) * start.eval input + fraction * finish.eval input -
        ((1 - fraction) * startApprox.eval input + fraction * finishApprox.eval input) =
      (1 - fraction) * (start.eval input - startApprox.eval input) +
        fraction * (finish.eval input - finishApprox.eval input) by ring
  rw [mix]
  refine (abs_add_le _ _).trans ?_
  have complement := sub_nonneg.mpr atMostOne
  simp only [abs_mul, abs_of_nonneg complement, abs_of_nonneg nonnegative]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (start.abs_eval_sub_le_error startApprox cube) complement)
    (mul_le_mul_of_nonneg_left (finish.abs_eval_sub_le_error finishApprox cube) nonnegative)

/-- The only input-dependent coordinates are the measurements by the admitted anchor rows. -/
def summarize {κ : Type*} (basis : κ → ι → K) (input : ι → K) : κ → K :=
  fun a => ∑ i, basis a i * input i

def fromSummary {κ : Type*} [Fintype κ] (readout : AffineRow K κ) (basis : κ → ι → K) :
    AffineRow K ι :=
  ⟨fun i => ∑ a, readout.coefficient a * basis a i, readout.offset⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_fromSummary {κ : Type*} [Fintype κ] (readout : AffineRow K κ)
    (basis : κ → ι → K) (input : ι → K) :
    (readout.fromSummary basis).eval input = readout.eval (summarize basis input) := by
  simp only [eval, fromSummary, summarize, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- The readout one-norm amplifies componentwise storage error. The offset cancels. -/
theorem abs_eval_sub_le_coordinates (readout : AffineRow K ι) {exact stored : ι → K}
    {radius : K} (within : ∀ i, |exact i - stored i| ≤ radius) :
    |readout.eval exact - readout.eval stored| ≤ (∑ i, |readout.coefficient i|) * radius := by
  have difference : readout.eval exact - readout.eval stored =
      ∑ i, readout.coefficient i * (exact i - stored i) := by
    simp only [eval, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [difference, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (within i) (abs_nonneg _)

def toReal (row : AffineRow ℚ ι) : AffineRow ℝ ι :=
  ⟨fun i => row.coefficient i, row.offset⟩

theorem error_toReal (row approximation : AffineRow ℚ ι) :
    row.toReal.error approximation.toReal = (row.error approximation : ℝ) := by
  simp only [error, toReal, Rat.cast_add, Rat.cast_sum, Rat.cast_abs, Rat.cast_sub]

omit [Fintype ι] in
theorem fromSummary_toReal {κ : Type*} [Fintype κ] (readout : AffineRow ℚ κ) (basis : κ → ι → ℚ) :
    (readout.fromSummary basis).toReal = readout.toReal.fromSummary (fun a i => (basis a i : ℝ)) := by
  simp only [fromSummary, toReal, Rat.cast_sum, Rat.cast_mul]

/-- Dense rational replay of a prescribed affine approximation. -/
def check (row approximation : AffineRow ℚ ι) (radius : ℚ) : Bool :=
  decide (row.error approximation ≤ radius)

theorem check_iff_real_cube (row approximation : AffineRow ℚ ι) (radius : ℚ) :
    row.check approximation radius = true ↔
      ∀ input : ι → ℝ, (∀ i, |input i| ≤ 1) →
        |row.toReal.eval input - approximation.toReal.eval input| ≤ (radius : ℝ) := by
  rw [← error_le_iff_cube, error_toReal, Rat.cast_le]
  simp [check]

theorem check_summary_iff_real_cube {κ : Type*} [Fintype κ] (row : AffineRow ℚ ι)
    (readout : AffineRow ℚ κ) (basis : κ → ι → ℚ) (radius : ℚ) :
    row.check (readout.fromSummary basis) radius = true ↔
      ∀ input : ι → ℝ, (∀ i, |input i| ≤ 1) →
        |row.toReal.eval input - readout.toReal.eval (summarize (fun a i => (basis a i : ℝ)) input)| ≤
          (radius : ℝ) := by
  simp only [check_iff_real_cube, fromSummary_toReal, eval_fromSummary]

theorem matching_row_rejects_wrong_offset :
    (⟨fun (_ : Fin 1) => (2 : ℚ), 1⟩ : AffineRow ℚ (Fin 1)).check
      ⟨fun _ => 2, 0⟩ (1 / 2) = false := by decide +kernel

end AffineRow

end Navier.FrozenTraceReplay
