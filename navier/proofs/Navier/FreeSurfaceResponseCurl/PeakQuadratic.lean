import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact absolute extrema of a quadratic on the closed unit cell. -/

namespace Navier.FreeSurfaceResponseCurl.TimePeak

set_option autoImplicit false
set_option warningAsError true

structure Quadratic where
  constant : ℚ
  linear : ℚ
  quadratic : ℚ

namespace Quadratic

def ofSamples (first middle last : ℚ) : Quadratic where
  constant := first
  linear := 4 * middle - 3 * first - last
  quadratic := 2 * (first + last - 2 * middle)

def eval (q : Quadratic) (theta : ℚ) : ℚ :=
  q.constant + q.linear * theta + q.quadratic * theta ^ 2

noncomputable def evalReal (q : Quadratic) (theta : ℝ) : ℝ :=
  q.constant + q.linear * theta + q.quadratic * theta ^ 2

@[simp] theorem cast_eval (q : Quadratic) (theta : ℚ) :
    (q.eval theta : ℝ) = q.evalReal theta := by
  simp [eval, evalReal]

/-- Clamping outside the cell repeats an endpoint. A zero quadratic term also
repeats the left endpoint, since rational division by zero returns zero. -/
def stationaryTime (q : Quadratic) : ℚ :=
  max 0 (min 1 (-q.linear / (2 * q.quadratic)))

theorem stationaryTime_mem (q : Quadratic) : q.stationaryTime ∈ Set.Icc (0 : ℚ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def absPeak (q : Quadratic) : ℚ :=
  max |q.eval 0| (max |q.eval 1| |q.eval q.stationaryTime|)

private theorem abs_le_of_between {x left right bound : ℝ}
    (within : left ≤ x ∧ x ≤ right ∨ right ≤ x ∧ x ≤ left)
    (leftBound : |left| ≤ bound) (rightBound : |right| ≤ bound) : |x| ≤ bound := by
  obtain ⟨leftLower, leftUpper⟩ := abs_le.mp leftBound
  obtain ⟨rightLower, rightUpper⟩ := abs_le.mp rightBound
  rcases within with ⟨lower, upper⟩ | ⟨lower, upper⟩
  · exact abs_le.mpr ⟨leftLower.trans lower, upper.trans rightUpper⟩
  · exact abs_le.mpr ⟨rightLower.trans lower, upper.trans leftUpper⟩

private theorem clamp_distance (center theta : ℝ) (inside : theta ∈ Set.Icc (0 : ℝ) 1) :
    (max 0 (min 1 center) - center) ^ 2 ≤ (theta - center) ^ 2 := by
  by_cases left : center ≤ 0
  · rw [min_eq_right (left.trans zero_le_one), max_eq_left left]
    exact (sq_le_sq₀ (sub_nonneg.mpr left) (sub_nonneg.mpr (left.trans inside.1))).mpr
      (sub_le_sub_right inside.1 center)
  by_cases right : 1 ≤ center
  · rw [min_eq_left right, max_eq_right zero_le_one]
    have bound := (sq_le_sq₀ (sub_nonneg.mpr right)
      (sub_nonneg.mpr (inside.2.trans right))).mpr (sub_le_sub_left inside.2 center)
    simpa only [sub_sq_comm 1 center, sub_sq_comm theta center] using bound
  rw [min_eq_right (le_of_not_ge right), max_eq_right (le_of_not_ge left), sub_self, zero_pow (by decide)]
  exact sq_nonneg _

private theorem endpoint_distance (center theta : ℝ) (inside : theta ∈ Set.Icc (0 : ℝ) 1) :
    ∃ edge : ℚ, (edge = 0 ∨ edge = 1) ∧ (theta - center) ^ 2 ≤ ((edge : ℝ) - center) ^ 2 := by
  by_cases left : theta ≤ center
  · refine ⟨0, Or.inl rfl, ?_⟩
    have bound := (sq_le_sq₀ (sub_nonneg.mpr left)
      (sub_nonneg.mpr (inside.1.trans left))).mpr (sub_le_sub_left inside.1 center)
    simpa only [Rat.cast_zero, sub_sq_comm theta center, sub_sq_comm 0 center] using bound
  · exact ⟨1, Or.inr rfl, by
      rw [Rat.cast_one]
      exact (sq_le_sq₀ (sub_nonneg.mpr (le_of_not_ge left))
        (sub_nonneg.mpr ((le_of_not_ge left).trans inside.2))).mpr (sub_le_sub_right inside.2 center)⟩

private theorem affine_between (q : Quadratic) (zero : (q.quadratic : ℝ) = 0)
    (theta : ℝ) (inside : theta ∈ Set.Icc (0 : ℝ) 1) :
    q.evalReal 0 ≤ q.evalReal theta ∧ q.evalReal theta ≤ q.evalReal 1 ∨
      q.evalReal 1 ≤ q.evalReal theta ∧ q.evalReal theta ≤ q.evalReal 0 := by
  simp only [evalReal, zero, zero_mul, add_zero]
  rcases le_total 0 (q.linear : ℝ) with sign | sign
  · exact Or.inl ⟨add_le_add_right (mul_le_mul_of_nonneg_left inside.1 sign) _,
      add_le_add_right (mul_le_mul_of_nonneg_left inside.2 sign) _⟩
  · exact Or.inr ⟨add_le_add_right (mul_le_mul_of_nonpos_left inside.2 sign) _,
      add_le_add_right (mul_le_mul_of_nonpos_left inside.1 sign) _⟩

/-- Every real time is bounded by the maximum of the three rational checks. -/
theorem abs_evalReal_le (q : Quadratic) (theta : ℝ) (inside : theta ∈ Set.Icc (0 : ℝ) 1) :
    |q.evalReal theta| ≤ (q.absPeak : ℝ) := by
  have castPeak : (q.absPeak : ℝ) =
      max |q.evalReal 0| (max |q.evalReal 1| |q.evalReal q.stationaryTime|) := by
    simp [absPeak, Rat.cast_max]
  have first : |q.evalReal 0| ≤ (q.absPeak : ℝ) := by
    rw [castPeak]
    exact le_max_left _ _
  have last : |q.evalReal 1| ≤ (q.absPeak : ℝ) := by
    rw [castPeak]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have stationary : |q.evalReal q.stationaryTime| ≤ (q.absPeak : ℝ) := by
    rw [castPeak]
    exact (le_max_right _ _).trans (le_max_right _ _)
  by_cases zero : (q.quadratic : ℝ) = 0
  · exact abs_le_of_between (affine_between q zero theta inside) first last
  let center : ℝ := -(q.linear : ℝ) / (2 * (q.quadratic : ℝ))
  have center_eq : (q.stationaryTime : ℝ) = max 0 (min 1 center) := by
    simp [stationaryTime, center, Rat.cast_max, Rat.cast_min]
  have completedSquare (t : ℝ) :
      q.evalReal t = q.evalReal center + (q.quadratic : ℝ) * (t - center) ^ 2 := by
    simp only [evalReal, center]
    field_simp [zero]
    ring
  obtain ⟨edge, atEdge, far⟩ := endpoint_distance center theta inside
  have near : ((q.stationaryTime : ℝ) - center) ^ 2 ≤ (theta - center) ^ 2 :=
    center_eq ▸ clamp_distance center theta inside
  have edgeBound : |q.evalReal edge| ≤ (q.absPeak : ℝ) := by
    rcases atEdge with rfl | rfl
    · simpa only [Rat.cast_zero] using first
    · simpa only [Rat.cast_one] using last
  apply abs_le_of_between (left := q.evalReal q.stationaryTime) (right := q.evalReal edge)
    ?_ stationary edgeBound
  rw [completedSquare q.stationaryTime, completedSquare theta, completedSquare edge]
  rcases le_total 0 (q.quadratic : ℝ) with sign | sign
  · exact Or.inl ⟨add_le_add_right (mul_le_mul_of_nonneg_left near sign) _,
      add_le_add_right (mul_le_mul_of_nonneg_left far sign) _⟩
  · exact Or.inr ⟨add_le_add_right (mul_le_mul_of_nonpos_left far sign) _,
      add_le_add_right (mul_le_mul_of_nonpos_left near sign) _⟩

theorem absPeak_attained (q : Quadratic) : ∃ theta : ℚ,
    (theta = 0 ∨ theta = 1 ∨ theta = q.stationaryTime) ∧ q.absPeak = |q.eval theta| := by
  unfold absPeak
  by_cases first : max |q.eval 1| |q.eval q.stationaryTime| ≤ |q.eval 0|
  · exact ⟨0, Or.inl rfl, max_eq_left first⟩
  rw [max_eq_right (le_of_not_ge first)]
  by_cases last : |q.eval q.stationaryTime| ≤ |q.eval 1|
  · exact ⟨1, Or.inr (Or.inl rfl), max_eq_left last⟩
  exact ⟨q.stationaryTime, Or.inr (Or.inr rfl), max_eq_right (le_of_not_ge last)⟩

/-- The checked nodes have magnitudes `1`, `1`, `1/2`, but the interior
maximum reaches `17/16` at one quarter of the cell. -/
theorem sampled_within_can_hide_excursion :
    let q := ofSamples 1 1 (1 / 2)
    |q.eval 0| ≤ 1 ∧ |q.eval (1 / 2)| ≤ 1 ∧ |q.eval 1| ≤ 1 ∧
      q.stationaryTime = 1 / 4 ∧ 1 < |q.eval q.stationaryTime| := by
  norm_num [ofSamples, eval, stationaryTime, max_def, min_def, abs_of_nonneg]

end Quadratic
end Navier.FreeSurfaceResponseCurl.TimePeak
