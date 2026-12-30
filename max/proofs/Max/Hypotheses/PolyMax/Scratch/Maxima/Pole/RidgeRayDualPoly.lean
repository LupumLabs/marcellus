import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRay
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # A two-variable support polynomial for two observations

For lower and upper observations x < y, let t be the ratio of upper to
lower distance to a given source. Let v be t times the ratio of the two
vertical displacements. Far sources have 0 ≤ v ≤ 1 and v ≥ (x/y)t. The
boundary v = 1 also sees every axial near source above y.

The two-point Hessian and gradient comparison reduces to bounding E on
this triangle. The key differential alternative is that E cannot be
stationary in t and nondecreasing in v except at (1,1). We prove the
polynomial sign by positive substitutions on both sides of t = 1.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualPoly

set_option autoImplicit false
noncomputable section

variable {a t v : ℝ}

def f (t : ℝ) := t + 1 / (t + 1)

def df (t : ℝ) := 1 - 1 / (t + 1) ^ 2

/-- The normalized contribution to be bounded above by its value at each mark. -/
def E (a t v : ℝ) :=
  (a * t ^ 2 + v * t + (1 - a) * v ^ 2) * f t - 3 * a * v ^ 2 * t ^ 3 + 3 * a - 3

/-- Derivative in the first source coordinate. -/
def horizontal (a t v : ℝ) :=
  (2 * a * t + v) * f t + (a * t ^ 2 + v * t + (1 - a) * v ^ 2) * df t -
    9 * a * v ^ 2 * t ^ 2

/-- Derivative in the second source coordinate. -/
def vertical (a t v : ℝ) := (t + 2 * v * (1 - a)) * f t - 6 * a * v * t ^ 3

theorem hf (ht : 0 ≤ t) : HasDerivAt f (df t) t := by
  have h := hasDerivAt_id' t
  convert! h.fun_add ((hasDerivAt_const t (1 : ℝ)).fun_div (h.add_const 1)
    (by positivity)) using 1
  unfold df
  ring

theorem hh (a v : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun u => E a u v) (horizontal a t v) t := by
  have h := hasDerivAt_id' t
  convert! (((((((h.fun_pow 2).const_mul a).fun_add (h.const_mul v)).add_const
    ((1 - a) * v ^ 2)).fun_mul (hf ht)).fun_sub
      ((h.fun_pow 3).const_mul (3 * a * v ^ 2))).add_const (3 * a)).sub_const 3 using 1
  unfold horizontal
  ring

theorem hv (a t v : ℝ) : HasDerivAt (E a t) (vertical a t v) v := by
  have h := hasDerivAt_id' v
  have dg := (((h.mul_const t).const_add (a * t ^ 2)).fun_add
    ((h.fun_pow 2).const_mul (1 - a))).mul_const (f t)
  have dw := ((h.fun_pow 2).const_mul (3 * a)).mul_const (t ^ 3)
  convert! ((dg.fun_sub dw).add_const (3 * a)).sub_const 3 using 1
  unfold vertical
  ring

/-- Eliminate the weight a between the two derivatives. -/
private def determinant (t v : ℝ) :=
  2 * v * (f t + 3 * t ^ 3) * (v * f t + (v * t + v ^ 2) * df t) +
    (t + 2 * v) * f t * (2 * t * f t + (t ^ 2 - v ^ 2) * df t - 9 * v ^ 2 * t ^ 2)

set_option maxHeartbeats 800000 in
private theorem large {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    0 < determinant (1 + p) (1 / (1 + z)) := by
  unfold determinant f df
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 800000 in
private theorem small {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) :
    0 < determinant (1 / (1 + p)) (1 / (1 + z)) := by
  unfold determinant f df
  field_simp
  ring_nf
  positivity

private theorem middle {z : ℝ} (hz : 0 < z) : 0 < determinant 1 (1 / (1 + z)) := by
  unfold determinant f df
  field_simp
  ring_nf
  positivity

private theorem reciprocal (ht : 0 < t) (le : t ≤ 1) :
    0 ≤ 1 / t - 1 ∧ 1 / (1 + (1 / t - 1)) = t := by
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ ht).mpr (by simpa using le)),
    by rw [add_sub_cancel,one_div_one_div]⟩

private theorem positive (ht : 0 < t) (hv : 0 < v) (le : v ≤ 1) (ne : (t,v) ≠ (1,1)) :
    0 < determinant t v := by
  obtain ⟨hz,ez⟩ := reciprocal hv le
  rcases lt_trichotomy t 1 with lt | rfl | gt
  · have hp : 0 < 1 / t - 1 := sub_pos.mpr ((lt_div_iff₀ ht).mpr (by simpa using lt))
    simpa only [(reciprocal ht lt.le).2,ez] using small hp hz
  · have lt := lt_of_le_of_ne le fun eq => ne (by rw [eq])
    have hp : 0 < 1 / v - 1 := sub_pos.mpr ((lt_div_iff₀ hv).mpr (by simpa using lt))
    simpa only [ez] using middle hp
  have hp := sub_pos.mpr gt
  simpa only [add_sub_cancel,one_div_one_div] using large hp hz

/-- Away from (1,1), a nonnegative derivative in v forces strict growth in t. -/
theorem rise (ha : 0 < a) (ht : 0 < t) (hv : 0 < v) (le : v ≤ 1)
    (ne : (t,v) ≠ (1,1)) (up : 0 ≤ vertical a t v) : 0 < horizontal a t v := by
  have hf : 0 < f t := by unfold f; positivity
  have hd : 0 ≤ df t := by
    rw [df, sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have pos := mul_pos ha (positive ht hv le ne)
  have add := mul_nonneg (show 0 ≤ v * f t + (v * t + v ^ 2) * df t by positivity) up
  apply pos_of_mul_pos_right _ (show 0 ≤ (t + 2 * v) * f t by positivity)
  refine (add_pos_of_pos_of_nonneg pos add).trans_eq ?_
  unfold determinant vertical horizontal
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualPoly
