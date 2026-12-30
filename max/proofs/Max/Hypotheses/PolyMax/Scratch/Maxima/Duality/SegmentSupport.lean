import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCurves
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCheck

/-! # Supporting the full scalar cost

The curvature polynomial is checked on pairs of basis vectors. Polarization
then controls every linear combination. This makes both free coefficients
available for interpolation at the arbitrary second mark.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentSupport

open SegmentPoly SegmentPack SegmentCalculus SegmentCurves

set_option autoImplicit false
noncomputable section

variable {s t r : ℝ}

theorem U_pos (hr : 0 < r) (ht : 0 < t) : 0 < (U r t).val := by
  simp only [U,A,B,D]
  positivity

theorem V_pos (hr : 0 < r) (ht : 0 < t) : 0 < (V r t).val := by
  simp only [V,C,J,B]
  positivity

/-- Linear combination of the first two interpolation coefficients. -/
def X (r n v t : ℝ) := mix n v (E r t) (F r t)

/-- Linear combination of the second pair. -/
def Y (r n v t : ℝ) := mix n v (L r t) (M r t)

/-- Rational part of the scalar cost of the two angular squares. -/
def rational (r n v t : ℝ) :=
  square (U r t) (X r n v t) + square (V r t) (Y r n v t)

private theorem polar (t n v : ℝ) (p x y : Triple ℝ) :
    form t p (mix n v x y) (mix n v x y) =
    form t p x x * n ^ 2 + 2 * form t p x y * n * v + form t p y y * v ^ 2 := by
  simp only [form,mix]
  ring

theorem curvature (a : Band r) (ht : 0 < t) (n v : ℝ) :
    0 ≤ form t (U r t) (X r n v t) (X r n v t) * (V r t).val ^ 3 +
      form t (V r t) (Y r n v t) (Y r n v t) * (U r t).val ^ 3 := by
  have e : form t (U r t) (X r n v t) (X r n v t) * (V r t).val ^ 3 +
      form t (V r t) (Y r n v t) (Y r n v t) * (U r t).val ^ 3 =
      left r t * n ^ 2 + 2 * mixed r t * n * v + right r t * v ^ 2 := by
    unfold X Y left mixed right
    rw [polar,polar]
    ring
  rw [e]
  apply nonneg_of_mul_nonneg_right _ (SegmentCheck.left_pos a ht)
  have h := mul_nonneg (SegmentCheck.det_pos a ht).le (sq_nonneg v)
  unfold det at h
  linarith only [h,sq_nonneg (left r t * n + mixed r t * v)]

theorem rational_support (a : Band r) (hs : 0 < s) (n v : ℝ) : Support (rational r n v) s :=
  support (smooth_U r) (smooth_mix n v (smooth_E r) (smooth_F r))
    (smooth_V r) (smooth_mix n v (smooth_L r) (smooth_M r))
    (fun _ => U_pos a.pos) (fun _ => V_pos a.pos) (fun _ ht => curvature a ht n v) hs

private theorem power_two (hs : 0 < s) : Support (fun t => t ^ 2) s := by
  refine ⟨2 / (5 * s ^ 3), ?_⟩
  intro t ht
  have e : 5 * s ^ 3 * (s ^ 2 - t ^ 2) + 2 * (t ^ 5 - s ^ 5) =
      (t - s) ^ 2 * (2 * t ^ 3 + 4 * s * t ^ 2 + 6 * s ^ 2 * t + 3 * s ^ 3) := by ring
  have g : 0 ≤ 5 * s ^ 3 * (s ^ 2 - t ^ 2) + 2 * (t ^ 5 - s ^ 5) := by rw [e]; positivity
  field_simp
  linarith

private theorem power_three (hs : 0 < s) : Support (fun t => t ^ 3) s := by
  refine ⟨3 / (5 * s ^ 2), ?_⟩
  intro t ht
  have e : 5 * s ^ 2 * (s ^ 3 - t ^ 3) + 3 * (t ^ 5 - s ^ 5) =
      (t - s) ^ 2 * (3 * t ^ 3 + 6 * s * t ^ 2 + 4 * s ^ 2 * t + 2 * s ^ 3) := by ring
  have g : 0 ≤ 5 * s ^ 2 * (s ^ 3 - t ^ 3) + 3 * (t ^ 5 - s ^ 5) := by rw [e]; positivity
  field_simp
  linarith

/-- Scalar majorant needed to complete the two angular squares. -/
def cost (r n v t : ℝ) :=
  (A r + B r * t ^ 5 + (2 * D r - A r) * t ^ 2 + (2 * D r - B r) * t ^ 3) / 2 +
    rational r n v t

/-- A supporting line in the fifth power at any specified positive ratio. -/
theorem line (a : Band r) (hs : 0 < s) (n v : ℝ) :
    ∃ c w : ℝ, cost r n v s = c + w * s ^ 5 ∧
      ∀ t > 0, cost r n v t ≤ c + w * t ^ 5 := by
  obtain ⟨i,g⟩ := rational_support a hs n v
  obtain ⟨j,h⟩ := power_two hs
  obtain ⟨k,f⟩ := power_three hs
  let w := (B r + (2 * D r - A r) * j + (2 * D r - B r) * k) / 2 + i
  refine ⟨cost r n v s - w * s ^ 5,w,(sub_add_cancel _ _).symm,?_⟩
  intro t ht
  have e := mul_le_mul_of_nonneg_left (h t ht) (sub_nonneg.mpr (SegmentCheck.first a).le)
  have l := mul_le_mul_of_nonneg_left (f t ht) (sub_nonneg.mpr (SegmentCheck.second a).le)
  unfold cost w
  linarith only [e,l,g t ht]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentSupport
