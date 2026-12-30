import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanCheck
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanCalculus
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentSupport
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.MidpointSupport

/-! # Global support for the transverse cost

The inverse of the positive axial matrix produces a quadratic cost in the
two interpolation coefficients. Its curvature in the fifth power is tested
on a basis. The other terms provide strict support away from the contact.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanSupport

open SegmentPoly SegmentCurves SpanPoly

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

variable {s t r : ℝ}

theorem T_pos (hr : 0 < r) : 0 < T r := by unfold T; positivity

theorem residual (hr : 0 < r) : H r < D r * T r := by
  have eq : D r * T r - H r = r ^ 2 * (3 + 8 * r + 8 * r ^ 2 + 8 * r ^ 3 + 3 * r ^ 4) := by
    unfold D T H
    ring
  rw [← sub_pos,eq]
  positivity

private def polar (n v : ℝ) (a b c : Triple ℝ) :=
  plus (plus (scale (n ^ 2) a) (scale (2 * n * v) b)) (scale (v ^ 2) c)

private theorem components {x y : Triple ℝ} (a : x.val = y.val) (b : x.d = y.d)
    (c : x.e = y.e) : x = y := by
  cases x
  cases y
  simp_all only

private theorem expand (r t n v : ℝ) (e l f m : Triple ℝ) :
    N r t (mix n v e f) (mix n v l m) (mix n v e f) (mix n v l m) =
      polar n v (N r t e l e l) (N r t e l f m) (N r t f m f m) := by
  apply components <;> simp only [N,mix,polar,plus,prod,scale] <;> ring

private theorem linear (n v t : ℝ) (p a b c : Triple ℝ) :
    curv t p (polar n v a b c) =
      curv t p a * n ^ 2 + 2 * curv t p b * n * v + curv t p c * v ^ 2 := by
  simp only [curv,polar,plus,scale]
  ring

/-- Numerator after substitution of the two free coefficients. -/
def num (r n v t : ℝ) :=
  let e := SegmentSupport.X r n v t
  let l := SegmentSupport.Y r n v t
  N r t e l e l

theorem curvature (hr : 0 < r) (ht : 0 < t) (n v : ℝ) :
    0 ≤ curv t (Q r t) (num r n v t) := by
  simp only [num,SegmentSupport.X,SegmentSupport.Y,expand,linear]
  change 0 ≤ first r t * n ^ 2 + 2 * SpanPoly.mixed r t * n * v + last r t * v ^ 2
  apply nonneg_of_mul_nonneg_right _ (SpanCheck.first_pos hr ht)
  have h := mul_nonneg (SpanCheck.det_pos hr ht).le (sq_nonneg v)
  unfold determinant at h
  linarith only [h,sq_nonneg (first r t * n + SpanPoly.mixed r t * v)]

def rational (r n v t : ℝ) := (num r n v t).val / (Q r t).val

theorem rational_support (hr : 0 < r) (hs : 0 < s) (n v : ℝ) :
    SegmentCalculus.Support (rational r n v) s :=
  SpanCalculus.support (SpanCalculus.smooth_Q r)
    (SpanCalculus.smooth_N r (smooth_mix n v (smooth_E r) (smooth_F r))
      (smooth_mix n v (smooth_L r) (smooth_M r)))
    (fun _ => SpanCheck.Q_pos hr) (fun _ ht => curvature hr ht n v) hs

/-- Full cost, scaled by the positive factor T r. -/
def cost (r n v t : ℝ) :=
  H r * (1 + t ^ 5) + (D r * T r - H r) * (t ^ 2 + t ^ 3) + T r ^ 2 * rational r n v t

theorem line (hr : 0 < r) (hs : 0 < s) (n v : ℝ) :
    ∃ c w : ℝ, cost r n v s = T r * (c + w * s ^ 5) ∧
      ∀ t > 0, t ≠ s → cost r n v t < T r * (c + w * t ^ 5) := by
  obtain ⟨i,g⟩ := rational_support hr hs n v
  obtain ⟨j,h⟩ := MidpointSupport.powers hs
  let z := H r + (D r * T r - H r) * j + T r ^ 2 * i
  have eq (t : ℝ) :
      T r * ((cost r n v s - z * s ^ 5) / T r + z / T r * t ^ 5) =
      cost r n v s + z * (t ^ 5 - s ^ 5) := by
    have := T_pos hr
    field_simp
    ring
  refine ⟨(cost r n v s - z * s ^ 5) / T r,z / T r,?_,?_⟩
  · rw [eq,sub_self,mul_zero,add_zero]
  intro t ht ne
  rw [eq]
  have a := mul_le_mul_of_nonneg_left (g t ht) (sq_nonneg (T r))
  have b := mul_lt_mul_of_pos_left (h t ht ne) (sub_pos.mpr (residual hr))
  unfold cost z
  linarith only [a,b]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanSupport
