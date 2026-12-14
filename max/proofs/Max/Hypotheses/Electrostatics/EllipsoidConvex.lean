import Max.Hypotheses.Electrostatics.Ellipsoid
import Mathlib.Analysis.Convex.Function

/-! # Strict convexity of ellipsoids in the triangular frame -/

namespace Max.Hypotheses.Electrostatics.Balanced.Ellipsoid

set_option autoImplicit false

private theorem diagonal {x y z a b r s t u v w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (ne : r = u → s = v → t = w → False) :
    x * (a * r + b * u) ^ 2 + y * (a * s + b * v) ^ 2 + z * (a * t + b * w) ^ 2 <
      a * (x * r ^ 2 + y * s ^ 2 + z * t ^ 2) +
      b * (x * u ^ 2 + y * v ^ 2 + z * w ^ 2) := by
  have hd : 0 < x * (r - u) ^ 2 + y * (s - v) ^ 2 + z * (t - w) ^ 2 := by
    have hp : 0 ≤ x * (r - u) ^ 2 := by positivity
    have hq : 0 ≤ y * (s - v) ^ 2 := by positivity
    have hk : 0 ≤ z * (t - w) ^ 2 := by positivity
    refine (add_nonneg (add_nonneg hp hq) hk).lt_of_ne ?_
    intro e
    have h := e.symm
    simp only [add_eq_zero_iff_of_nonneg (add_nonneg hp hq) hk,
      add_eq_zero_iff_of_nonneg hp hq, mul_eq_zero, hx.ne', hy.ne', hz.ne',
      false_or, sq_eq_zero_iff, sub_eq_zero] at h
    exact ne h.1.1 h.1.2 h.2
  rw [show b = 1 - a by linarith] at hb ⊢
  linarith only [mul_pos (mul_pos ha hb) hd]

theorem Form.strictConvex {f : Form} (h : f.positive) : StrictConvexOn ℝ Set.univ f.Q := by
  simp only [positive, decide_eq_true_eq] at h
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ ne a b ha hb hab
  let r := fun t : (ℝ × ℝ) × ℝ => t.1.1 - f.a + f.u * (t.1.2 - f.b) + f.v * (t.2 - f.c)
  let s := fun t : (ℝ × ℝ) × ℝ => t.1.2 - f.b + f.w * (t.2 - f.c)
  let t := fun u : (ℝ × ℝ) × ℝ => u.2 - f.c
  have hr : r (a • p + b • q) = a * r p + b * r q := by
    simp [r, show b = 1 - a by linarith]; ring
  have hs : s (a • p + b • q) = a * s p + b * s q := by
    simp [s, show b = 1 - a by linarith]; ring
  have ht : t (a • p + b • q) = a * t p + b * t q := by
    simp [t, show b = 1 - a by linarith]; ring
  change f.x * r (a • p + b • q) ^ 2 + f.y * s (a • p + b • q) ^ 2 +
    f.z * t (a • p + b • q) ^ 2 < _
  rw [hr, hs, ht]
  apply diagonal (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
    (by exact_mod_cast h.2.2) ha hb hab
  intro er es et
  simp only [r, s, t] at er es et
  have hc : p.2 = q.2 := by linarith
  rw [hc] at es er
  have hy : p.1.2 = q.1.2 := by linarith
  rw [hy] at er
  exact ne (Prod.ext (Prod.ext (by linarith) hy) hc)

end Max.Hypotheses.Electrostatics.Balanced.Ellipsoid
