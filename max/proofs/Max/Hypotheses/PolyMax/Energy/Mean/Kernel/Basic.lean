import Max.Hypotheses.PolyMax.Energy.Mean.Kernel.Weight
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The inverse-distance kernel smoothed inside a ball

Its product with the distance is the increasing polynomial Q(d/r),
clipped at one. This gives monotonicity in the smoothing radius.
-/

namespace Max.Hypotheses.PolyMax.Energy.Mean

set_option autoImplicit false
noncomputable section

variable {r R : ℝ}

def P (t : ℝ) : ℝ := (15 - 10*t + 3*t^2) / 8

def kernel (x : Space) (r : ℝ) (y : Space) : ℝ :=
  if dist x y ≤ r then P (dist x y ^ 2 / r^2) / r else 1 / dist x y

theorem outside (x : Space) (hr : 0 < r) (y : Space) (h : r ≤ dist x y) :
    kernel x r y = 1 / dist x y := by
  rcases h.eq_or_lt with e | e
  · rw [kernel, ← e, if_pos le_rfl, div_self (by positivity)]
    norm_num [P]
  rw [kernel, if_neg e.not_ge]

theorem nonneg (x : Space) (hr : 0 < r) (y : Space) : 0 ≤ kernel x r y := by
  rw [kernel]
  split_ifs with h
  · have e := (div_le_one (by positivity : 0 < r^2)).mpr
      (pow_le_pow_left₀ dist_nonneg h 2)
    refine div_nonneg ?_ hr.le
    unfold P
    linarith [sq_nonneg (dist x y ^ 2 / r^2)]
  positivity

theorem le_const (x : Space) (hr : 0 < r) (y : Space) : kernel x r y ≤ 15 / (8*r) := by
  rw [kernel]
  split_ifs with h
  · have e := (div_le_one (by positivity : 0 < r^2)).mpr
      (pow_le_pow_left₀ dist_nonneg h 2)
    have pos : 0 ≤ dist x y ^ 2 / r^2 := by positivity
    rw [P, div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  · have hd : r < dist x y := lt_of_not_ge h
    rw [div_le_div_iff₀ (hr.trans hd) (by positivity)]
    linarith

private def Q (t : ℝ) := t * P (t^2)

private theorem Q_mono : Monotone Q := by
  apply monotone_of_hasDerivAt_nonneg (f' := fun t => 15/8 * (1 - t^2)^2) _ (by
    intro t
    positivity)
  intro t
  have d := hasDerivAt_pow 2 t
  convert! (hasDerivAt_id' t).mul (((((d.const_mul 10).const_sub 15).add
    ((d.pow 2).const_mul 3))).div_const 8) using 1
  norm_num [P]
  ring

theorem antitone (x : Space) (hr : 0 < r) (h : r ≤ R) (y : Space) :
    kernel x R y ≤ kernel x r y := by
  have hR := hr.trans_le h
  by_cases e : x = y
  · subst y
    simp only [kernel, dist_self, if_pos hr.le, if_pos hR.le, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact div_le_div_of_nonneg_left (by norm_num [P]) hr h
  have hd := dist_pos.mpr e
  have eq (a : ℝ) (ha : 0 < a) :
      dist x y * kernel x a y = Q (min (dist x y / a) 1) := by
    rcases le_total (dist x y) a with l | l
    · rw [kernel, if_pos l, min_eq_left ((div_le_one ha).mpr l), Q, div_pow]
      ring
    rw [outside x ha y l, min_eq_right ((one_le_div ha).mpr l), mul_one_div,
      div_self hd.ne']
    norm_num [Q, P]
  apply le_of_mul_le_mul_left _ hd
  rw [eq r hr, eq R hR]
  exact Q_mono (min_le_min (div_le_div_of_nonneg_left hd.le hr h) (le_refl _))

theorem le_inv (x : Space) (hr : 0 < r) (y : Space) (h : x ≠ y) :
    kernel x r y ≤ 1 / dist x y := by
  rcases le_total r (dist x y) with a|a
  · exact (outside x hr y a).le
  have d := dist_pos.mpr h
  exact (antitone x d a y).trans_eq (outside x d y le_rfl)

end
end Max.Hypotheses.PolyMax.Energy.Mean
