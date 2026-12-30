import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! # Scalar errors for the small-disk test

Use a positive reference distance d and a positive common lower bound L for
d and the actual distance x. The field error is controlled using the distance
error alone. For the Hessian we also allow error in the projected displacement.
After normalization by the respective distances all bounds are uniform in the
test direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallScalar

set_option autoImplicit false
noncomputable section

variable {x d L t s a b : ℝ}

/-- Inverse-cube error with one factor of the actual distance retained. -/
theorem weighted (hL : 0 < L) (hx : L ≤ x) (hd : L ≤ d) (close : |x-d| ≤ t) :
    |1 / x ^ 3 - 1 / d ^ 3| * x ≤ 3 * t / L ^ 3 := by
  have px := hL.trans_le hx
  have pd := hL.trans_le hd
  have e : (1 / x ^ 3 - 1 / d ^ 3) * x =
      (d-x) * (1 / (x*x*d) + 1 / (x*d*d) + 1 / d ^ 3) := by
    field_simp
    ring
  have one (a b c : ℝ) (ha : L ≤ a) (hb : L ≤ b) (hc : L ≤ c) :
      1 / (a*b*c) ≤ 1 / L ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ,sq]
    have pa := hL.trans_le ha
    have pb := hL.trans_le hb
    gcongr
  have le : 1 / (x*x*d) + 1 / (x*d*d) + 1 / d ^ 3 ≤ 3 / L ^ 3 := by
    have h := one d d d hd hd hd
    rw [← sq,← pow_succ] at h
    exact (add_le_add (add_le_add (one x x d hx hx hd) (one x d d hx hd hd)) h).trans_eq
      (by ring)
  calc
    _ = |(1 / x ^ 3 - 1 / d ^ 3) * x| := by rw [abs_mul,abs_of_pos px]
    _ ≤ t * (3 / L ^ 3) := by
      rw [e,abs_mul,abs_sub_comm d x,abs_of_nonneg (by positivity :
        0 ≤ 1 / (x*x*d) + 1 / (x*d*d) + 1 / d ^ 3)]
      exact mul_le_mul close le (by positivity) ((abs_nonneg _).trans close)
    _ = _ := by ring

/-- Uniform error in the inverse cube. -/
theorem inverse (hL : 0 < L) (hx : L ≤ x) (hd : L ≤ d) (close : |x-d| ≤ t) :
    |1 / x ^ 3 - 1 / d ^ 3| ≤ 3 * t / L ^ 4 := by
  have le := (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans (weighted hL hx hd close)
  apply (mul_le_mul_iff_left₀ hL).mp
  exact le.trans_eq (by field_simp)

/-- Unnormalized projected displacements a,b have errors at most t times
the direction norm s. -/
theorem normalize (px : 0 < x) (pd : 0 < d) (close : |x-d| ≤ t)
    (ha : |a| ≤ x*s) (err : |a-b| ≤ t*s) :
    |a/x| ≤ s ∧ |a/x-b/d| ≤ 2*t*s/d := by
  have h : |a/x| ≤ s := by
    rw [abs_div,abs_of_pos px,div_le_iff₀ px,mul_comm]
    exact ha
  have e : a/x-b/d = (a/x*(d-x)+(a-b))/d := by field_simp; ring
  refine ⟨h,?_⟩
  rw [e,abs_div,abs_of_pos pd]
  apply div_le_div_of_nonneg_right _ pd.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_sub_comm d x]
  have p := (abs_nonneg _).trans h
  linarith only [mul_le_mul h close (abs_nonneg _) p,err]

private theorem square (hL : 0 < L) (hd : L ≤ d) (pt : 0 ≤ t) (td : t ≤ d)
    (h : |a| ≤ s) (le : |a-b| ≤ 2*t*s/d) :
    |a^2-b^2| * (1/d^3) ≤ 8*t/L^4 * s^2 := by
  have pd := hL.trans_le hd
  have ps := (abs_nonneg _).trans h
  have sum : |a+b| ≤ 4*s := by
    rw [show a+b = 2*a - (a-b) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have v : 2*t*s/d ≤ 2*s := by
      rw [div_le_iff₀ pd]
      nlinarith [mul_le_mul_of_nonneg_right td ps]
    linarith only [h,le,v]
  calc
    _ ≤ (2*t*s/d * (4*s)) * (1/d^3) := by
      rw [show a^2-b^2 = (a-b)*(a+b) by ring,abs_mul]
      gcongr
    _ = 8*t/d^4 * s^2 := by ring
    _ ≤ _ := by gcongr

/-- Directional Coulomb curvature at the perturbed displacement differs
from its centre approximation by at most the given uniform error. -/
theorem curvature (hL : 0 < L) (hx : L ≤ x) (hd : L ≤ d) (td : t ≤ d)
    (close : |x-d| ≤ t) (ha : |a| ≤ x*s) (err : |a-b| ≤ t*s) :
    |(3*a^2/x^5 - s^2/x^3) - (3*b^2/d^5 - s^2/d^3)| ≤ 30*t/L^4 * s^2 := by
  have px := hL.trans_le hx
  have pd := hL.trans_le hd
  have pt := (abs_nonneg _).trans close
  obtain ⟨h,e⟩ := normalize px pd close ha err
  have f := square hL hd pt td h e
  have g : |3*(a/x)^2-s^2| ≤ 2*s^2 := by
    have u := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at u
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a/x),sq_nonneg s],by nlinarith⟩
  have id : (3*a^2/x^5 - s^2/x^3) - (3*b^2/d^5 - s^2/d^3) =
      (3*(a/x)^2-s^2)*(1/x^3-1/d^3) + 3*((a/x)^2-(b/d)^2)*(1/d^3) := by
    field_simp
    ring
  rw [id]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_pos (by positivity : (0:ℝ)<1/d^3)]
  have w := mul_le_mul g (inverse hL hx hd close) (abs_nonneg _) (by positivity)
  rw [mul_assoc 3]
  exact (add_le_add w (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 3))).trans_eq
    (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallScalar
