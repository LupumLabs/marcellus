import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # A scalar inverse-cube expansion for complex displacements

On a half disk the principal powers stay away from the cut. The
inverse-cube factor is 12-Lipschitz. Removing its constant and linear
terms improves this to 60r on every smaller disk of radius r.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexPower

open Metric

set_option autoImplicit false
noncomputable section

def power (a : ℝ) (z : ℂ) := (1+z)^(a:ℂ)
def radial := power (-(3/2))
def error (z : ℂ) := radial z - 1 + (3/2)*z

variable {r : ℝ} {z w : ℂ}

theorem at_zero (a : ℝ) : power a 0 = 1 := by simp [power]

theorem derivative (a : ℝ) (small : ‖z‖ ≤ 1/2) :
    HasDerivAt (power a) ((a:ℂ) * power (a-1) z) z := by
  have h := ((hasDerivAt_id' z).const_add 1).cpow_const (c := (a:ℂ))
    (Complex.mem_slitPlane_of_norm_lt_one (by linarith : ‖z‖ < 1))
  simpa only [power,Complex.ofReal_sub,Complex.ofReal_one,mul_one] using! h

theorem norm (a : ℝ) (n : ℕ) (neg : a ≤ 0) (low : -(n:ℝ) ≤ a) (small : ‖z‖ ≤ 1/2) :
    ‖power a z‖ ≤ 2^n := by
  have pos : 1/2 ≤ ‖1+z‖ := by
    have le := norm_sub_norm_le (1:ℂ) (-z)
    rw [norm_one,norm_neg,sub_neg_eq_add] at le
    linarith
  rw [power,Complex.norm_cpow_real]
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num) pos neg).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) low).trans_eq ?_
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div,inv_pow,inv_inv]

theorem lip (a : ℝ) (n : ℕ) (neg : a ≤ 1) (low : -(n:ℝ) ≤ a-1)
    (hz : ‖z‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2) :
    ‖power a z - power a w‖ ≤ |a| * 2^n * ‖z-w‖ := by
  have inball (u : ℂ) (hu : u ∈ closedBall (0:ℂ) (1/2)) : ‖u‖ ≤ 1/2 := by simpa using hu
  refine (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (derivative a (inball u hu)).hasDerivWithinAt) ?_
    (by simpa using hw) (by simpa using hz)
  intro u hu
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm _ _ (by linarith) low (inball u hu)) (abs_nonneg _)

theorem radial_lip (hz : ‖z‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2) :
    ‖radial z - radial w‖ ≤ 12 * ‖z-w‖ := by
  have h := lip (-(3/2)) 3 (by norm_num) (by norm_num) hz hw
  norm_num at h
  exact h

theorem radial_size (hz : ‖z‖ ≤ 1/2) : ‖radial z-1‖ ≤ 12 * ‖z‖ := by
  simpa [radial,at_zero] using radial_lip hz (show ‖(0:ℂ)‖ ≤ 1/2 by norm_num)

theorem linear (hz : ‖z‖ ≤ 1/2) :
    HasDerivAt error ((-(3/2):ℂ) * (power (-(5/2)) z - 1)) z := by
  have h := ((derivative (-(3/2)) hz).sub_const 1).add
    ((hasDerivAt_id' z).const_mul (3/2))
  convert h using 1 <;> try rfl
  rw [show (-(3/2):ℝ)-1 = -(5/2) by norm_num]
  norm_num
  ring

theorem linear_size (hz : ‖z‖ ≤ 1/2) :
    ‖(-(3/2):ℂ) * (power (-(5/2)) z - 1)‖ ≤ 60 * ‖z‖ := by
  have h := lip (-(5/2)) 4 (by norm_num) (by norm_num) hz (by norm_num : ‖(0:ℂ)‖ ≤ 1/2)
  rw [at_zero,sub_zero] at h
  rw [norm_mul,norm_neg,norm_div]
  norm_num at h ⊢
  linarith only [h]

theorem error_lip (small : r ≤ 1/2) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖error z - error w‖ ≤ 60 * r * ‖z-w‖ := by
  have inball (u : ℂ) (hu : u ∈ closedBall (0:ℂ) r) : ‖u‖ ≤ r := by simpa using hu
  apply (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (linear ((inball u hu).trans small)).hasDerivWithinAt) _
    (by simpa using hw) (by simpa using hz)
  exact fun u hu => (linear_size ((inball u hu).trans small)).trans
    (mul_le_mul_of_nonneg_left (inball u hu) (by norm_num))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexPower
