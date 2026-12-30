import Max.Hypotheses.PolyMax.Conditioned.Approximation.Series
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A differentiated inverse-cube tail

Subtract the truncated binomial series before dividing by the
normalized distance defect. The truncation obeys the inverse-cube
differential equation up to one explicit boundary monomial.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalSeries

open Conditioned.InvCube Finset
set_option autoImplicit false
noncomputable section

variable {x : ℝ}

theorem recurrence (j : ℕ) :
    (j+1:ℝ) * coeff (j+1) = (j+3/2:ℝ) * coeff j := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (3/2 : ℝ) (j+1)
  rw [ascPochhammer_succ_right,Polynomial.smeval_mul,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer] at h
  simp only [nsmul_eq_mul,Polynomial.smeval_add,Polynomial.smeval_X,
    Polynomial.smeval_natCast,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  apply mul_left_cancel₀ (show (j.factorial : ℝ) ≠ 0 by positivity)
  unfold coeff
  linear_combination h

theorem slope (hx : x < 1) :
    HasDerivAt value ((3/2 * value x) / (1-x)) x := by
  have low : 0 < 1-x := sub_pos.mpr hx
  have pos : 0 < Real.sqrt (1-x) := Real.sqrt_pos.mpr low
  have d := ((hasDerivAt_id' x).const_sub 1).sqrt low.ne'
  have u := (hasDerivAt_const x (1:ℝ)).div (d.pow 3) (pow_ne_zero 3 pos.ne')
  convert! u using 1
  simp only [value,Pi.pow_apply]
  field_simp
  linear_combination (3 * (Real.sqrt (1-x))^2) * Real.sq_sqrt low.le

def last (N : ℕ) (x : ℝ) := (N+3/2:ℝ) * coeff N * x^N

theorem polynomial (hx : x < 1) (N : ℕ) :
    HasDerivAt (truncation (N+1))
      ((3/2 * truncation (N+1) x - last N x) / (1-x)) x := by
  have nz := (sub_pos.mpr hx).ne'
  induction N with
  | zero =>
    rw [show truncation (0+1) = fun _ => coeff 0 by funext y; simp [truncation]]
    simpa [last] using hasDerivAt_const x (coeff 0)
  | succ N ih =>
    have step : truncation (N+1+1) =
        fun t => truncation (N+1) t + coeff (N+1) * t^(N+1) := by
      funext t
      exact sum_range_succ _ _
    rw [step]
    convert! ih.add (((hasDerivAt_id' x).pow (N+1)).const_mul (coeff (N+1))) using 1
    simp only [last,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    linear_combination (-2*x^N) * recurrence N

def residual (N : ℕ) (x : ℝ) := value x - truncation (N+1) x

def divided (N : ℕ) (x : ℝ) := residual N x / x

theorem rate (N : ℕ) (pos : 0 < x) (hx : x < 1) :
    HasDerivAt (divided N)
      (((3/2 * residual N x + last N x) / (1-x) * x - residual N x) / x^2) x := by
  have d := ((slope hx).sub (polynomial hx N)).div (hasDerivAt_id' x) pos.ne'
  convert! d using 1
  rw [residual,Pi.sub_apply]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalSeries
