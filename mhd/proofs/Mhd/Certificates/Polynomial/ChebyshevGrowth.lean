import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.Linarith

/-! Real Chebyshev growth beyond the right endpoint. -/

namespace Mhd.Certificates.Polynomial

open _root_.Polynomial _root_.Polynomial.Chebyshev

/-- Outside the interval the first differences grow at least linearly. -/
theorem chebyshev_growth {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    1+(h:ℝ)^2*x ≤ (T ℝ h).eval (1+x) := by
  let t (k : ℕ) := (T ℝ k).eval (1+x)
  suffices 1+(h:ℝ)^2*x ≤ t h ∧ (2*(h:ℝ)+1)*x ≤ t (h+1)-t h from this.1
  induction h with
  | zero => simp [t]
  | succ h ih =>
    have step : t (h+2) = 2*(1+x)*t (h+1)-t h := by
      unfold t
      push_cast
      rw [T_add_two]
      simp
    have lower : 1+((h:ℝ)+1)^2*x ≤ t (h+1) := by linarith only [ih.1,ih.2]
    refine ⟨by simpa using lower,?_⟩
    have ht : 1 ≤ t (h+1) := (le_add_of_nonneg_right (by positivity)).trans lower
    push_cast
    linarith only [step,ih.2,mul_le_mul_of_nonneg_right ht hx]

end Mhd.Certificates.Polynomial
