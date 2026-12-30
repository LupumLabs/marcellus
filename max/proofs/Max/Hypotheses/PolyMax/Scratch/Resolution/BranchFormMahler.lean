import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! # Coefficient control for two factors on a circle

For a uniform upper bound B on the modulus of a product, the product
of any two coefficients of its factors costs at most 2^(d+e) B. This
uses Parseval, Landau's inequality and multiplicativity of Mahler measure.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormMahler

open Polynomial Real

set_option autoImplicit false
noncomputable section

variable {P Q : Polynomial ℂ} {B : ℝ} {d e : ℕ}

theorem circle (pos : 0 ≤ B) (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B) :
    P.mahlerMeasure ≤ B := by
  refine P.mahlerMeasure_le_sqrt_sum_sq_norm_coeff.trans ?_
  rw [P.sum_sq_norm_coeff_eq_circleAverage]
  apply (sqrt_le_iff.mpr ⟨pos,?_⟩)
  apply circleAverage_mono_on_of_le_circle
    ((P.continuous.norm.pow 2).continuousOn.circleIntegrable')
  intro z hz
  have unit : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
  exact pow_le_pow_left₀ (norm_nonneg _) (bound z unit) _

theorem single (k : ℕ) (deg : P.natDegree ≤ d) :
    ‖P.coeff k‖ ≤ 2^d * P.mahlerMeasure := by
  refine (norm_coeff_le_choose_mul_mahlerMeasure k P).trans
    (mul_le_mul_of_nonneg_right ?_ P.mahlerMeasure_nonneg)
  exact_mod_cast (Nat.choose_le_two_pow _ k).trans (Nat.pow_le_pow_right (by decide) deg)

theorem pair (a b : ℕ) (dp : P.natDegree ≤ d) (dq : Q.natDegree ≤ e)
    (pos : 0 ≤ B) (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖(P*Q).eval z‖ ≤ B) :
    ‖P.coeff a‖ * ‖Q.coeff b‖ ≤ 2^(d+e) * B := by
  have top := circle pos bound
  rw [mahlerMeasure_mul] at top
  apply (mul_le_mul (single a dp) (single b dq) (norm_nonneg _)
    ((norm_nonneg _).trans (single a dp))).trans
  rw [mul_mul_mul_comm,pow_add]
  exact mul_le_mul_of_nonneg_left top (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormMahler
