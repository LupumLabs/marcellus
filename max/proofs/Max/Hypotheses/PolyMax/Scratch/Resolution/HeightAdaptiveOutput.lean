import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveDisk

/-! # Polynomial recovery of every projected Coulomb moment

Fix any real output vector b. The kth moment of that component
alone is controlled by the largest kth real coefficient of the same
component on unit directions. The loss is at most √(4k+1).
Neither the sizes of other components nor the norm of b enter.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOutput

open Electrostatics Complex HeightAdaptiveFourier HeightAdaptiveVector BranchJetTensor
open NullDirection
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x b : Space}
  {t M : ℝ} {z : NullDirection}

theorem factor_eq (k : ℕ) :
    ‖factor 0 k‖ = k.factorial * (2:ℝ)^k * top k := by
  induction k with
  | zero => simp [factor,top]
  | succ k ih =>
    rw [factor,Finset.prod_range_succ,norm_mul,← factor,ih,Nat.zero_add,norm_neg,
      show (2*(k:ℂ)+1) = ((2*(k:ℝ)+1:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity),Nat.factorial_succ,pow_succ,top]
    push_cast
    field_simp

theorem top_sq (k : ℕ) : 1 ≤ (4*(k:ℝ)+1) * (top k)^2 := by
  induction k with
  | zero => simp [top]
  | succ k ih =>
    rw [top,Nat.cast_succ,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ih
      (show (0:ℝ) ≤ (2*((k:ℝ)+1))^2 by positivity),sq_nonneg (top k)]

theorem top_bound (k : ℕ) : 1 ≤ Real.sqrt (4*(k:ℝ)+1) * top k := by
  have hp := positive k
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact top_sq k

theorem projected (off : ∀ i, x ≠ p i) (unit : ‖z.u‖ = 1)
    (bound : ∀ e, ‖e‖ = 1 → |⟪b,vector p q x t k e⟫| ≤ M) :
    top k * ‖z.componentMoment p q x b t k‖ ≤ M := by
  have h := HeightAdaptiveDisk.extract (realComponent b) unit (tensor p q x t k)
    (M := M) (fun e one => by
      rw [realComponent,ContinuousLinearMap.comp_apply,ofRealCLM_apply,norm_real,
        Real.norm_eq_abs,innerSL_apply_apply]
      simpa only [vector,line (analyticAt_field off q).contDiffAt,tensor,
        ContinuousMultilinearMap.smul_apply] using bound e one)
  rw [tensor,map_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_pow,
    abs_of_pos (by positivity : 0 < (k.factorial:ℝ))] at h
  have hp := positive k
  rw [componentMoment,norm_mul,norm_div,norm_pow,norm_neg,norm_real,Real.norm_eq_abs,factor_eq]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
  apply le_of_eq_of_le _ h
  field_simp

theorem estimate (off : ∀ i, x ≠ p i) (unit : ‖z.u‖ = 1)
    (bound : ∀ e, ‖e‖ = 1 → |⟪b,vector p q x t k e⟫| ≤ M) :
    ‖z.componentMoment p q x b t k‖ ≤ Real.sqrt (4*(k:ℝ)+1) * M := by
  apply (le_mul_of_one_le_left (norm_nonneg _) (top_bound k)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (projected off unit bound) (Real.sqrt_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOutput
