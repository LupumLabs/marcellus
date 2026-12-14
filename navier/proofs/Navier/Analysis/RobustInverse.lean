import Navier.Analysis.InversePath
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Exact cost of a norm ball of unstructured real perturbations. -/

namespace Navier.Analysis

open ContinuousLinearMap

set_option autoImplicit false

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {γ η : ℝ}

/-- A rank-one map cancels as much of B x as the budget allows. -/
private theorem oppose (B : X →L[ℝ] X) (hη : 0 ≤ η) (x : X) (hx : 0 < ‖x‖)
    (hy : 0 < ‖B x‖) :
    ∃ E : X →L[ℝ] X, ‖E‖ ≤ η ∧ ‖(B + E) x‖ = ‖B x‖ - min ‖B x‖ (η * ‖x‖) := by
  obtain ⟨g, hg, gx⟩ := exists_dual_vector ℝ x hx.ne'
  change g x = ‖x‖ at gx
  let a := min ‖B x‖ (η * ‖x‖) / ‖B x‖
  have ha : 0 ≤ a := by unfold a; positivity
  have cancelled : a * ‖B x‖ = min ‖B x‖ (η * ‖x‖) := div_mul_cancel₀ _ hy.ne'
  have small : a ≤ 1 := (div_le_one hy).mpr (min_le_left _ _)
  refine ⟨g.smulRight (-((a / ‖x‖) • B x)), ?_, ?_⟩
  · rw [norm_smulRight_apply, hg, one_mul, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg ha hx.le), div_mul_eq_mul_div, div_le_iff₀ hx,
      cancelled]
    exact min_le_right _ _
  · rw [add_apply, smulRight_apply, gx, smul_neg, smul_smul, mul_div_cancel₀ _ hx.ne',
      ← sub_eq_add_neg, show B x - a • B x = (1 - a) • B x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr small),
      sub_mul, one_mul, cancelled]

/-- The full norm charge is necessary even if the minimum modulus is unattained.
The unperturbed range condition cannot be inferred from a lower bound. -/
theorem robust_inverse_iff [CompleteSpace X] (B : X →L[ℝ] X) (hγ : 0 < γ) (hη : 0 ≤ η) :
    (∀ E : X →L[ℝ] X, ‖E‖ ≤ η → ∃ H : X ≃L[ℝ] X, H.toContinuousLinearMap = B + E ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ γ⁻¹) ↔
    IsUnit B ∧ ∀ x, (γ + η) * ‖x‖ ≤ ‖B x‖ := by
  constructor
  · intro h
    obtain ⟨U, hu, _⟩ := h 0 (by simpa using hη)
    rw [add_zero] at hu
    have unit : IsUnit B := by rw [← hu, isUnit_iff_bijective]; exact U.bijective
    refine ⟨unit, fun x => ?_⟩
    by_cases zero : x = 0
    · simp [zero]
    have hx := norm_pos_iff.mpr zero
    have hy : 0 < ‖B x‖ := norm_pos_iff.mpr (fun e => zero
      ((isUnit_iff_bijective.mp unit).injective (e.trans (map_zero B).symm)))
    obtain ⟨E, he, loss⟩ := oppose B hη x hx hy
    obtain ⟨H, hH, bound⟩ := h E he
    have b := (H.symm.toContinuousLinearMap.le_opNorm (H x)).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
    rw [le_inv_mul_iff₀ hγ, ContinuousLinearEquiv.coe_coe, H.symm_apply_apply] at b
    rw [← hH, ContinuousLinearEquiv.coe_coe] at loss
    rw [loss, min_def] at b
    split at b <;> linarith only [b, mul_pos hγ hx]
  · rintro ⟨unit, lower⟩ E he
    let F := fun t : ℝ => B + t • E
    have path (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : X) : γ * ‖x‖ ≤ ‖F t x‖ := by
      have loss := (E.le_opNorm x).trans (mul_le_mul_of_nonneg_right he (norm_nonneg x))
      have tri := norm_sub_norm_le (B x) (-(t • E x))
      rw [norm_neg, sub_neg_eq_add, norm_smul, Real.norm_of_nonneg ht.1] at tri
      change _ ≤ ‖B x + t • E x‖
      linarith only [lower x, tri, (mul_le_of_le_one_left (norm_nonneg (E x)) ht.2).trans loss]
    have start : IsUnit (F 0) := by simpa [F] using unit
    simpa only [F, one_smul] using inverse_on_path isPreconnected_Icc (F := F)
      (by unfold F; fun_prop) hγ path (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one) start

end Navier.Analysis

/-- info: 'Navier.Analysis.robust_inverse_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.robust_inverse_iff
