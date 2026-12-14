import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The complement pencil acts from the strong domain to the physical Hilbert space.
The coercive estimate bounds an existing inverse in the physical norm. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.FiniteWaveResponse

open ContinuousLinearMap

noncomputable section

variable {D Q M : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup Q] [NormedAddCommGroup M]

/-- The spectral pencil of `H`, with `j` the embedding of the strong domain. -/
def shift [NormedSpace ℂ Q] (j H : D →L[ℂ] Q) (z : ℂ) : D →L[ℂ] Q := z • j - H

@[simp] theorem shift_apply [NormedSpace ℂ Q] (j H : D →L[ℂ] Q) (z : ℂ) (x : D) :
    shift j H z x = z • j x - H x := rfl

/-- A dissipative form controls the pencil in the physical norm. -/
theorem shift_lower_bound [InnerProductSpace ℂ Q] (j H : D →L[ℂ] Q) {z : ℂ} {c d : ℝ}
    (hH : ∀ x, (inner ℂ (j x) (H x)).re ≤ -c * ‖j x‖ ^ 2)
    (hd : d ≤ z.re + c) (x : D) : d * ‖j x‖ ≤ ‖shift j H z x‖ := by
  by_cases hx : j x = 0
  · simp [hx]
  have hp : 0 < ‖j x‖ := norm_pos_iff.mpr hx
  have hreal : (inner ℂ (j x) (shift j H z x)).re =
      z.re * ‖j x‖ ^ 2 - (inner ℂ (j x) (H x)).re := by
    rw [shift_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (z * (‖j x‖ : ℂ) ^ 2 - inner ℂ (j x) (H x)).re = _
    simp [pow_two, Complex.mul_re]
  have hform : (z.re + c) * ‖j x‖ ^ 2 ≤ (inner ℂ (j x) (shift j H z x)).re := by
    linarith only [hreal, hH x, add_mul z.re c (‖j x‖ ^ 2)]
  calc
    d * ‖j x‖ ≤ (z.re + c) * ‖j x‖ := mul_le_mul_of_nonneg_right hd hp.le
    _ ≤ ‖shift j H z x‖ := by
      apply (mul_le_mul_iff_right₀ hp).mp
      calc
        ‖j x‖ * ((z.re + c) * ‖j x‖) = (z.re + c) * ‖j x‖ ^ 2 := by ring
        _ ≤ (inner ℂ (j x) (shift j H z x)).re := hform
        _ ≤ ‖j x‖ * ‖shift j H z x‖ := re_inner_le_norm (𝕜 := ℂ) _ _

private theorem injective_shift [InnerProductSpace ℂ Q]
    (j H : D →L[ℂ] Q) (hj : Function.Injective j) {z : ℂ} {c d : ℝ}
    (hH : ∀ x, (inner ℂ (j x) (H x)).re ≤ -c * ‖j x‖ ^ 2)
    (hd : 0 < d) (hgap : d ≤ z.re + c) : Function.Injective (shift j H z) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hj
  rw [map_zero]
  apply norm_eq_zero.mp
  have h := shift_lower_bound j H hH hgap (x - y)
  have hzero : shift j H z (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [hzero, norm_zero] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h hd) (norm_nonneg _)

/-- The norm of the inverse measured in `Q` follows from the form bound. -/
theorem physical_inverse_bound [InnerProductSpace ℂ Q] (j H : D →L[ℂ] Q)
    {z : ℂ} {c d : ℝ} (E : D ≃L[ℂ] Q) (hE : E.toContinuousLinearMap = shift j H z)
    (hH : ∀ x, (inner ℂ (j x) (H x)).re ≤ -c * ‖j x‖ ^ 2)
    (hd : 0 < d) (hgap : d ≤ z.re + c) :
    ‖j.comp E.symm.toContinuousLinearMap‖ ≤ 1 / d := by
  apply opNorm_le_bound _ (by positivity)
  intro q
  have hpencil : shift j H z (E.symm q) = q := by
    rw [← hE, ContinuousLinearEquiv.coe_coe, E.apply_symm_apply]
  have hl := shift_lower_bound j H hH hgap (E.symm q)
  rw [hpencil] at hl
  change ‖j (E.symm q)‖ ≤ _
  rw [one_div, ← div_eq_inv_mul]
  exact (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hl)

/-- A separate surjectivity argument and the form bound give the strong complement inverse. -/
theorem exists_complementInverse_of_surjective [InnerProductSpace ℂ Q]
    [CompleteSpace D] [CompleteSpace Q]
    (j H : D →L[ℂ] Q) (hj : Function.Injective j) {z : ℂ} {c d : ℝ}
    (hH : ∀ x, (inner ℂ (j x) (H x)).re ≤ -c * ‖j x‖ ^ 2)
    (hd : 0 < d) (hgap : d ≤ z.re + c) (hsurj : Function.Surjective (shift j H z)) :
    ∃ E : D ≃L[ℂ] Q, E.toContinuousLinearMap = shift j H z ∧
      ‖j.comp E.symm.toContinuousLinearMap‖ ≤ 1 / d := by
  have hinj := injective_shift j H hj hH hd hgap
  let E := ContinuousLinearEquiv.ofBijective (shift j H z)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨E, ContinuousLinearEquiv.coe_ofBijective _ _ _, ?_⟩
  exact physical_inverse_bound j H E (ContinuousLinearEquiv.coe_ofBijective _ _ _) hH hd hgap

/-- Dissipativity of a finite comparison yields a two-sided inverse in its Hilbert norm. -/
theorem exists_comparisonInverse [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (T : M →L[ℂ] M) {z : ℂ} {μ d : ℝ}
    (hT : ∀ x, (inner ℂ x (T x)).re ≤ -μ * ‖x‖ ^ 2)
    (hd : 0 < d) (hgap : d ≤ z.re + μ) :
    ∃ E : M ≃L[ℂ] M, E.toContinuousLinearMap = shift (ContinuousLinearMap.id ℂ M) T z ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ 1 / d := by
  letI := FiniteDimensional.complete ℂ M
  let j := ContinuousLinearMap.id ℂ M
  have hform : ∀ x, (inner ℂ (j x) (T x)).re ≤ -μ * ‖j x‖ ^ 2 := hT
  have hinj := injective_shift j T Function.injective_id hform hd hgap
  have hsurj : Function.Surjective (shift j T z) :=
    LinearMap.surjective_of_injective
      (f := (shift j T z).toLinearMap) hinj
  obtain ⟨E, hE, hnorm⟩ := exists_complementInverse_of_surjective j T
    Function.injective_id hform hd hgap hsurj
  exact ⟨E, hE, by simpa only [j, id_comp] using hnorm⟩

/-- Absorb the spectral parameter on the left of a product with the response.
The comparison is kept on the right of its inverse in this identity. -/
theorem smul_comparisonInverse_eq [NormedSpace ℂ M]
    (T : M →L[ℂ] M) (z : ℂ) (E : M ≃L[ℂ] M)
    (hE : E.toContinuousLinearMap = shift (ContinuousLinearMap.id ℂ M) T z) :
    z • E.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ M + E.symm.toContinuousLinearMap.comp T := by
  ext x
  have hfix : E.symm (z • x - T x) = x := by
    have hx := congrArg (fun P : M →L[ℂ] M => P x) hE
    change E x = z • x - T x at hx
    rw [← hx, E.symm_apply_apply]
  simpa only [map_sub, map_smul, sub_eq_iff_eq_add, smul_apply, add_apply, id_apply, comp_apply,
    ContinuousLinearEquiv.coe_coe] using hfix

end

end Navier.Stokes3Analytic.FiniteWaveResponse
