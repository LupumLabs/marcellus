import Max.BackwardEuler.ImplicitEulerLossRelative

/-! # An implicit Euler step can leave the affine line of two endpoint steps -/

namespace Max.ImplicitEulerInterpolationControl

open LossRelative Matrix
open scoped Matrix NNReal

set_option autoImplicit false

private def rates : Fin 2 → ℝ := ![1, 2]

private def generator : Matrix (Fin 2) (Fin 2) ℝ := diagonal rates

private theorem rates_nonneg (i : Fin 2) : 0 ≤ rates i := by
  fin_cases i <;> norm_num [rates]

private theorem generator_psd : generator.PosSemidef :=
  posSemidef_diagonal_iff.mpr rates_nonneg

private noncomputable def e (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

private theorem basis_eigen (i : Fin 2) : generator.toEuclideanLin (e i) = rates i • e i := by
  apply WithLp.ofLp_injective 2
  change generator *ᵥ (e i).ofLp = rates i • (e i).ofLp
  rw [e, EuclideanSpace.basisFun_apply]
  change diagonal rates *ᵥ Pi.single i 1 = rates i • Pi.single i 1
  rw [diagonal_mulVec_single]
  funext j
  by_cases hj : j = i <;> simp [hj]

private theorem resolvent_on_basis (h : ℝ≥0) (i : Fin 2) :
    implicitEuler generator h (e i) = (1 + (h : ℝ) * rates i)⁻¹ • e i :=
  implicitEuler_apply_of_eigen generator_psd h (rates_nonneg i) (basis_eigen i)

/-- The eigenvalues 1 and 2 require different interpolation weights even
between the identity and the unit backward Euler step. -/
theorem half_step_off_affine_line :
    ¬ ∃ θ : ℝ, implicitEuler generator (1 / 2) =
      (1 - θ) • LinearMap.id + θ • implicitEuler generator 1 := by
  rintro ⟨θ, h⟩
  have h₀ := congrArg (fun T : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) => (T (e 0)).ofLp 0) h
  have h₁ := congrArg (fun T : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) => (T (e 1)).ofLp 1) h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, resolvent_on_basis] at h₀ h₁
  norm_num [e, EuclideanSpace.basisFun_apply, PiLp.single_apply, rates] at h₀ h₁
  linarith only [h₀, h₁]

/-- info: 'Max.ImplicitEulerInterpolationControl.half_step_off_affine_line' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_step_off_affine_line

end Max.ImplicitEulerInterpolationControl
