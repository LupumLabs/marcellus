import Max.Hypotheses.PolyMax.Energy.Cleared.Expansion

/-! # Local signs of the cleared tilted energy at the sites

The added zero has derivative a negative scalar times the identity.
All terms of the squared-field tilt have zero derivative there.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}

namespace Clearing

private theorem response_site (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :
    response p q j (p i) = 0 := by
  by_cases h : p i = p j
  · simp [response, h, matrix_zero]
  have eq := dist_response p q j (p i)
  rw [Index.cleared_site, map_zero, smul_eq_zero] at eq
  exact eq.resolve_left (pow_ne_zero _ (dist_ne_zero.mpr h))

private theorem response_deriv (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (response p q i) (p i) =
      (-2 * coeff p q i (p i)) • ContinuousLinearMap.id ℝ Space := by
  have sub := (hasFDerivAt_id (𝕜 := ℝ) (p i)).sub_const (p i)
  have a := ((smooth_coeff p q i).differentiable (by norm_num) (p i)).hasFDerivAt
  have b := ((smooth_rest p q i).differentiable (by norm_num) (p i)).hasFDerivAt
  have zero : HasFDerivAt matrix (0 : Space →L[ℝ] Space →L[ℝ] Space) (p i - p i) := by
    rw [sub_self]
    exact matrix_deriv_zero
  have d := (zero.comp (f := fun y => y - p i) (p i) sub).clm_apply b
  have e := ((a.const_mul (-2 : ℝ)).fun_smul sub).fun_add d
  refine e.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [matrix_zero]

private theorem coeff_other (p : Fin n → Space) (q : Fin n → ℝ) (ne : i ≠ j) :
    coeff p q j (p i) = 0 := by
  rw [coeff, Index.factor, prod_eq_zero (mem_erase.mpr ⟨ne, mem_univ _⟩) (by simp), zero_mul]

theorem sum_deriv_site (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    HasFDerivAt (fun x => ∑ j, term p q j x)
      ((-2 * coeff p q i (p i) ^ 2) • ContinuousLinearMap.id ℝ Space) (p i) := by
  have der (j : Fin n) :=
    ((smooth_coeff p q j).differentiable (by norm_num) (p i)).hasFDerivAt.fun_smul
      ((smooth_response p q j).differentiable (by norm_num) (p i)).hasFDerivAt
  convert! HasFDerivAt.fun_sum (u := univ) (fun j _ => der j) using 1
  simp only [response_site, ContinuousLinearMap.smulRight_zero, add_zero]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [response_deriv, smul_smul]
    congr 1
    ring
  intro j _ ne
  rw [coeff_other p q ne.symm, zero_smul]

theorem term_site (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :
    term p q j (p i) = 0 := by simp [term, response_site]

end Clearing

theorem cleared_site (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) (i : Fin n) :
    cleared p q a (p i) = 0 := by
  simp [cleared, Clearing.term_site, Index.cleared_site]

theorem cleared_deriv_site (p : Fin n → Space) (q : Fin n → ℝ) (a : Space) (i : Fin n) :
    fderiv ℝ (cleared p q a) (p i) =
      (-2 * (Index.factor p (univ.erase i) (p i) * q i) ^ 2) • ContinuousLinearMap.id ℝ Space := by
  have d := ((Index.contDiff_cleared p q).differentiable (by norm_num) (p i)).hasFDerivAt
  refine ((Clearing.sum_deriv_site p q i).fun_add (d.norm_sq.smul_const a)).fderiv.trans ?_
  simp [Index.cleared_site, Clearing.coeff]

theorem det_cleared_site_neg (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (a : Space) (i : Fin n) : (fderiv ℝ (cleared p q a) (p i)).det < 0 := by
  have pos : 0 < Index.factor p (univ.erase i) (p i) :=
    prod_pos fun j hj => pow_pos (dist_pos.mpr (hp.ne (mem_erase.mp hj).1.symm)) _
  rw [cleared_deriv_site]
  change LinearMap.det ((-2 * (Index.factor p (univ.erase i) (p i) * q i) ^ 2) •
    (LinearMap.id : Space →ₗ[ℝ] Space)) < 0
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  exact (by decide : Odd 3).pow_neg
    (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero pos.ne' (hq i))))

end
end Max.Hypotheses.PolyMax.Energy
