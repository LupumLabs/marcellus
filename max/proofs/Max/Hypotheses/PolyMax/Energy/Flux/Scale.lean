import Max.Hypotheses.PolyMax.Energy.Flux.Cutoff
import Max.Hypotheses.PolyMax.Energy.Ratio.Test
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Scaling a Laplacian test in three dimensions

Volume contributes three powers of the radius and two derivatives
remove two. The remaining power cancels an inverse-distance singularity.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Laplacian

set_option autoImplicit false
noncomputable section

variable {ψ : Space → ℝ} {r : ℝ}

theorem laplacian_bump (h : ContDiff ℝ 2 ψ) (c : Space) (r : ℝ) (x : Space) :
    (Δ (bump ψ c r)) x = r⁻¹ ^ 2 * (Δ ψ) (r⁻¹ • (x - c)) := by
  have e : iteratedFDeriv ℝ 2 (bump ψ c r) x =
      r⁻¹ ^ 2 • iteratedFDeriv ℝ 2 ψ (r⁻¹ • (x - c)) := by
    unfold bump
    rw [iteratedFDeriv_comp_sub (f := fun y : Space => ψ (r⁻¹ • y)),
      iteratedFDeriv_comp_const_smul (i := 2) _ (by simpa using h)]
  let v := EuclideanSpace.basisFun (Fin 3) ℝ
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ v, e,
    ContinuousMultilinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem integral_rescale (g : Space → ℝ) (c : Space) (hr : 0 < r) :
    (∫ x, g x) = ∫ y, r^3 * g (c + r • y) := by
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => g (c + x)) r,
    integral_add_left_eq_self, show Module.finrank ℝ Space = 3 by simp [Space],
    abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),
    one_mul]

theorem integrable_of_rescale {g : Space → ℝ} (c : Space) (hr : 0 < r)
    (hint : Integrable fun y => r^3 * g (c + r • y)) : Integrable g := by
  have hf := ((hint.const_mul (r ^ 3)⁻¹).comp_smul (inv_ne_zero hr.ne')).comp_add_left (-c)
  refine hf.congr (Eventually.of_forall fun x => ?_)
  simp only [smul_inv_smul₀ hr.ne', add_neg_cancel_left, inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]

private theorem rescale_test (h : ContDiff ℝ 2 ψ) (f : Space → ℝ) (c : Space) (hr : 0 < r) :
    (fun y => r^3 * (f (c + r • y) * (Δ (bump ψ c r)) (c + r • y))) =
      fun y => r * f (c + r • y) * (Δ ψ) y := by
  funext y
  rw [laplacian_bump h, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  field_simp

theorem test_bump (h : ContDiff ℝ 2 ψ) (f : Space → ℝ) (c : Space) (hr : 0 < r) :
    (∫ x, f x * (Δ (bump ψ c r)) x) =
      ∫ y, r * f (c + r • y) * (Δ ψ) y := by
  rw [integral_rescale _ c hr, rescale_test h f c hr]

theorem integrable_test_bump (h : ContDiff ℝ 2 ψ) (f : Space → ℝ) (c : Space) (hr : 0 < r)
    (hint : Integrable fun y => r * f (c + r • y) * (Δ ψ) y) :
    Integrable fun x => f x * (Δ (bump ψ c r)) x := by
  apply integrable_of_rescale c hr
  rwa [rescale_test h f c hr]

private theorem sum_laplacian {ι : Type*} (I : Finset ι) (g : ι → Space → ℝ)
    (h : ∀ i, ContDiff ℝ 2 (g i)) (x : Space) :
    (Δ (fun y => ∑ i ∈ I, g i y)) x = ∑ i ∈ I, (Δ (g i)) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [InnerProductSpace.laplacian_const]
  | @insert i I hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((h i).contDiffAt.laplacian_add
      (ContDiff.sum (s := I) fun j _ => h j).contDiffAt).trans (congrArg (_ + ·) ih)

theorem test_cutoff {n : ℕ} (h : ContDiff ℝ 2 ψ) (f : Space → ℝ) (p : Fin n → Space)
    {t : ℝ} (outer : Integrable fun x => f x * (Δ (bump ψ 0 t⁻¹)) x)
    (inner : ∀ i, Integrable fun x => f x * (Δ (bump ψ (p i) t)) x) :
    (∫ x, f x * (Δ (cutoff ψ p t)) x) =
      (∫ x, f x * (Δ (bump ψ 0 t⁻¹)) x) - ∑ i, ∫ x, f x * (Δ (bump ψ (p i) t)) x := by
  have sub (x : Space) : (Δ (cutoff ψ p t)) x =
      (Δ (bump ψ 0 t⁻¹)) x - ∑ i, (Δ (bump ψ (p i) t)) x := by
    refine ((bump_smooth h 0 t⁻¹).contDiffAt.laplacian_sub
      (ContDiff.sum (s := Finset.univ) fun i _ => bump_smooth h (p i) t).contDiffAt).trans ?_
    exact congrArg (_ - ·) (sum_laplacian _ _ (fun i => bump_smooth h (p i) t) x)
  simp_rw [sub, mul_sub, Finset.mul_sum]
  rw [integral_sub outer (integrable_finsetSum _ (fun i _ => inner i)),
    integral_finsetSum _ (fun i _ => inner i)]

end
end Max.Hypotheses.PolyMax.Energy.Flux
