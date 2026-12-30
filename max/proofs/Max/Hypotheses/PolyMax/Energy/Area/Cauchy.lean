import Max.Hypotheses.PolyMax.Energy.Area.General
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! # The arctangent coordinates and the Cauchy product test

The coordinate map into the open cube has Jacobian equal to an
unnormalized Cauchy product density. Thus the test mass is π³.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics MeasureTheory Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- The product density before division by π³. -/
def cauchyWeight (a : Space) : ℝ := ∏ i, (1 + (a i) ^ 2)⁻¹

theorem integral_cauchyWeight : ∫ a, cauchyWeight a = π ^ 3 := by
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (fun a : Fin 3 → ℝ => ∏ i, (1 + (a i) ^ 2)⁻¹)).trans ?_
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => (1 + t ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, Fintype.card_fin]

theorem integrable_cauchyWeight : Integrable cauchyWeight :=
  Integrable.of_integral_ne_zero (by rw [integral_cauchyWeight]; positivity)

private def box (a : Space) : Space := WithLp.toLp 2 (fun i => arctan (a i))

private theorem diff_box (a : Space) : DifferentiableAt ℝ box a := by
  rw [differentiableAt_piLp]
  exact fun i => (differentiableAt_arctan _).comp a
    (PiLp.hasFDerivAt_apply 2 a i).differentiableAt

private theorem row_box (a v : Space) (i : Fin 3) :
    fderiv ℝ box a v i = (1 + (a i)^2)⁻¹ * v i := by
  let πi : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := πi.hasFDerivAt.comp a (diff_box a).hasFDerivAt
  have k := (hasDerivAt_arctan' (a i)).comp_hasFDerivAt a (πi.hasFDerivAt)
  exact congrArg (fun L : Space →L[ℝ] ℝ => L v) (h.unique k)

private theorem det_box (a : Space) : (fderiv ℝ box a).det = cauchyWeight a := by
  let b := PiLp.basisFun 2 ℝ (Fin 3)
  have eq : LinearMap.toMatrix b b (fderiv ℝ box a).toLinearMap =
      Matrix.diagonal (fun i => (1 + (a i)^2)⁻¹) := by
    ext i j
    simp only [b, LinearMap.toMatrix_apply, PiLp.basisFun_repr, ContinuousLinearMap.coe_coe,
      row_box, PiLp.basisFun_apply, PiLp.single_apply, Matrix.diagonal_apply]
    split <;> simp_all
  change LinearMap.det (fderiv ℝ box a).toLinearMap = _
  rw [← LinearMap.det_toMatrix b, eq, Matrix.det_diagonal]
  rfl

theorem det_angles (hx : domain p q x) :
    (fderiv ℝ (angles p q) x).det =
      cauchyWeight (level p q x) * (fderiv ℝ (level p q) x).det := by
  change (fderiv ℝ (box ∘ level p q) x).det = _
  rw [fderiv_comp x (diff_box _) (diff_level hx.1 hx.2)]
  change LinearMap.det ((fderiv ℝ box (level p q x)).toLinearMap.comp
    (fderiv ℝ (level p q) x).toLinearMap) = _
  rw [LinearMap.det_comp, ← det_box]

theorem integrable_det_angles (p : Fin n → Space) (q : Fin n → ℝ) :
    IntegrableOn (fun x => (fderiv ℝ (angles p q) x).det) {x | domain p q x} :=
  (integrable_pull p q integrable_cauchyWeight).congr_fun (fun _ hx => (det_angles hx).symm)
    (domain_open p q).measurableSet

theorem area_cauchy (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∫ x in {x | domain p q x}, cauchyWeight (level p q x) * (fderiv ℝ (level p q) x).det =
      π ^ 3 * (({x | Equilibrium p q x}.ncard : ℝ) - n) := by
  rw [area hp hq far reg integrable_cauchyWeight, integral_cauchyWeight, mul_comm]

/-- The signed Jacobian in bounded coordinates integrates to π³ times
the excess of physical equilibria over sites. -/
theorem area_angles (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∫ x in {x | domain p q x}, (fderiv ℝ (angles p q) x).det =
      π ^ 3 * (({x | Equilibrium p q x}.ncard : ℝ) - n) :=
  (setIntegral_congr_fun (domain_open p q).measurableSet fun _ hx => det_angles hx).trans
    (area_cauchy hp hq far reg)

end
end Max.Hypotheses.PolyMax.Energy
