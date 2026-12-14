import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Mass
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Rows

/-! The origin report uses the gravity and capillary part of the energy norm.
The same bound applies at every horizontal point on the retained chart. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.Semantics.FreeSurfaceHorizontalRealization
open Wake (coefficientSurface coefficientSurfaceEnergy)
open Continuation (heightRow)
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def elevationFactor (p : RationalParameters) : ℚ :=
  2 * ∑ m : Fin 3, (p.restoring (responseBand.frequency m))⁻¹

theorem elevationFactor_cast (p : RationalParameters) :
    (elevationFactor p : ℝ) = 2 * ∑ m : Fin 3, (p.parameters.restoring (responseBand.frequency m))⁻¹ := by
  simp only [elevationFactor, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_inv, p.restoring_cast]

theorem elevationFactor_nonneg (p : RationalParameters) : 0 ≤ (elevationFactor p : ℝ) := by
  rw [elevationFactor_cast]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ =>
    inv_nonneg.mpr (p.parameters.restoring_pos (responseBand.frequency m)).le)

def elevationAllowanceSquared (c : Trajectory) (inverse : CheckedInverse c.parametersQ c.order) : ℚ :=
  elevationFactor c.parametersQ * massAllowance inverse (rowCap c)

theorem coefficientSurface_sq_le (p : RationalParameters) (x : Fin 3 → Coefficients) (point : Horizontal) :
    coefficientSurface p.parameters x point ^ 2 ≤
      (elevationFactor p : ℝ) * (2 * coefficientSurfaceEnergy p.parameters x) := by
  let C (m : Fin 3) := p.parameters.restoring (responseBand.frequency m)
  let phase (m : Fin 3) := quadrature (responseBand.frequency m).wavevector (p.parameters.fundamental • point)
  have Cpos (m) : 0 < C m := p.parameters.restoring_pos (responseBand.frequency m)
  have phaseNorm (m : Fin 3) : ∑ ph : Fin 2, (phase m ph) ^ 2 = 2 := by
    have norm := congrArg (fun v : ℝ => v ^ 2)
      (quadrature_norm (responseBand.frequency m).wavevector (p.parameters.fundamental • point))
    simpa only [phase, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using norm
  let r (i : Fin 3 × Fin 2) := phase i.1 i.2 * x i.1 heightRow i.2
  let f (i : Fin 3 × Fin 2) := (phase i.1 i.2) ^ 2 / C i.1
  let g (i : Fin 3 × Fin 2) := C i.1 * (x i.1 heightRow i.2) ^ 2
  have bound := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := r) (f := f) (g := g) Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (Cpos i.1).le)
    (fun i _ => mul_nonneg (Cpos i.1).le (sq_nonneg _)) (fun i _ => by
      dsimp only [r, f, g]
      rw [← mul_assoc, div_mul_cancel₀ _ (Cpos i.1).ne', mul_pow])
  have elevation : (∑ i, r i) = coefficientSurface p.parameters x point := by
    simp only [r, Fintype.sum_prod_type, coefficientSurface, FreeSurfaceResponse.physicalHeight,
      bandHeight, height, PiLp.inner_apply, Real.inner_apply, phase]
  have factor : (∑ i, f i) = (elevationFactor p : ℝ) := by
    rw [elevationFactor_cast, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (∑ ph, (phase m ph) ^ 2 / C m) = 2 * (C m)⁻¹
    rw [← Finset.sum_div, phaseNorm, div_eq_mul_inv]
  have potential : (∑ i, g i) = 2 * coefficientSurfaceEnergy p.parameters x := by
    simp only [g, Fintype.sum_prod_type, coefficientSurfaceEnergy, Finset.mul_sum, C]
    ring
  rwa [elevation, factor, potential] at bound

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
