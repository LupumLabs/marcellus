import Navier.Analysis.ShearFourierDomain
import Navier.Analysis.ShearFourierHeat

/-!
# Diagonal heat operators on the full lattice

Integrate each mode before taking the time supremum. One derivative of
gain converts an unweighted source to a weighted solution. The separate
duration estimate controls shifts on already weighted paths.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7) (b : Bool)

private def freeRow (k : K) : Series T →ₗ[ℝ] Path T :=
  (heatFree hT b k).comp ((ContinuousMap.evalCLM ℝ (heatTime hT b)).toLinearMap.comp
    (lp.evalₗ (fun _ : K => Path T) 1 k))

private theorem freeRow_le (x : Series T) (k : K) : ‖freeRow hT b k x‖ ≤ ‖x k‖ :=
  (heatFree_le hT b k _).trans ((x k).norm_coe_le_norm _)

def thermal : Series T →ₗ[ℝ] Series T :=
  assemble (freeRow hT b) fun x => (series_summable x).of_nonneg_of_le
    (fun _ => norm_nonneg _) (freeRow_le hT b x)

theorem thermal_le (x : Series T) : ‖thermal hT b x‖ ≤ ‖x‖ :=
  (norm_le_of_rows (thermal hT b x) (fun k => ‖x k‖) (series_summable x) (freeRow_le hT b x)).trans_eq (tsum_norm x)

theorem thermal_coeff (x : Series T) (k : K) :
    coeff k (thermal hT b x) = heatFree hT b k (coeff k x (heatTime hT b)) := by
  change (wt k)⁻¹ • heatFree hT b k (x k (heatTime hT b)) =
    heatFree hT b k ((wt k)⁻¹ • x k (heatTime hT b))
  rw [map_smul]

theorem thermal_mem {x : Series T} (hx : x ∈ domain T) : thermal hT b x ∈ domain T := by
  apply domain_of_coeff
  · intro k t
    rw [thermal_coeff, thermal_coeff, heatFree_comm, hx.1.coeff_apply, heatFree_neg]
  · intro k t
    rw [thermal_coeff, heatFree_comm, hx.2.coeff_apply]

private def integralRow (k : K) : Series T →ₗ[ℝ] Path T :=
  wt k • ((heatForce hT b k).comp (lp.evalₗ (fun _ : K => Path T) 1 k))

private theorem integralRow_norm (x : Series T) (k : K) :
    ‖integralRow hT b k x‖ = wt k * ‖heatForce hT b k (x k)‖ := by
  change ‖wt k • heatForce hT b k (x k)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (wt_pos k).le]

private theorem integralRow_le (x : Series T) (k : K) : ‖integralRow hT b k x‖ ≤ ‖x k‖ := by
  rw [integralRow_norm]
  exact heatForce_wt_le hT b k _

def response : Series T →ₗ[ℝ] Series T :=
  assemble (integralRow hT b) fun x => (series_summable x).of_nonneg_of_le
    (fun _ => norm_nonneg _) (integralRow_le hT b x)

theorem response_le (x : Series T) : ‖response hT b x‖ ≤ ‖x‖ :=
  (norm_le_of_rows (response hT b x) (fun k => ‖x k‖) (series_summable x) (integralRow_le hT b x)).trans_eq (tsum_norm x)

theorem response_weighted (x : Series T) (hx : Summable fun k => wt k * ‖x k‖) :
    ‖response hT b x‖ ≤ 0.7 * ∑' k, wt k * ‖x k‖ := by
  rw [← tsum_mul_left]
  apply norm_le_of_rows _ _ (hx.mul_left 0.7)
  intro k
  change ‖integralRow hT b k x‖ ≤ _
  rw [integralRow_norm, mul_left_comm (0.7:ℝ)]
  exact mul_le_mul_of_nonneg_left (heatForce_le hT b k _) (wt_pos k).le

theorem response_coeff (x : Series T) (k : K) :
    coeff k (response hT b x) = heatForce hT b k (x k) :=
  inv_smul_smul₀ (wt_pos k).ne' (heatForce hT b k (x k))

theorem response_mem {x : Series T} (hx : x ∈ domain T) : response hT b x ∈ domain T := by
  apply domain_of_coeff
  · intro k t
    rw [response_coeff, response_coeff, heatForce_neg]
    exact heatForce_comm hT b k reflect _ _ (hx.1 k) t
  · intro k t
    rw [response_coeff]
    exact heatForce_comm hT b k (proj k) _ _ (hx.2 k) t

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.response_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.response_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.response_weighted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.response_weighted
