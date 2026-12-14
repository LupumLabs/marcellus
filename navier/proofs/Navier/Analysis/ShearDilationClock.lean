import Navier.Analysis.ShearFourierBranch

/-!
# The bounded time perturbation on a fixed slab

Integrating the Laplacian separately at each mode absorbs its two
derivatives. The triangular shear identity removes the second shift
in the resolvent.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set

set_option autoImplicit false
noncomputable section

variable {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7) (b : Bool)

private def laplaceRow (k : K) : Series T →ₗ[ℝ] Path T :=
  (-d k) • ((heatForce hT b k).comp (lp.evalₗ (fun _ : K => Path T) 1 k))

private theorem laplaceRow_le (x : Series T) (k : K) : ‖laplaceRow hT b k x‖ ≤ ‖x k‖ := by
  change ‖(-d k) • heatForce hT b k (x k)‖ ≤ _
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (d_nonneg k)]
  exact heatForce_d_le hT b k _

private def laplaceResponse : Series T →ₗ[ℝ] Series T :=
  assemble (laplaceRow hT b) fun x => (series_summable x).of_nonneg_of_le
    (fun _ => norm_nonneg _) (laplaceRow_le hT b x)

private theorem laplaceResponse_le (x : Series T) : ‖laplaceResponse hT b x‖ ≤ ‖x‖ :=
  (norm_le_of_rows (laplaceResponse hT b x) (fun k => ‖x k‖) (series_summable x)
    (laplaceRow_le hT b x)).trans_eq (tsum_norm x)

private theorem laplaceResponse_coeff (x : Series T) (k : K) :
    coeff k (laplaceResponse hT b x) = heatForce hT b k ((-d k) • coeff k x) := by
  change (wt k)⁻¹ • (-d k) • heatForce hT b k (x k) =
    heatForce hT b k ((-d k) • (wt k)⁻¹ • x k)
  rw [map_smul, map_smul, smul_comm]

private theorem laplaceResponse_mem {x : Series T} (hx : x ∈ domain T) :
    laplaceResponse hT b x ∈ domain T := by
  apply domain_of_coeff
  · intro k t
    rw [laplaceResponse_coeff, laplaceResponse_coeff, heatForce_neg]
    apply heatForce_comm
    intro s
    rw [ContinuousMap.smul_apply, map_smul, hx.1.coeff_apply, ContinuousMap.smul_apply]
    simp [d]
  · intro k t
    rw [laplaceResponse_coeff]
    apply heatForce_comm
    intro s
    rw [ContinuousMap.smul_apply, map_smul, hx.2.coeff_apply]

def clockInput : Series T →ₗ[ℝ] Series T :=
  laplaceResponse hT b + (response hT b).comp ((shift b).comp decode)

theorem clockInput_coeff (x : Series T) (k : K) :
    coeff k (clockInput hT b x) =
      heatForce hT b k ((-d k) • coeff k x + shift b (decode x) k) := by
  rw [clockInput, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    map_add, laplaceResponse_coeff, response_coeff, map_add]

private theorem clockInput_mem {x : Series T} (hx : x ∈ domain T) :
    clockInput hT b x ∈ domain T :=
  (domain T).add_mem (laplaceResponse_mem hT b hx)
    (response_mem hT b (shift_mem b hx.1.decode))

private theorem resolve_clockInput_le (x : Series T) :
    ‖resolve hT b (clockInput hT b x)‖ ≤ 36 * ‖x‖ := by
  have h := response_weighted hT b _ (shift_weighted_summable b _ (decode_summable x))
  have u := shift_weighted_le b _ (decode_summable x)
  rw [decode_norm] at u
  rw [clockInput, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    map_add, resolve_eq hT b (response _ _ _), shift_response_shift, map_zero, add_zero]
  refine (norm_add_le _ _).trans ?_
  linarith only [h, u, resolve_le hT b (laplaceResponse hT b x), laplaceResponse_le hT b x,
    norm_nonneg x]

private def clockLinear : Trajectory T →ₗ[ℝ] Trajectory T :=
  (((resolve hT b).comp (clockInput hT b)).comp (domain T).subtype).codRestrict (domain T)
    fun x => resolve_mem hT b (clockInput_mem hT b x.property)

/-- Zero-data response to the full linear generator on trajectories. -/
def clock : Trajectory T →L[ℝ] Trajectory T :=
  (clockLinear hT b).mkContinuous 36 fun x => resolve_clockInput_le hT b x.val

theorem clock_val (x : Trajectory T) :
    (clock hT b x).val = resolve hT b (clockInput hT b x.val) := rfl

theorem clock_apply_le (x : Trajectory T) : ‖clock hT b x‖ ≤ 36 * ‖x‖ :=
  resolve_clockInput_le hT b x.val

theorem clock_le : ‖clock hT b‖ ≤ 36 :=
  (clock hT b).opNorm_le_bound (by norm_num) (clock_apply_le hT b)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.clock_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.clock_le
