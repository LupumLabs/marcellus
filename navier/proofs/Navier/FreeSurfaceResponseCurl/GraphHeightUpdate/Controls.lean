import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.ProjectionPower
import Navier.FreeSurfaceResponseCurl.GraphFlux.Controls

/-! The flat-graph control and a fixed-graph, sign-changing velocity
control distinguish signed height from time-averaged rate power. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate (PhaseVector)
open GraphWindImpulse (Trajectory)
open GraphFlux (graphFlux)
open GraphFlux.Controls (controlHeight controlVelocity control_flux_sub_flat)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

theorem flat_graph_impulse_zero (c : Trajectory) (flat : ∀ θ, c.graph θ = 0) :
    impulse c = 0 := by
  funext x
  simp only [impulse, fun θ => rate_of_flat_graph c θ (flat θ) x,
    intervalIntegral.integral_zero, mul_zero, Pi.zero_apply]

theorem flat_graph_spectrum_zero (c : Trajectory) (flat : ∀ θ, c.graph θ = 0) :
    spectrum c = 0 := by
  have same : GraphFlux.ExactSpectrum.lift (spectrum c) = 0 := by
    apply GraphFlux.Spectrum.evaluate_ext
    intro x
    simpa only [GraphFlux.ExactSpectrum.value, RingHom.comp_apply, smul_smul,
      mul_inv_cancel₀ c.parameters.fundamental_pos.ne', one_smul, flat_graph_impulse_zero c flat,
      Pi.zero_apply, Complex.ofReal_zero, map_zero] using value_spectrum c (c.parameters.fundamental⁻¹ • x)
  apply AddMonoidAlgebra.ext
  intro k
  have coeff := congrArg (fun a : GraphFlux.Spectrum => a k) same
  change GraphFlux.ExactSpectrum.lift (spectrum c) k = 0 at coeff
  apply GraphFlux.ExactSpectrum.complexRadical_injective
  change GraphFlux.ExactSpectrum.complexRadical (spectrum c k) = GraphFlux.ExactSpectrum.complexRadical 0
  rwa [map_zero, ← GraphFlux.ExactSpectrum.lift_coeff]

private def harmonicWave (m : Fin 3) : Wavevector := ![(m.val : ℤ) + 1, 0]

private def harmonicBand : Band (Fin 3) where
  frequency m := ⟨harmonicWave m, by
    intro zero
    have axis := congrFun zero 0
    simp [harmonicWave] at axis
    omega⟩
  distinct := by
    intro i j same
    have axis := congrFun same 0
    simp [harmonicWave] at axis
    exact Fin.ext axis
  noOpposite := by
    intro i j same
    have axis := congrFun same 0
    simp only [harmonicWave, Pi.neg_apply, Matrix.cons_val_zero] at axis
    omega

private def harmonicAmplitudes : Fin 3 → PhaseVector :=
  fun m => WithLp.toLp 2 ![(![1 / 128, Real.sqrt 2 / 4, 3 / 128] : Fin 3 → ℝ) m, 0]

private theorem baseRate_eq (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) (x : Horizontal) :
    graphFlux (controlVelocity p) (controlHeight p) x - graphFlux (controlVelocity p) 0 x =
      bandHeight harmonicBand harmonicAmplitudes x := by
  rw [control_flux_sub_flat p depth fundamental]
  simp only [bandHeight, harmonicBand, harmonicAmplitudes, height_apply, harmonicWave, angle,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Int.cast_zero, Int.cast_one, Int.cast_add, Int.cast_natCast,
    Fin.val_zero, Fin.val_one]
  norm_num
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem baseRatePower (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    normalizedMean p (fun x =>
      (graphFlux (controlVelocity p) (controlHeight p) x - graphFlux (controlVelocity p) 0 x) ^ 2) =
      1029 / 8192 := by
  simp_rw [baseRate_eq p depth fundamental]
  simp only [normalizedMean, fundamental, inv_one, one_smul, bandHeight_mean_square]
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
    harmonicAmplitudes, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, RCLike.inner_apply, RCLike.conj_to_real]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- A fixed graph and the one-wave Cartesian velocity multiplied by
`θ - 1/2`. The graph and velocity are prescribed independently here. -/
def cancellationRate (p : Parameters) (θ : ℝ) (x : Horizontal) : ℝ :=
  let v : Transport.SlabVelocity := fun z y i => (θ - 1 / 2) * controlVelocity p z y i
  graphFlux v (controlHeight p) x - graphFlux v 0 x

theorem cancellationRate_factor (p : Parameters) (θ : ℝ) (x : Horizontal) :
    cancellationRate p θ x = (θ - 1 / 2) *
      (graphFlux (controlVelocity p) (controlHeight p) x - graphFlux (controlVelocity p) 0 x) := by
  unfold cancellationRate
  dsimp only
  rw [GraphFlux.graphFlux_flat, GraphFlux.graphFlux_flat]
  simp only [GraphFlux.graphFlux, Finset.mul_sum, mul_sub, mul_assoc]

/-- The integrated signed height is zero at every point although the time
average of spatial rate power is the strictly positive `343/32768` m²/s². -/
theorem temporal_cancellation_counterexample (p : Parameters) (depth : p.physical.1.depth = 1)
    (fundamental : p.fundamental = 1) :
    (∀ x, (3 / 16 : ℝ) * (∫ θ in (0 : ℝ)..1, cancellationRate p θ x) = 0) ∧
      (∫ θ in (0 : ℝ)..1, normalizedMean p (fun x => cancellationRate p θ x ^ 2)) =
        343 / 32768 := by
  have firstPower : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by simp
  have moment : (∫ t in (0 : ℝ)..1, t - 1 / 2) = 0 := by
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => (1 / 2 : ℝ))
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      firstPower, intervalIntegral.integral_const]
    norm_num
  have variance : (∫ t in (0 : ℝ)..1, (t - 1 / 2) ^ 2) = 1 / 12 := by
    have expand : (fun t : ℝ => (t - 1 / 2) ^ 2) = fun t => t ^ 2 - t + 1 / 4 :=
      funext fun t => by ring
    have polynomial : Continuous (fun t : ℝ => t ^ 2 - t) := (continuous_id.pow 2).sub continuous_id
    rw [expand, intervalIntegral.integral_add (polynomial.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_sub
      (f := fun t : ℝ => t ^ 2) (g := fun t : ℝ => t)
      ((continuous_id.pow 2).intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      integral_pow, firstPower, intervalIntegral.integral_const]
    norm_num
  constructor
  · intro x
    simp only [cancellationRate_factor, intervalIntegral.integral_mul_const, moment, zero_mul, mul_zero]
  · simp only [cancellationRate_factor, mul_pow, GraphKinetic.normalizedMean_const_mul,
      baseRatePower p depth fundamental, intervalIntegral.integral_mul_const, variance]
    norm_num

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
