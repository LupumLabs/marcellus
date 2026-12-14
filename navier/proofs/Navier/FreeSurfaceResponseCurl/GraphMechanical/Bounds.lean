import Navier.FreeSurfaceResponseCurl.GraphMechanical.Law
import Navier.FreeSurfaceResponseCurl.GraphMechanical.BoundsGeometry

/-! Signed mean enclosures for the polynomial storage and work. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Transport GraphStress
open scoped ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def heightLaplacian (eta : Horizontal → ℝ) (x : Horizontal) : ℝ :=
  GraphStress.laplacian (heightHessian eta x)

def heightHessianContraction (eta : Horizontal → ℝ) (x : Horizontal) : ℝ :=
  hessianContraction (heightGradient eta x) (heightHessian eta x)

/-- The numerator bounds can be obtained on the products before taking the
supremum, retaining correlations with the graph flux and the kinematic gap. -/
structure WorkEnvelopes (v : SlabVelocity) (eta e : Horizontal → ℝ)
    (load : Horizontal → GraphStress.Vector) where
  q : ℝ
  slopeRate : ℝ
  loadVelocity : ℝ
  laplacianFlux : ℝ
  hessianFlux : ℝ
  laplacianSlip : ℝ
  hessianSlip : ℝ
  q_le : ∀ x, heightSlopeSquare eta x ≤ q
  slopeRate_le : ∀ x, |slopeRateProduct eta e x| ≤ slopeRate
  loadVelocity_le : ∀ x, |loadVelocityProduct v eta load x| ≤ loadVelocity
  laplacianFlux_le : ∀ x, |heightLaplacian eta x * GraphFlux.graphFlux v eta x| ≤ laplacianFlux
  hessianFlux_le : ∀ x, |heightHessianContraction eta x * GraphFlux.graphFlux v eta x| ≤ hessianFlux
  laplacianSlip_le : ∀ x, |heightLaplacian eta x * kinematicGap v eta e x| ≤ laplacianSlip
  hessianSlip_le : ∀ x, |heightHessianContraction eta x * kinematicGap v eta e x| ≤ hessianSlip

theorem normalizedMean_const (p : Parameters) (c : ℝ) : normalizedMean p (fun _ => c) = c :=
  patchMean_const c

theorem normalizedMean_mono (p : Parameters) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ x, f x ≤ g x) :
    normalizedMean p f ≤ normalizedMean p g := by
  have mean := GraphKinetic.normalizedMean_nonneg p (fun x => sub_nonneg.mpr (hle x))
  rw [GraphKinetic.normalizedMean_sub p hg hf] at mean
  exact sub_nonneg.mp mean

private theorem normalizedMean_difference_abs_le (p : Parameters) {f g : Horizontal → ℝ}
    (hf : Continuous f) (hg : Continuous g) {m : ℝ} (bound : ∀ x, |f x - g x| ≤ m) :
    |normalizedMean p f - normalizedMean p g| ≤ m := by
  rw [← GraphKinetic.normalizedMean_sub p hf hg]
  have c : Continuous (fun x => f x - g x) := hf.sub hg
  apply abs_le.mpr
  constructor
  · simpa only [normalizedMean_const] using
      normalizedMean_mono p continuous_const c (fun x => (abs_le.mp (bound x)).1)
  · simpa only [normalizedMean_const] using
      normalizedMean_mono p c continuous_const (fun x => (abs_le.mp (bound x)).2)

private theorem abs_mul_le_mul_of_bounds {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The signed approximations use numerator bounds for their errors. The
storage interval is one-sided because the area polynomial is an upper bound. -/
theorem surfaceWork_bounds (p : Parameters) {v : SlabVelocity} {pressure : SlabScalar}
    {eta e : Horizontal → ℝ} {load : Horizontal → GraphStress.Vector}
    (hv : SmoothVelocity v) (hp : Continuous (packed pressure))
    (heta : ContDiff ℝ ∞ eta) (he : ContDiff ℝ ∞ e) (hload : ∀ i, Continuous (fun x => load x i))
    (b : WorkEnvelopes v eta e load) :
    let γ := p.physical.1.surfaceTension
    let a := areaError b.q
    let t := slopeError b.q
    let d := hessianError b.q
    capillaryEnergy .polynomial p eta - γ * a ≤ capillaryEnergy .exact p eta ∧
    capillaryEnergy .exact p eta ≤ capillaryEnergy .polynomial p eta ∧
    |capillaryPower .exact p eta e - capillaryPower .polynomial p eta e| ≤ γ * t * b.slopeRate ∧
    |airWork .exact p v eta load - airWork .polynomial p v eta load| ≤ a * b.loadVelocity ∧
    |tractionWork .exact p v pressure eta load - tractionWork .polynomial p v pressure eta load| ≤
      a * b.loadVelocity + γ * (t * b.laplacianFlux + d * b.hessianFlux) ∧
    |surfaceSlipWork .exact p v eta e - surfaceSlipWork .polynomial p v eta e| ≤
      γ * (t * b.laplacianSlip + d * b.hessianSlip) := by
  let γ := p.physical.1.surfaceTension
  have γnonneg : 0 ≤ γ := p.physical.2.surfaceTension.le
  have qnonneg := heightSlopeSquare_nonneg eta
  let κ (x : Horizontal) := GraphStress.curvature (heightGradient eta x) (heightHessian eta x)
  let κhat (x : Horizontal) := curvaturePolynomial (heightGradient eta x) (heightHessian eta x)
  have capDiff (x : Horizontal) :
      capillaryEnergyDensity .exact p eta x - capillaryEnergyDensity .polynomial p eta x =
        γ * (graphArea (heightSlopeSquare eta x) - areaPolynomial (heightSlopeSquare eta x)) := by
    simp only [capillaryEnergyDensity, SurfaceModel.area, γ]
    ring
  have airDiff (x : Horizontal) :
      airWorkDensity .exact v eta load x - airWorkDensity .polynomial v eta load x =
        (graphArea (heightSlopeSquare eta x) - areaPolynomial (heightSlopeSquare eta x)) *
          loadVelocityProduct v eta load x := by
    simp only [airWorkDensity, SurfaceModel.area]
    ring
  have restoreDiff (x : Horizontal) :
      restoring .exact p eta x - restoring .polynomial p eta x = -γ * (κ x - κhat x) := by
    simp only [restoring, SurfaceModel.curvature, κ, κhat, γ]
    ring
  have energyLower :
      capillaryEnergy .polynomial p eta - γ * areaError b.q ≤ capillaryEnergy .exact p eta := by
    have cExact := capillaryEnergyDensity_continuous .exact p heta
    have cProxy := capillaryEnergyDensity_continuous .polynomial p heta
    have continuousDiff :
        Continuous (fun x => capillaryEnergyDensity .exact p eta x - capillaryEnergyDensity .polynomial p eta x) :=
      cExact.sub cProxy
    have lower (x : Horizontal) :
        -γ * areaError b.q ≤ capillaryEnergyDensity .exact p eta x - capillaryEnergyDensity .polynomial p eta x := by
      rw [capDiff]
      have bound := (abs_le.mp (area_error_of_le (qnonneg x) (b.q_le x))).1
      simpa only [neg_mul, mul_neg] using mul_le_mul_of_nonneg_left bound γnonneg
    have mean := normalizedMean_mono p continuous_const continuousDiff lower
    rw [normalizedMean_const, GraphKinetic.normalizedMean_sub p cExact cProxy] at mean
    unfold capillaryEnergy
    linarith
  have energyUpper : capillaryEnergy .exact p eta ≤ capillaryEnergy .polynomial p eta := by
    apply normalizedMean_mono p (capillaryEnergyDensity_continuous .exact p heta)
      (capillaryEnergyDensity_continuous .polynomial p heta)
    intro x
    apply sub_nonpos.mp
    rw [capDiff]
    exact mul_nonpos_of_nonneg_of_nonpos γnonneg
      (sub_nonpos.mpr (sub_nonneg.mp (areaPolynomial_error (qnonneg x)).1))
  have capPowerBound :
      |capillaryPower .exact p eta e - capillaryPower .polynomial p eta e| ≤
        γ * slopeError b.q * b.slopeRate := by
    apply normalizedMean_difference_abs_le p (capillaryPowerDensity_continuous .exact p heta he)
      (capillaryPowerDensity_continuous .polynomial p heta he)
    intro x
    let q := heightSlopeSquare eta x
    have diff : capillaryPowerDensity .exact p eta e x - capillaryPowerDensity .polynomial p eta e x =
        γ * (((graphArea q)⁻¹ - slopePolynomial q) * slopeRateProduct eta e x) := by
      simp only [capillaryPowerDensity, SurfaceModel.slopeFactor, invSqrt_eq_inv_graphArea, γ, q]
      ring
    rw [diff, abs_mul, abs_of_nonneg γnonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_mul_le_mul_of_bounds (slope_error_of_le (qnonneg x) (b.q_le x)) (b.slopeRate_le x)) γnonneg
  have airBound (x : Horizontal) :
      |airWorkDensity .exact v eta load x - airWorkDensity .polynomial v eta load x| ≤
        areaError b.q * b.loadVelocity := by
    rw [airDiff]
    exact abs_mul_le_mul_of_bounds (area_error_of_le (qnonneg x) (b.q_le x)) (b.loadVelocity_le x)
  refine ⟨energyLower, energyUpper, capPowerBound, ?_, ?_, ?_⟩
  · exact normalizedMean_difference_abs_le p (airWorkDensity_continuous .exact hv heta hload)
      (airWorkDensity_continuous .polynomial hv heta hload) airBound
  · apply normalizedMean_difference_abs_le p (tractionWorkDensity_continuous .exact p hv hp heta hload)
      (tractionWorkDensity_continuous .polynomial p hv hp heta hload)
    intro x
    let Q := GraphFlux.graphFlux v eta x
    let D := airWorkDensity .exact v eta load x - airWorkDensity .polynomial v eta load x
    have diff : tractionWorkDensity .exact p v pressure eta load x -
          tractionWorkDensity .polynomial p v pressure eta load x =
        -γ * ((κ x - κhat x) * Q) - D := by
      calc
        _ = (restoring .exact p eta x - restoring .polynomial p eta x) * Q - D := by
          simp only [tractionWorkDensity_eq, D, Q]
          ring
        _ = _ := by rw [restoreDiff]; ring
    rw [diff]
    calc
      |(-γ * ((κ x - κhat x) * Q)) - D| ≤ |-γ * ((κ x - κhat x) * Q)| + |D| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (-γ * ((κ x - κhat x) * Q)) 0 D
      _ ≤ _ := by
        rw [add_comm (areaError _ * _), abs_mul, abs_neg, abs_of_nonneg γnonneg]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (weighted_curvature_error _ _ (b.q_le x) (b.laplacianFlux_le x) (b.hessianFlux_le x)) γnonneg)
          (airBound x)
  · apply normalizedMean_difference_abs_le p (surfaceSlipWorkDensity_continuous .exact p hv heta he.continuous)
      (surfaceSlipWorkDensity_continuous .polynomial p hv heta he.continuous)
    intro x
    have diff : surfaceSlipWorkDensity .exact p v eta e x - surfaceSlipWorkDensity .polynomial p v eta e x =
        -γ * ((κ x - κhat x) * kinematicGap v eta e x) := by
      rw [surfaceSlipWorkDensity, surfaceSlipWorkDensity, ← sub_mul, restoreDiff]
      ring
    rw [diff, abs_mul, abs_neg, abs_of_nonneg γnonneg]
    exact mul_le_mul_of_nonneg_left
      (weighted_curvature_error _ _ (b.q_le x) (b.laplacianSlip_le x) (b.hessianSlip_le x)) γnonneg

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
