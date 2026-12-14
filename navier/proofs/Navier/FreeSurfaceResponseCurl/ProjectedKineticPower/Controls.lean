import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Physical
import Navier.FreeSurfaceResponseCurl.GraphKinetic.ControlsSlip

/-! A smooth flat-graph control with zero mean defect and nonzero kinetic power. -/

namespace Navier.FreeSurfaceResponseCurl.ProjectedKineticPower

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate (PhaseVector)
open GraphFlux (graphFlux)
open GraphKinetic (advectiveBulk advectiveBulk_eq_top_flux kineticDensity movingBoundaryPower
  PeriodicVelocity value_continuous kineticDensity_smooth graphFlux_continuous
  normalizedMean_sub normalizedMean_const_mul surfaceSlip)
open GraphKinetic.Controls (slipVelocity transverseRate controlOrder heightRate heightRateCoefficients)
open ReciprocalGraph (project phaseField)
open Stretching (cartesianGradient)
open Transport (SlabVelocity SmoothVelocity)
open Polynomial
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Keep the physical `(1,0)` pair. The vertical flux of the control is the
orthogonal physical `(0,2)` cosine pair. -/
def controlBand : Band (Fin 1) where
  frequency := fun _ => responseBand.frequency 0
  distinct := fun _ _ _ => Subsingleton.elim _ _
  noOpposite := fun _ _ => responseBand.noOpposite 0 0

private def controlPoloidal : DepthPolynomials :=
  fun m ph => if m = 1 ∧ ph = 0 then C (Real.sqrt 2)⁻¹ * (C 3 * X ^ 2 - C 2 * X ^ 3) else 0

private def controlTransverse (p : Parameters) : DepthPolynomials :=
  Projection.realActiveProfile controlOrder (transverseRate p ![1, 0, 1]) .transverse

/-- The top vertical mode has zero vertical shape derivative, so the top
horizontal velocity is the existing transverse triad. -/
def controlVelocity (p : Parameters) : SlabVelocity := physicalVelocity p controlPoloidal (controlTransverse p)

private theorem slipVelocity_poly (p : Parameters) :
    slipVelocity p = physicalVelocity p 0 (controlTransverse p) := by
  unfold slipVelocity GraphKinetic.Controls.transverseVelocity Projection.activeVelocity controlTransverse
  congr 1
  funext m ph
  simp [Projection.realActiveProfile, transverseRate]

private theorem flatChart (p : Parameters) : depthCoordinate p 0 = 1 := by
  simp [depthCoordinate, p.physical.2.depth.ne']

private theorem poloidal_top (m : Fin 3) : evaluateDepth controlPoloidal m 1 = heightRateCoefficients m := by
  apply PiLp.ext
  intro ph
  change (controlPoloidal m ph).eval 1 =
    (![if m = 1 then (Real.sqrt 2)⁻¹ else 0, 0] : Fin 2 → ℝ) ph
  fin_cases ph
  · by_cases hm : m = 1 <;> norm_num [controlPoloidal, hm]
  · simp [controlPoloidal]

private theorem poloidal_slope_top (m : Fin 3) :
    evaluateDepth (differentiateDepth controlPoloidal) m 1 = evaluateDepth (differentiateDepth 0) m 1 := by
  apply PiLp.ext
  intro ph
  change ((controlPoloidal m ph).derivative).eval 1 = ((0 : Polynomial ℝ).derivative).eval 1
  by_cases active : m = 1 ∧ ph = 0
  · norm_num [controlPoloidal, active, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow]
  · simp [controlPoloidal, active]

private theorem control_top_horizontal (p : Parameters) (x : Horizontal) (i : Fin 2) :
    controlVelocity p 0 x i.castSucc = slipVelocity p 0 x i.castSucc := by
  fin_cases i <;>
    simp [controlVelocity, slipVelocity_poly, physicalVelocity, flatChart,
      FreeSurfaceResponseVerticalEnstrophy.horizontalVelocity, poloidal_slope_top]

private theorem control_top_vertical (p : Parameters) (x : Horizontal) :
    controlVelocity p 0 x 2 = heightRate p x := by
  change physicalHeight p (fun m => evaluateDepth controlPoloidal m (depthCoordinate p 0)) x = _
  simp only [flatChart, poloidal_top, heightRate]

private theorem control_bed (p : Parameters) (x : Horizontal) :
    controlVelocity p (-p.physical.1.depth) x 2 = 0 := by
  apply GraphFlux.physicalVelocity_bed_vertical_zero
  intro m ph
  by_cases active : m = 1 ∧ ph = 0 <;> simp [controlPoloidal, active]

private theorem control_flux (p : Parameters) : graphFlux (controlVelocity p) 0 = heightRate p := by
  funext x
  rw [GraphFlux.graphFlux_flat, control_top_vertical]

private theorem control_project_zero (p : Parameters) : project p controlBand (heightRate p) = 0 := by
  let a : PhaseVector := WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, 0]
  have root : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have synth (x : Horizontal) : heightRate p x =
      height (responseBand.frequency 1).wavevector a (p.fundamental • x) := by
    rw [GraphKinetic.Controls.heightRate_eq, GraphKinetic.Controls.cosine, height_apply]
    simp [a, root]
  funext m ph
  simp only [project, synth, phaseField, controlBand, Pi.zero_apply,
    normalizedMean, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne', one_smul]
  rw [patchMean_height_product,
    if_neg (fun same => (show (1 : Fin 3) ≠ 0 by decide) (responseBand.distinct same)),
    if_neg (responseBand.noOpposite 1 0), add_zero]

private theorem mean_physical_cos (p : Parameters) (wave : Wavevector) :
    normalizedMean p (fun x => Real.cos (angle wave (p.fundamental • x))) = if wave = 0 then 1 else 0 := by
  simp only [normalizedMean, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne', one_smul, patchMean_cos]

private theorem control_cubic_mean (p : Parameters) : normalizedMean p (fun x => heightRate p x ^ 3) = 0 := by
  let b : Wavevector := ![0, 2]
  let triple : Wavevector := ![0, 6]
  have bne : b ≠ 0 := by decide
  have tripleNe : triple ≠ 0 := by decide
  have field (x : Horizontal) : heightRate p x ^ 3 = (1 / 4 : ℝ) *
      (Real.cos (angle triple (p.fundamental • x)) + 3 * Real.cos (angle b (p.fundamental • x))) := by
    rw [GraphKinetic.Controls.heightRate_eq, GraphKinetic.Controls.cosine]
    have bandWave : (responseBand.frequency 1).wavevector = b := by simp [b, catalogue_words]
    rw [bandWave]
    have angleTriple (y : Horizontal) : angle triple y = 3 * angle b y := by simp [triple, b, angle]; ring
    rw [angleTriple, Real.cos_three_mul]
    ring
  simp_rw [field, normalizedMean_const_mul]
  have continuous (wave : Wavevector) :
      Continuous (fun x : Horizontal => Real.cos (angle wave (p.fundamental • x))) := by
    unfold angle
    fun_prop
  rw [GraphKinetic.normalizedMean_add p (continuous triple) ((continuous b).const_mul 3),
    normalizedMean_const_mul, mean_physical_cos, mean_physical_cos, if_neg tripleNe, if_neg bne]
  ring

private theorem control_density (p : Parameters) (x : Horizontal) :
    kineticDensity p.physical.1.density (controlVelocity p) 0 x =
      kineticDensity p.physical.1.density (slipVelocity p) 0 x +
        p.physical.1.density / 2 * heightRate p x ^ 2 := by
  have top (i : Fin 2) := control_top_horizontal p x i
  have baseVertical : slipVelocity p 0 x 2 = 0 :=
    (GraphFlux.graphFlux_flat _ _).symm.trans ((GraphKinetic.Controls.mean_zero_defect_has_kinetic_power p).1 x)
  unfold kineticDensity
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    top 0, top 1, control_top_vertical, baseVertical]
  ring

/-- A true projected height-rate defect has zero period mean and strictly
negative kinetic power in this finite, divergence-free flat-graph control. -/
theorem flat_omitted_flux_control (p : Parameters) :
    let u := controlVelocity p
    let q := graphFlux u 0
    let e := projectField p controlBand q
    e = 0 ∧ normalizedMean p (e - q) = 0 ∧
      movingBoundaryPower p u 0 e - advectiveBulk p u 0 = -p.physical.1.density / 4 ∧
      movingBoundaryPower p u 0 e - advectiveBulk p u 0 < 0 := by
  dsimp only
  have eZero : projectField p controlBand (graphFlux (controlVelocity p) 0) = 0 := by
    rw [control_flux, projectField, control_project_zero]
    funext x
    simp [ReciprocalGraph.surface_eq_sum]
  have smooth : SmoothVelocity (controlVelocity p) := Transport.physicalVelocity_smooth p _ _
  have flatSmooth : ContDiff ℝ ∞ (0 : Horizontal → ℝ) := contDiff_const
  have periodic : PeriodicVelocity p (controlVelocity p) := Transport.physicalVelocity_periodic p _ _
  have div (z : ℝ) (x : Horizontal) : ∑ j, cartesianGradient (controlVelocity p) z x j j = 0 :=
    Transport.physicalVelocity_divergence_zero p _ _ z x
  have flatPeriodic : ∀ x j, (0 : Horizontal → ℝ) (x + p.period • Pi.single j 1) = 0 := fun _ _ => rfl
  have qMean := GraphKinetic.volumeFlux_mean_zero p smooth flatSmooth periodic flatPeriodic div (control_bed p)
  have qContinuous : Continuous (heightRate p) := (GraphFlux.physicalHeight_smooth p _).continuous
  have baseSmooth : SmoothVelocity (slipVelocity p) := GraphKinetic.Controls.transverseVelocity_smooth p _
  have baseContinuous : Continuous (fun x => kineticDensity p.physical.1.density (slipVelocity p) 0 x) :=
    value_continuous (kineticDensity_smooth baseSmooth _).continuous (continuous_const (y := (0 : ℝ)))
  have pair : normalizedMean p (fun x => kineticDensity p.physical.1.density (slipVelocity p) 0 x * heightRate p x) =
      p.physical.1.density / 4 := by
    let witnessed := GraphKinetic.Controls.mean_zero_defect_has_kinetic_power p
    simpa only [surfaceSlip, Pi.zero_apply, witnessed.1, sub_zero] using witnessed.2.2
  have split (x : Horizontal) : kineticDensity p.physical.1.density (controlVelocity p) 0 x * heightRate p x =
      kineticDensity p.physical.1.density (slipVelocity p) 0 x * heightRate p x +
        p.physical.1.density / 2 * heightRate p x ^ 3 := by
    rw [control_density]
    ring
  have advection : advectiveBulk p (controlVelocity p) 0 = p.physical.1.density / 4 := by
    rw [advectiveBulk_eq_top_flux p smooth flatSmooth periodic flatPeriodic div (control_bed p), control_flux]
    simp_rw [Pi.zero_apply, split]
    have splitMean := GraphKinetic.normalizedMean_add p
      (f := fun x => kineticDensity p.physical.1.density (slipVelocity p) 0 x * heightRate p x)
      (g := fun x => p.physical.1.density / 2 * heightRate p x ^ 3)
      (baseContinuous.mul qContinuous) ((qContinuous.pow 3).const_mul _)
    rw [splitMean, normalizedMean_const_mul, control_cubic_mean, mul_zero, add_zero, pair]
  have powerGap : movingBoundaryPower p (controlVelocity p) 0
      (projectField p controlBand (graphFlux (controlVelocity p) 0)) - advectiveBulk p (controlVelocity p) 0 =
      -p.physical.1.density / 4 := by
    rw [eZero, advection]
    simp [movingBoundaryPower, normalizedMean, patchMean_const, neg_div]
  refine ⟨eZero, ?_, powerGap, ?_⟩
  · rw [eZero]
    change normalizedMean p (fun x => 0 - graphFlux (controlVelocity p) 0 x) = 0
    rw [normalizedMean_sub p continuous_const (graphFlux_continuous flatSmooth fun i => (smooth i).continuous), qMean]
    simp [normalizedMean, patchMean_const]
  · rw [powerGap]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr p.physical.2.density) (by norm_num)

end
end Navier.FreeSurfaceResponseCurl.ProjectedKineticPower
