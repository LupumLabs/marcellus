import Navier.FreeSurfaceResponseCurl.GraphMechanical.LawRate
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Law

/-! The signed water, atmospheric, traction and kinematic work on a moving graph. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Transport GraphStress
open scoped BigOperators ContDiff Matrix

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def graphVelocity (v : SlabVelocity) (eta : Horizontal → ℝ) (x : Horizontal) : Vector :=
  v (eta x) x

def restoring (model : SurfaceModel) (p : Parameters) (eta : Horizontal → ℝ)
    (x : Horizontal) : ℝ :=
  gravityScale p * eta x -
    p.physical.1.surfaceTension * model.curvature (heightGradient eta x) (heightHessian eta x)

def loadVelocityProduct (v : SlabVelocity) (eta : Horizontal → ℝ) (load : Horizontal → Vector)
    (x : Horizontal) : ℝ :=
  graphVelocity v eta x ⬝ᵥ load x

def kinematicGap (v : SlabVelocity) (eta e : Horizontal → ℝ) (x : Horizontal) : ℝ :=
  e x - GraphFlux.graphFlux v eta x

def waterTraction (p : Parameters) (v : SlabVelocity) (pressure : SlabScalar)
    (eta : Horizontal → ℝ) (x : Horizontal) : Vector :=
  let N := GraphFlux.graphNormal eta x
  (GraphKinetic.viscousStress p v (eta x) x).mulVec N - pressure (eta x) x • N

/-- Residual traction per unit horizontal area in the original Cartesian basis. -/
def tractionResidual (model : SurfaceModel) (p : Parameters) (v : SlabVelocity)
    (pressure : SlabScalar) (eta : Horizontal → ℝ) (load : Horizontal → Vector)
    (x : Horizontal) : Vector :=
  waterTraction p v pressure eta x + restoring model p eta x • GraphFlux.graphNormal eta x -
    model.area (heightSlopeSquare eta x) • load x

def waterWorkDensity (p : Parameters) (v : SlabVelocity) (pressure : SlabScalar)
    (eta : Horizontal → ℝ) (x : Horizontal) : ℝ :=
  graphVelocity v eta x ⬝ᵥ waterTraction p v pressure eta x

def airWorkDensity (model : SurfaceModel) (v : SlabVelocity) (eta : Horizontal → ℝ)
    (load : Horizontal → Vector) (x : Horizontal) : ℝ :=
  model.area (heightSlopeSquare eta x) * loadVelocityProduct v eta load x

def tractionWorkDensity (model : SurfaceModel) (p : Parameters) (v : SlabVelocity)
    (pressure : SlabScalar) (eta : Horizontal → ℝ) (load : Horizontal → Vector) (x : Horizontal) : ℝ :=
  graphVelocity v eta x ⬝ᵥ tractionResidual model p v pressure eta load x

def surfaceSlipWorkDensity (model : SurfaceModel) (p : Parameters) (v : SlabVelocity)
    (eta e : Horizontal → ℝ) (x : Horizontal) : ℝ :=
  restoring model p eta x * kinematicGap v eta e x

def airWork (model : SurfaceModel) (p : Parameters) (v : SlabVelocity)
    (eta : Horizontal → ℝ) (load : Horizontal → Vector) : ℝ :=
  normalizedMean p (airWorkDensity model v eta load)

def tractionWork (model : SurfaceModel) (p : Parameters) (v : SlabVelocity)
    (pressure : SlabScalar) (eta : Horizontal → ℝ) (load : Horizontal → Vector) : ℝ :=
  normalizedMean p (tractionWorkDensity model p v pressure eta load)

def surfaceSlipWork (model : SurfaceModel) (p : Parameters) (v : SlabVelocity)
    (eta e : Horizontal → ℝ) : ℝ :=
  normalizedMean p (surfaceSlipWorkDensity model p v eta e)

/-- The physical residual in force per actual area is pulled back by the same
area factor as the atmospheric work. -/
theorem tractionResidual_exact_eq_physical (p : Parameters) (v : SlabVelocity)
    (pressure : SlabScalar) (eta : Horizontal → ℝ) (load : Horizontal → Vector) (x : Horizontal) :
    tractionResidual .exact p v pressure eta load x =
      graphArea (heightSlopeSquare eta x) • GraphStress.physicalResidual
        (heightGradient eta x) (heightHessian eta x) (GraphKinetic.viscousStress p v (eta x) x)
        (gravityScale p * eta x - pressure (eta x) x) p.physical.1.surfaceTension (load x) := by
  let q := heightSlopeSquare eta x
  have area : graphArea q ≠ 0 := (graphArea_pos (heightSlopeSquare_nonneg eta x)).ne'
  have n : GraphStress.graphNormal (heightGradient eta x) = GraphFlux.graphNormal eta x := rfl
  unfold tractionResidual waterTraction restoring SurfaceModel.curvature SurfaceModel.area
    GraphStress.physicalResidual GraphStress.unitNormal
  rw [n, Matrix.mulVec_smul, invSqrt_eq_inv_graphArea]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change _ = graphArea q * ((_ - _ - _) * ((graphArea q)⁻¹ * GraphFlux.graphNormal eta x i) +
    (graphArea q)⁻¹ * ((GraphKinetic.viscousStress p v (eta x) x).mulVec (GraphFlux.graphNormal eta x) i) - load x i)
  field_simp [area]
  ring

theorem graphVelocity_dot_normal (v : SlabVelocity) (eta : Horizontal → ℝ) (x : Horizontal) :
    graphVelocity v eta x ⬝ᵥ GraphFlux.graphNormal eta x = GraphFlux.graphFlux v eta x :=
  (GraphFlux.graphFlux_eq_normal_dot v eta x).symm

theorem waterWorkDensity_eq (p : Parameters) (v : SlabVelocity) (pressure : SlabScalar)
    (eta : Horizontal → ℝ) (x : Horizontal) :
    waterWorkDensity p v pressure eta x =
      -pressure (eta x) x * GraphFlux.graphFlux v eta x + GraphKinetic.viscousPowerAtTop p v eta x := by
  simp only [waterWorkDensity, waterTraction, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    graphVelocity_dot_normal]
  have viscous : graphVelocity v eta x ⬝ᵥ
      (GraphKinetic.viscousStress p v (eta x) x).mulVec (GraphFlux.graphNormal eta x) =
      GraphKinetic.viscousPowerAtTop p v eta x := by
    simp only [GraphKinetic.viscousPowerAtTop, graphVelocity, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [viscous]
  ring

theorem tractionWorkDensity_eq (model : SurfaceModel) (p : Parameters) (v : SlabVelocity)
    (pressure : SlabScalar) (eta : Horizontal → ℝ) (load : Horizontal → Vector) (x : Horizontal) :
    tractionWorkDensity model p v pressure eta load x =
      waterWorkDensity p v pressure eta x +
        restoring model p eta x * GraphFlux.graphFlux v eta x - airWorkDensity model v eta load x := by
  simp only [tractionWorkDensity, tractionResidual, waterWorkDensity, airWorkDensity, loadVelocityProduct,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, graphVelocity_dot_normal]

theorem restoring_continuous (model : SurfaceModel) (p : Parameters) {eta : Horizontal → ℝ}
    (heta : ContDiff ℝ ∞ eta) : Continuous (restoring model p eta) :=
  (heta.continuous.const_mul _).sub ((model.curvature_smooth heta).continuous.const_mul _)

theorem loadVelocityProduct_continuous {v : SlabVelocity} {eta : Horizontal → ℝ}
    {load : Horizontal → Vector} (hv : SmoothVelocity v) (heta : Continuous eta)
    (hload : ∀ i, Continuous (fun x => load x i)) :
    Continuous (loadVelocityProduct v eta load) := by
  unfold loadVelocityProduct dotProduct
  exact continuous_finsetSum _ fun i _ =>
    (GraphKinetic.value_continuous (hv i).continuous heta).mul (hload i)

theorem kinematicGap_continuous {v : SlabVelocity} {eta e : Horizontal → ℝ}
    (hv : SmoothVelocity v) (heta : ContDiff ℝ ∞ eta) (he : Continuous e) :
    Continuous (kinematicGap v eta e) :=
  he.sub (GraphKinetic.graphFlux_continuous heta (fun i => (hv i).continuous))

theorem waterWorkDensity_continuous (p : Parameters) {v : SlabVelocity} {pressure : SlabScalar}
    {eta : Horizontal → ℝ} (hv : SmoothVelocity v)
    (hp : Continuous (packed pressure)) (heta : ContDiff ℝ ∞ eta) :
    Continuous (waterWorkDensity p v pressure eta) := by
  rw [funext (waterWorkDensity_eq p v pressure eta)]
  exact ((GraphKinetic.value_continuous hp heta.continuous).neg.mul
    (GraphKinetic.graphFlux_continuous heta (fun i => (hv i).continuous))).add
    (GraphKinetic.viscousPowerAtTop_continuous p hv heta)

theorem airWorkDensity_continuous (model : SurfaceModel) {v : SlabVelocity}
    {eta : Horizontal → ℝ} {load : Horizontal → Vector} (hv : SmoothVelocity v)
    (heta : ContDiff ℝ ∞ eta) (hload : ∀ i, Continuous (fun x => load x i)) :
    Continuous (airWorkDensity model v eta load) :=
  (model.area_smooth (heightSlopeSquare_smooth heta) (heightSlopeSquare_nonneg eta)).continuous.mul
    (loadVelocityProduct_continuous hv heta.continuous hload)

theorem tractionWorkDensity_continuous (model : SurfaceModel) (p : Parameters) {v : SlabVelocity}
    {pressure : SlabScalar} {eta : Horizontal → ℝ} {load : Horizontal → Vector}
    (hv : SmoothVelocity v) (hp : Continuous (packed pressure))
    (heta : ContDiff ℝ ∞ eta) (hload : ∀ i, Continuous (fun x => load x i)) :
    Continuous (tractionWorkDensity model p v pressure eta load) := by
  rw [funext (tractionWorkDensity_eq model p v pressure eta load)]
  exact ((waterWorkDensity_continuous p hv hp heta).add ((restoring_continuous model p heta).mul
    (GraphKinetic.graphFlux_continuous heta (fun i => (hv i).continuous)))).sub
    (airWorkDensity_continuous model hv heta hload)

theorem surfaceSlipWorkDensity_continuous (model : SurfaceModel) (p : Parameters) {v : SlabVelocity}
    {eta e : Horizontal → ℝ} (hv : SmoothVelocity v)
    (heta : ContDiff ℝ ∞ eta) (he : Continuous e) :
    Continuous (surfaceSlipWorkDensity model p v eta e) :=
  (restoring_continuous model p heta).mul (kinematicGap_continuous hv heta he)

/-- The direct capillary power from the independent height rate is the
curvature work on the entire periodic patch. -/
theorem capillaryPower_eq_curvature (model : SurfaceModel) (p : Parameters) {eta e : Horizontal → ℝ}
    (heta : ContDiff ℝ ∞ eta) (he : ContDiff ℝ ∞ e)
    (periodicEta : HorizontalPeriodic p eta) (periodicE : HorizontalPeriodic p e) :
    capillaryPower model p eta e =
      normalizedMean p (fun x => -(p.physical.1.surfaceTension *
        model.curvature (heightGradient eta x) (heightHessian eta x)) * e x) := by
  let γ := p.physical.1.surfaceTension
  let f (j : Fin 2) (x : Horizontal) :=
    heightGradient eta x j * model.slopeFactor (heightSlopeSquare eta x)
  have smoothF (j : Fin 2) : ContDiff ℝ ∞ (f j) :=
    (GraphKinetic.horizontalPartial_smooth heta j).mul
      (model.slopeFactor_smooth (heightSlopeSquare_smooth heta) (heightSlopeSquare_nonneg eta))
  have slopePeriodic (j : Fin 2) := horizontalPartial_periodic p periodicEta j
  have periodicF (j : Fin 2) : HorizontalPeriodic p (f j) := by
    intro x a
    simp only [f, heightSlopeSquare, heightGradient, slopeSquare, slopePeriodic]
  have ibp := normalizedMean_mul_divergence p f e smoothF he periodicF periodicE
  have divergence (x : Horizontal) :
      (∑ j, horizontalPartial (f j) x j) = model.curvature (heightGradient eta x) (heightHessian eta x) :=
    (model.curvature_eq_divergence eta heta x).symm
  simp_rw [divergence] at ibp
  have power (x : Horizontal) : capillaryPowerDensity model p eta e x =
      γ * ∑ j, f j x * horizontalPartial e x j := by
    simp only [capillaryPowerDensity, slopeRateProduct, dotProduct, Fin.sum_univ_two, f, γ, heightGradient]
    ring
  have curvature : (fun x => -(γ * model.curvature (heightGradient eta x) (heightHessian eta x)) * e x) =
      fun x => -γ * (model.curvature (heightGradient eta x) (heightHessian eta x) * e x) := by
    funext x
    ring
  rw [capillaryPower, funext power, GraphKinetic.normalizedMean_const_mul, ibp, curvature,
    GraphKinetic.normalizedMean_const_mul]
  ring

theorem waterWork_add_surfacePower (model : SurfaceModel) (p : Parameters) {v : SlabVelocity}
    {pressure : SlabScalar} {eta e : Horizontal → ℝ} {load : Horizontal → Vector}
    (hv : SmoothVelocity v) (hp : Continuous (packed pressure))
    (heta : ContDiff ℝ ∞ eta) (he : ContDiff ℝ ∞ e) (hload : ∀ i, Continuous (fun x => load x i))
    (periodicEta : HorizontalPeriodic p eta) (periodicE : HorizontalPeriodic p e) :
    GraphKinetic.pressureWork p v pressure eta + GraphKinetic.viscousWork p v eta +
        gravitationalPower p eta e + capillaryPower model p eta e =
      airWork model p v eta load + tractionWork model p v pressure eta load +
        surfaceSlipWork model p v eta e := by
  have cwater := waterWorkDensity_continuous p hv hp heta
  have crest := restoring_continuous model p heta
  have cair := airWorkDensity_continuous model hv heta hload
  have ctr := tractionWorkDensity_continuous model p hv hp heta hload
  have cslip := surfaceSlipWorkDensity_continuous model p hv heta he.continuous
  have water : GraphKinetic.pressureWork p v pressure eta + GraphKinetic.viscousWork p v eta =
      normalizedMean p (waterWorkDensity p v pressure eta) := by
    unfold GraphKinetic.pressureWork GraphKinetic.viscousWork
    rw [funext (waterWorkDensity_eq p v pressure eta)]
    exact (GraphKinetic.normalizedMean_add p
      ((GraphKinetic.value_continuous hp heta.continuous).neg.mul
        (GraphKinetic.graphFlux_continuous heta (fun i => (hv i).continuous)))
      (GraphKinetic.viscousPowerAtTop_continuous p hv heta)).symm
  have rest : gravitationalPower p eta e + capillaryPower model p eta e =
      normalizedMean p (fun x => restoring model p eta x * e x) := by
    rw [gravitationalPower, capillaryPower_eq_curvature model p heta he periodicEta periodicE]
    have grav : Continuous (fun x => gravityScale p * eta x * e x) :=
      (heta.continuous.const_mul _).mul he.continuous
    have cap : Continuous (fun x => -(p.physical.1.surfaceTension *
        model.curvature (heightGradient eta x) (heightHessian eta x)) * e x) :=
      ((model.curvature_smooth heta).continuous.const_mul _).neg.mul he.continuous
    rw [← GraphKinetic.normalizedMean_add p grav cap]
    congr 1
    funext x
    unfold restoring
    ring
  have cRestPower : Continuous (fun x => restoring model p eta x * e x) :=
    crest.mul he.continuous
  have cAirTraction : Continuous (fun x =>
      airWorkDensity model v eta load x + tractionWorkDensity model p v pressure eta load x) :=
    cair.add ctr
  rw [water, add_assoc, rest, airWork, tractionWork, surfaceSlipWork,
    ← GraphKinetic.normalizedMean_add p cwater cRestPower,
    ← GraphKinetic.normalizedMean_add p cair ctr,
    ← GraphKinetic.normalizedMean_add p cAirTraction cslip]
  congr 1
  funext x
  simp only [tractionWorkDensity_eq, surfaceSlipWorkDensity, kinematicGap]
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
