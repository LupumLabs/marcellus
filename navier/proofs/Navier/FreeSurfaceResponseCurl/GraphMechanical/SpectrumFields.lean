import Navier.FreeSurfaceResponseCurl.GraphMechanical.Operands

/-! Finite exact Fourier inputs for the mechanical report. All products use
the entire signed spectrum, including modes created by graph substitution. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (band rational value)
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def gravityWeight (o : Operands) : ℚ :=
  o.stress.parameters.density * o.stress.parameters.gravity

def capillaryWeight (o : Operands) : ℚ :=
  o.stress.parameters.surfaceTension

def areaSpectrum (q : ExactSpectrum) : ExactSpectrum :=
  1 + rational (1 / 2) * q - rational (1 / 8) * q ^ 2 + rational (1 / 16) * q ^ 3

def slopeFactorSpectrum (q : ExactSpectrum) : ExactSpectrum :=
  1 - rational (1 / 2) * q + rational (3 / 8) * q ^ 2

def hessianFactorSpectrum (q : ExactSpectrum) : ExactSpectrum :=
  1 - rational (3 / 2) * q

def laplacianSpectrum (o : Operands) : ExactSpectrum :=
  o.stress.hessianSpectrum 0 0 + o.stress.hessianSpectrum 1 1

def hessianSpectrum (o : Operands) : ExactSpectrum :=
  o.stress.volume.slope ⬝ᵥ (Matrix.of o.stress.hessianSpectrum).mulVec o.stress.volume.slope

def curvatureSpectrum (o : Operands) : ExactSpectrum :=
  let q := o.stress.slopeSquareSpectrum
  slopeFactorSpectrum q * laplacianSpectrum o - hessianFactorSpectrum q * hessianSpectrum o

def restoringSpectrum (o : Operands) : ExactSpectrum :=
  rational (gravityWeight o) * band o.stress.height - rational (capillaryWeight o) * curvatureSpectrum o

def topVelocitySpectrum (o : Operands) (i : Fin 3) : ExactSpectrum :=
  (o.velocityPolynomial i).eval o.stress.volume.chart

def rateSlopeSpectrum (o : Operands) (j : Fin 2) : ExactSpectrum :=
  ({ o.stress.volume with height := o.heightRate } : GraphFlux.Operands).slope j

def loadPower (o : Operands) : ExactSpectrum :=
  ∑ i, o.stress.appliedSpectrum i * topVelocitySpectrum o i

def slopeRate (o : Operands) : ExactSpectrum :=
  ∑ j, o.stress.volume.slope j * rateSlopeSpectrum o j

def laplacianFlux (o : Operands) : ExactSpectrum :=
  laplacianSpectrum o * o.stress.volume.full

def hessianFlux (o : Operands) : ExactSpectrum :=
  hessianSpectrum o * o.stress.volume.full

def slipSpectrum (o : Operands) : ExactSpectrum :=
  band o.heightRate - o.stress.volume.full

def laplacianSlip (o : Operands) : ExactSpectrum :=
  laplacianSpectrum o * slipSpectrum o

def hessianSlip (o : Operands) : ExactSpectrum :=
  hessianSpectrum o * slipSpectrum o

def windSpectrum (o : Operands) : ExactSpectrum :=
  areaSpectrum o.stress.slopeSquareSpectrum * loadPower o

def tractionDefectSpectrum (o : Operands) : ExactSpectrum :=
  let r := o.stress.volume.chart
  let n := o.stress.normalSpectrum
  let b := o.stress.stressSpectrum r
  let p := GraphStress.pressureSpectrum o.stress.parameters o.stress.poloidal o.stress.poloidalRate r
  ∑ i, topVelocitySpectrum o i *
    ((∑ j, b i j * n j) + (restoringSpectrum o - p) * n i -
      areaSpectrum o.stress.slopeSquareSpectrum * o.stress.appliedSpectrum i)

theorem tractionDefectSpectrum_eq_split (o : Operands) :
    tractionDefectSpectrum o = o.pressureWorkSpectrum + o.viscousWorkSpectrum +
      restoringSpectrum o * o.stress.volume.full - windSpectrum o := by
  rw [tractionDefectSpectrum, GraphKinetic.Operands.pressureWorkSpectrum,
    GraphKinetic.Operands.viscousWorkSpectrum, windSpectrum, o.graphFluxSpectrum_eq_dot]
  simp only [loadPower, Fin.sum_univ_three, topVelocitySpectrum]
  ring

theorem value_graph (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (band o.stress.height) = (o.graph x : ℂ) :=
  o.stress.volume.value_height o.p x

theorem value_topVelocity (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (topVelocitySpectrum o i) = (topVelocity o x i : ℂ) :=
  (GraphKinetic.value_eval o.p (o.graph x) x _ _ (o.value_chart x)).trans
    (o.depthValue_velocity (o.graph x) x i)

theorem value_rateSlope (o : Operands) (x : Horizontal) (j : Fin 2) :
    value (o.p.fundamental • x) (rateSlopeSpectrum o j) =
      (GraphStress.heightGradient o.graphRate x j : ℂ) :=
  GraphFlux.Operands.value_slope
    ({ o.stress.volume with height := o.heightRate } : GraphFlux.Operands) o.p rfl x j

theorem value_graphSlope (o : Operands) (x : Horizontal) (i : Fin 2) :
    value (o.p.fundamental • x) (o.stress.volume.slope i) = (o.stress.slope x i : ℂ) :=
  o.stress.value_slope x i

theorem value_graphHessian (o : Operands) (x : Horizontal) (i j : Fin 2) :
    value (o.p.fundamental • x) (o.stress.hessianSpectrum i j) = (o.stress.hessian x i j : ℂ) :=
  o.stress.value_hessian x i j

theorem value_graphSlopeSquare (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.stress.slopeSquareSpectrum = (graphSlopeSquare o x : ℂ) :=
  o.stress.value_slopeSquare x

theorem value_graphApplied (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (o.stress.appliedSpectrum i) = (o.stress.applied x i : ℂ) :=
  o.stress.value_applied x i

theorem value_laplacian (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (laplacianSpectrum o) = (laplacian o x : ℂ) := by
  simp only [laplacianSpectrum, map_add, value_graphHessian, laplacian,
    GraphStress.laplacian, Complex.ofReal_add]

theorem value_hessianContraction (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (hessianSpectrum o) = (graphHessianContraction o x : ℂ) := by
  simp only [hessianSpectrum, graphHessianContraction, Matrix.mulVec, dotProduct, map_sum, map_mul,
    value_graphSlope, Matrix.of_apply, value_graphHessian, Complex.ofReal_sum, Complex.ofReal_mul]

theorem value_loadPower (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (loadPower o) = (loadPowerDensity o x : ℂ) := by
  simp only [loadPower, loadPowerDensity, map_sum, map_mul,
    value_graphApplied, value_topVelocity, Complex.ofReal_sum, Complex.ofReal_mul]

theorem value_slopeRate (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (slopeRate o) = (slopeRateDensity o x : ℂ) := by
  simp only [slopeRate, slopeRateDensity, map_sum, map_mul,
    value_graphSlope, value_rateSlope, Complex.ofReal_sum, Complex.ofReal_mul]

theorem value_laplacianFlux (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (laplacianFlux o) = ((laplacian o x * volumeFlux o x : ℝ) : ℂ) := by
  simp only [laplacianFlux, volumeFlux, map_mul, o.value_full, value_laplacian, Complex.ofReal_mul]

theorem value_hessianFlux (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (hessianFlux o) = ((graphHessianContraction o x * volumeFlux o x : ℝ) : ℂ) := by
  simp only [hessianFlux, volumeFlux, map_mul, o.value_full, value_hessianContraction, Complex.ofReal_mul]

theorem value_slip (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (slipSpectrum o) = (graphRateDefect o x : ℂ) := by
  simp only [slipSpectrum, graphRateDefect, volumeFlux, map_sub, o.value_graphRate, o.value_full, Complex.ofReal_sub]

theorem value_laplacianSlip (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (laplacianSlip o) = ((laplacian o x * graphRateDefect o x : ℝ) : ℂ) := by
  simp only [laplacianSlip, map_mul, value_laplacian, value_slip, Complex.ofReal_mul]

theorem value_hessianSlip (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (hessianSlip o) =
      ((graphHessianContraction o x * graphRateDefect o x : ℝ) : ℂ) := by
  simp only [hessianSlip, map_mul, value_hessianContraction, value_slip, Complex.ofReal_mul]

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
