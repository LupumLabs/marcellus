import Navier.FreeSurfaceResponseCurl.GraphMechanical.Spectrum
import Navier.FreeSurfaceResponseCurl.GraphMechanical.Law

/-! Pointwise synthesis and normalized means of the independently formed
exact mechanical spectra. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (band value value_rational realRadical)
open GraphKinetic (constantCoefficient constantCoefficient_mean)
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem gravityWeight_cast (o : Operands) : (gravityWeight o : ℝ) = gravityScale o.p :=
  Rat.cast_mul _ _

theorem capillaryWeight_cast (o : Operands) : (capillaryWeight o : ℝ) = o.p.physical.1.surfaceTension := rfl

theorem value_area (x : Horizontal) (q : ExactSpectrum) (s : ℝ)
    (hq : value x q = (s : ℂ)) : value x (areaSpectrum q) = (areaPolynomial s : ℂ) := by
  simp only [areaSpectrum, map_add, map_sub, map_one, map_mul, map_pow, value_rational, hq, areaPolynomial]
  push_cast
  ring

theorem value_slopeFactor (x : Horizontal) (q : ExactSpectrum) (s : ℝ)
    (hq : value x q = (s : ℂ)) : value x (slopeFactorSpectrum q) = (slopePolynomial s : ℂ) := by
  simp only [slopeFactorSpectrum, map_add, map_sub, map_one, map_mul, map_pow, value_rational, hq,
    slopePolynomial]
  push_cast
  ring

theorem value_hessianFactor (x : Horizontal) (q : ExactSpectrum) (s : ℝ)
    (hq : value x q = (s : ℂ)) : value x (hessianFactorSpectrum q) = (hessianPolynomial s : ℂ) := by
  simp only [hessianFactorSpectrum, map_sub, map_one, map_mul, value_rational, hq, hessianPolynomial]
  push_cast
  ring

theorem value_curvature (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (curvatureSpectrum o) =
      (curvaturePolynomial (o.stress.slope x) (o.stress.hessian x) : ℂ) := by
  change _ = ((slopePolynomial (graphSlopeSquare o x) * laplacian o x -
    hessianPolynomial (graphSlopeSquare o x) * graphHessianContraction o x : ℝ) : ℂ)
  simp only [curvatureSpectrum, map_sub, map_mul, value_laplacian, value_hessianContraction,
    value_slopeFactor _ _ _ (value_graphSlopeSquare o x),
    value_hessianFactor _ _ _ (value_graphSlopeSquare o x), Complex.ofReal_sub, Complex.ofReal_mul]

theorem value_gravityEnergy (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (gravityEnergySpectrum o) =
      ((gravityScale o.p / 2 * o.graph x ^ 2 : ℝ) : ℂ) := by
  simp only [gravityEnergySpectrum, map_mul, map_pow, value_rational, value_graph, Rat.cast_div,
    Rat.cast_ofNat, gravityWeight_cast, Complex.ofReal_mul, Complex.ofReal_pow]

theorem value_capillaryEnergy (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (capillaryEnergySpectrum o) =
      (capillaryEnergyDensity .polynomial o.p o.graph x : ℂ) := by
  change _ = ((o.p.physical.1.surfaceTension * (areaPolynomial (graphSlopeSquare o x) - 1) : ℝ) : ℂ)
  simp only [capillaryEnergySpectrum, map_mul, map_sub, map_one, value_rational, capillaryWeight_cast,
    value_area _ _ _ (value_graphSlopeSquare o x), Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]

theorem value_gravityRate (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (gravityRateSpectrum o) =
      ((gravityScale o.p * o.graph x * o.graphRate x : ℝ) : ℂ) := by
  simp only [gravityRateSpectrum, map_mul, value_rational, value_graph, o.value_graphRate,
    gravityWeight_cast, Complex.ofReal_mul]

theorem value_capillaryRate (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (capillaryRateSpectrum o) =
      (capillaryPowerDensity .polynomial o.p o.graph o.graphRate x : ℂ) := by
  change _ = ((o.p.physical.1.surfaceTension * slopePolynomial (graphSlopeSquare o x) *
    slopeRateDensity o x : ℝ) : ℂ)
  simp only [capillaryRateSpectrum, map_mul, value_rational, capillaryWeight_cast, value_slopeRate,
    value_slopeFactor _ _ _ (value_graphSlopeSquare o x), Complex.ofReal_mul, mul_assoc]

theorem value_curvaturePower (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (curvaturePowerSpectrum o) =
      ((-(o.p.physical.1.surfaceTension *
        curvaturePolynomial (o.stress.slope x) (o.stress.hessian x)) * o.graphRate x : ℝ) : ℂ) := by
  simp only [curvaturePowerSpectrum, map_neg, map_mul, value_rational, capillaryWeight_cast, value_curvature,
    o.value_graphRate, Complex.ofReal_neg, Complex.ofReal_mul]

theorem mean_of_value (o : Operands) {a : ExactSpectrum} {f : Horizontal → ℝ}
    (h : ∀ x, value (o.p.fundamental • x) a = (f x : ℂ)) : realDC a = normalizedMean o.p f :=
  constantCoefficient_mean o.p _ _ (fun x => congrArg Complex.re (h x))


theorem loadPowerDensity_eq (o : Operands) (x : Horizontal) :
    loadPowerDensity o x = loadVelocityProduct o.velocity o.graph o.stress.applied x := by
  simp only [loadPowerDensity, loadVelocityProduct, dotProduct, graphVelocity, topVelocity, mul_comm]

theorem value_restoring (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (restoringSpectrum o) =
      (restoring .polynomial o.p o.graph x : ℂ) := by
  change _ = ((gravityScale o.p * o.graph x - o.p.physical.1.surfaceTension *
    curvaturePolynomial (o.stress.slope x) (o.stress.hessian x) : ℝ) : ℂ)
  simp only [restoringSpectrum, map_sub, map_mul, value_rational, gravityWeight_cast, capillaryWeight_cast,
    value_graph, value_curvature, Complex.ofReal_sub, Complex.ofReal_mul]

theorem value_wind (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (windSpectrum o) =
      (airWorkDensity .polynomial o.velocity o.graph o.stress.applied x : ℂ) := by
  change _ = ((areaPolynomial (graphSlopeSquare o x) *
    loadVelocityProduct o.velocity o.graph o.stress.applied x : ℝ) : ℂ)
  simp only [windSpectrum, map_mul, value_area _ _ _ (value_graphSlopeSquare o x), value_loadPower,
    loadPowerDensity_eq, Complex.ofReal_mul]

theorem value_tractionDefect (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (tractionDefectSpectrum o) =
      (tractionWorkDensity .polynomial o.p o.velocity o.pressure o.graph o.stress.applied x : ℂ) := by
  have B (i j : Fin 3) : value (o.p.fundamental • x) (o.stress.stressSpectrum o.stress.volume.chart i j) =
      (GraphKinetic.viscousStress o.p o.velocity (o.graph x) x i j : ℂ) :=
    o.stress.value_stress _ _ x (o.value_chart x) i j
  have P : value (o.p.fundamental • x) (GraphStress.pressureSpectrum o.stress.parameters
      o.stress.poloidal o.stress.poloidalRate o.stress.volume.chart) = (o.pressure (o.graph x) x : ℂ) :=
    GraphStress.value_pressureSpectrum _ _ _ _ _ _ (o.value_chart x)
  simp only [tractionDefectSpectrum, map_sum, map_add, map_sub, map_mul, value_topVelocity, B, P,
    o.value_normal, value_restoring, value_area _ _ _ (value_graphSlopeSquare o x), value_graphApplied,
    tractionWorkDensity, dotProduct, graphVelocity, tractionResidual, waterTraction, Matrix.mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, SurfaceModel.area,
    Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [show heightSlopeSquare o.graph x = graphSlopeSquare o x from rfl]
  exact Finset.sum_congr rfl (fun i _ => by unfold topVelocity; ring)

theorem value_surfaceKinematic (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (surfaceKinematicSpectrum o) =
      (surfaceSlipWorkDensity .polynomial o.p o.velocity o.graph o.graphRate x : ℂ) := by
  simp only [surfaceKinematicSpectrum, map_mul, value_restoring, value_slip, surfaceSlipWorkDensity,
    kinematicGap, graphRateDefect, volumeFlux, Complex.ofReal_mul]

def physicalLedger (model : SurfaceModel) (o : Operands) : Ledger ℝ :=
  let k := o.physicalLedger
  let Eg := gravitationalEnergy o.p o.graph
  let Ec := capillaryEnergy model o.p o.graph
  let Pg := gravitationalPower o.p o.graph o.graphRate
  let Pc := capillaryPower model o.p o.graph o.graphRate
  { gravityEnergy := Eg
    capillaryEnergy := Ec
    totalEnergy := k.energy + Eg + Ec
    gravityRate := Pg
    capillaryRate := Pc
    totalRate := k.rate + Pg + Pc
    windWork := airWork model o.p o.velocity o.graph o.stress.applied
    tractionDefectWork := tractionWork model o.p o.velocity o.pressure o.graph o.stress.applied
    surfaceKinematicWork := surfaceSlipWork model o.p o.velocity o.graph o.graphRate
    dissipation := k.dissipation
    linearBulkWork := k.linearBulk
    advectiveBulkWork := k.advection
    kineticSurfaceSlip := k.slip }

theorem spectra_mean (o : Operands) : (spectra o).map realDC = physicalLedger .polynomial o := by
  have k := o.spectra_mean
  change o.spectra.map realDC = o.physicalLedger at k
  have Eg : realDC (gravityEnergySpectrum o) = gravitationalEnergy o.p o.graph :=
    mean_of_value o (value_gravityEnergy o)
  have Ec : realDC (capillaryEnergySpectrum o) = capillaryEnergy .polynomial o.p o.graph :=
    mean_of_value o (value_capillaryEnergy o)
  have Pg : realDC (gravityRateSpectrum o) = gravitationalPower o.p o.graph o.graphRate :=
    mean_of_value o (value_gravityRate o)
  have Pc : realDC (capillaryRateSpectrum o) = capillaryPower .polynomial o.p o.graph o.graphRate :=
    mean_of_value o (value_capillaryRate o)
  apply Ledger.ext
  · exact Eg
  · exact Ec
  · change realDC (o.spectra.energy + gravityEnergySpectrum o + capillaryEnergySpectrum o) = _
    rw [realDC_add, realDC_add, Eg, Ec]
    exact congrArg (fun a : GraphKinetic.Ledger ℝ => a.energy + _ + _) k
  · exact Pg
  · exact Pc
  · change realDC (o.spectra.rate + gravityRateSpectrum o + capillaryRateSpectrum o) = _
    rw [realDC_add, realDC_add, Pg, Pc]
    exact congrArg (fun a : GraphKinetic.Ledger ℝ => a.rate + _ + _) k
  · exact mean_of_value o (value_wind o)
  · exact mean_of_value o (value_tractionDefect o)
  · exact mean_of_value o (value_surfaceKinematic o)
  · exact congrArg GraphKinetic.Ledger.dissipation k
  · exact congrArg GraphKinetic.Ledger.linearBulk k
  · exact congrArg GraphKinetic.Ledger.advection k
  · exact congrArg GraphKinetic.Ledger.slip k

theorem capillaryProxyDC_eq_curvature (o : Operands) :
    constantCoefficient (capillaryRateSpectrum o) = constantCoefficient (curvaturePowerSpectrum o) := by
  apply GraphFlux.ExactSpectrum.realRadical_injective
  change realDC (capillaryRateSpectrum o) = realDC (curvaturePowerSpectrum o)
  rw [mean_of_value o (value_capillaryRate o), mean_of_value o (value_curvaturePower o)]
  exact capillaryPower_eq_curvature .polynomial o.p (graph_smooth o) (graphRate_smooth o)
    (graph_periodic o) (graphRate_periodic o)

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
