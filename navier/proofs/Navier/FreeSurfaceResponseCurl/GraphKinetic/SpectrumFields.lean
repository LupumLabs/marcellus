import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumCoefficients

/-! Independent exact convolutions of the interior and surface power
densities. Derivatives are formed at fixed depth, before graph substitution. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (rational value band)
open Stretching (cartesianGradient)
open scoped BigOperators Matrix ContDiff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

namespace Operands

def uModes (o : Operands) : Projection.Modal := o.stress.volume.velocityModal

def rateModes (o : Operands) : Projection.Modal :=
  Projection.velocityPolynomials o.stress.parameters.depth o.stress.parameters.fundamental
    o.stress.poloidalRate o.transverseRate

def gradientModes (o : Operands) : Projection.ModalGradient :=
  Projection.gradientPolynomials o.stress.parameters.depth o.stress.parameters.fundamental
    o.stress.poloidal o.stress.transverse

def pressureModes (o : Operands) : Projection.RatModes :=
  GraphStress.pressurePolynomials o.stress.parameters o.stress.poloidal o.stress.poloidalRate

def velocityPolynomial (o : Operands) (i : Fin 3) : DepthSpectrum :=
  modePolynomial (fun m ph => o.uModes m i ph)

def ratePolynomial (o : Operands) (i : Fin 3) : DepthSpectrum :=
  modePolynomial (fun m ph => o.rateModes m i ph)

def gradientPolynomial (o : Operands) (i j : Fin 3) : DepthSpectrum :=
  modePolynomial (fun m ph => o.gradientModes m i j ph)

theorem gradientPolynomial_eq_modeDerivative (o : Operands) (i j : Fin 3) :
    o.gradientPolynomial i j = modePolynomial
      (modeDerivative o.stress.parameters (fun m ph => o.uModes m i ph) j) :=
  congrArg modePolynomial (gradientPolynomials_eq_modeDerivative o.stress.parameters
    o.stress.poloidal o.stress.transverse i j)

def pressureGradientPolynomial (o : Operands) (i : Fin 3) : DepthSpectrum :=
  modePolynomial (modeDerivative o.stress.parameters o.pressureModes i)

def laplacianPolynomial (o : Operands) (i : Fin 3) : DepthSpectrum :=
  ∑ j : Fin 3, modePolynomial (modeDerivative o.stress.parameters (fun m ph => o.gradientModes m i j ph) j)

def energyPolynomial (o : Operands) : DepthSpectrum :=
  C (rational (o.stress.parameters.density / 2)) * ∑ i, o.velocityPolynomial i ^ 2

def powerPolynomial (o : Operands) : DepthSpectrum :=
  C (rational o.stress.parameters.density) * ∑ i, o.velocityPolynomial i * o.ratePolynomial i

def dissipationPolynomial (o : Operands) : DepthSpectrum :=
  C (rational (o.stress.parameters.viscosity / 2)) *
    ∑ i, ∑ j, (o.gradientPolynomial i j + o.gradientPolynomial j i) ^ 2

def linearBulkPolynomial (o : Operands) : DepthSpectrum :=
  ∑ i, o.velocityPolynomial i *
    (C (rational o.stress.parameters.density) * o.ratePolynomial i + o.pressureGradientPolynomial i -
      C (rational o.stress.parameters.viscosity) * o.laplacianPolynomial i)

def advectionPolynomial (o : Operands) : DepthSpectrum :=
  C (rational o.stress.parameters.density) *
    ∑ i, o.velocityPolynomial i * (∑ j, o.velocityPolynomial j * o.gradientPolynomial i j)

def integrate (o : Operands) (a : DepthSpectrum) : ExactSpectrum :=
  columnSpectrum o.stress.parameters.depth o.stress.volume.chart a

def topEnergy (o : Operands) : ExactSpectrum := o.energyPolynomial.eval o.stress.volume.chart

def pressureWorkSpectrum (o : Operands) : ExactSpectrum :=
  -(GraphStress.pressureSpectrum o.stress.parameters o.stress.poloidal o.stress.poloidalRate
    o.stress.volume.chart) * o.stress.volume.full

def viscousWorkSpectrum (o : Operands) : ExactSpectrum :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (o.velocityPolynomial i).eval o.stress.volume.chart *
      o.stress.stressSpectrum o.stress.volume.chart i j * o.stress.normalSpectrum j

def spectra (o : Operands) : Ledger ExactSpectrum where
  energy := o.integrate o.energyPolynomial
  rate := o.integrate o.powerPolynomial + o.topEnergy * band o.heightRate
  dissipation := o.integrate o.dissipationPolynomial
  pressureWork := o.pressureWorkSpectrum
  viscousWork := o.viscousWorkSpectrum
  linearBulk := o.integrate o.linearBulkPolynomial
  advection := o.integrate o.advectionPolynomial
  slip := o.topEnergy * (band o.heightRate - o.stress.volume.full)

theorem velocity_eq_modeField (o : Operands) (i : Fin 3) :
    (fun z x => o.velocity z x i) = modeField o.p (fun m ph => o.uModes m i ph) := by
  funext z x
  exact Projection.physicalVelocity_polynomials o.p o.stress.parameters.depth
    o.stress.parameters.fundamental rfl rfl o.stress.poloidal o.stress.transverse z x i

theorem velocityRate_eq_modeField (o : Operands) (i : Fin 3) :
    (fun z x => o.velocityRate z x i) = modeField o.p (fun m ph => o.rateModes m i ph) := by
  funext z x
  rw [velocityRate, Projection.physicalVelocity_polynomials o.p o.stress.parameters.depth
    o.stress.parameters.fundamental rfl rfl]
  rfl

theorem gradient_eq_modeField (o : Operands) (i j : Fin 3) :
    (fun z x => cartesianGradient o.velocity z x i j) =
      modeField o.p (fun m ph => o.gradientModes m i j ph) := by
  funext z x
  exact Projection.physicalGradient_polynomials o.p o.stress.parameters.depth
    o.stress.parameters.fundamental rfl rfl o.stress.poloidal o.stress.transverse z x i j

theorem pressure_eq_modeField (o : Operands) : o.pressure = modeField o.p o.pressureModes := by
  funext z x
  simp only [modeField, pressureModes, p, GraphStress.Operands.p, GraphStress.evaluate_pressurePolynomials]
  rfl

theorem value_chart (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.stress.volume.chart = (depthCoordinate o.p (o.graph x) : ℂ) :=
  o.stress.volume.value_chart o.p rfl x

theorem value_graphRate (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) (band o.heightRate) = (o.graphRate x : ℂ) :=
  GraphFlux.ExactSpectrum.value_band _ _

theorem value_full (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.stress.volume.full =
      (GraphFlux.graphFlux o.velocity o.graph x : ℂ) :=
  o.stress.volume.value_full o.p rfl rfl x

theorem value_normal (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (o.stress.normalSpectrum i) = (GraphFlux.graphNormal o.graph x i : ℂ) := by
  have slope (j : Fin 2) := o.stress.volume.value_slope o.p rfl x j
  fin_cases i <;>
    simp [GraphStress.Operands.normalSpectrum, GraphFlux.graphNormal, slope, graph, GraphStress.Operands.graph,
      Matrix.cons_val_two] <;> rfl

theorem depthValue_velocity (o : Operands) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    depthValue o.p z x (o.velocityPolynomial i) = (o.velocity z x i : ℂ) := by
  rw [velocityPolynomial, depthValue_modePolynomial]
  exact congrArg Complex.ofReal (congrFun (congrFun (o.velocity_eq_modeField i) z) x).symm

theorem depthValue_rate (o : Operands) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    depthValue o.p z x (o.ratePolynomial i) = (o.velocityRate z x i : ℂ) := by
  rw [ratePolynomial, depthValue_modePolynomial]
  exact congrArg Complex.ofReal (congrFun (congrFun (o.velocityRate_eq_modeField i) z) x).symm

theorem depthValue_gradient (o : Operands) (z : ℝ) (x : Horizontal) (i j : Fin 3) :
    depthValue o.p z x (o.gradientPolynomial i j) = (cartesianGradient o.velocity z x i j : ℂ) := by
  rw [gradientPolynomial, depthValue_modePolynomial]
  exact congrArg Complex.ofReal (congrFun (congrFun (o.gradient_eq_modeField i j) z) x).symm

theorem depthValue_pressureGradient (o : Operands) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    depthValue o.p z x (o.pressureGradientPolynomial i) =
      (Transport.derivative o.pressure i z x : ℂ) := by
  rw [pressureGradientPolynomial, depthValue_modePolynomial,
    show o.p = o.stress.parameters.parameters from rfl, modeField_derivative]
  exact congrArg (fun f => (Transport.derivative f i z x : ℂ)) o.pressure_eq_modeField.symm

theorem depthValue_laplacian (o : Operands) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    depthValue o.p z x (o.laplacianPolynomial i) =
      ((∑ j : Fin 3, Transport.derivative (fun z x => cartesianGradient o.velocity z x i j) j z x : ℝ) : ℂ) := by
  rw [laplacianPolynomial, map_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [depthValue_modePolynomial, show o.p = o.stress.parameters.parameters from rfl,
    modeField_derivative]
  exact congrArg (fun f => (Transport.derivative f j z x : ℂ)) (o.gradient_eq_modeField i j).symm

theorem depthValue_C (o : Operands) (z : ℝ) (x : Horizontal) (q : ℚ) :
    depthValue o.p z x (C (rational q)) = ((q : ℝ) : ℂ) := by
  simp [depthValue]

theorem integrate_mean (o : Operands) (a : DepthSpectrum) (f : Transport.SlabScalar)
    (pointwise : ∀ z x, depthValue o.p z x a = (f z x : ℂ)) :
    GraphFlux.ExactSpectrum.realRadical (constantCoefficient (o.integrate a)) =
      normalizedMean o.p (fun x => ∫ z in -o.p.physical.1.depth..o.graph x, f z x) := by
  apply constantCoefficient_mean
  intro x
  rw [integrate, columnSpectrum_value o.p _ rfl _ _ _ _ (o.value_chart x)]
  simp only [pointwise, Complex.ofReal_re]

/-- The native graph evaluates the Cartesian dot product with the projected
normal. It agrees with the vertical-minus-horizontal flux representation. -/
theorem graphFluxSpectrum_eq_dot (o : Operands) :
    o.stress.volume.full =
      ∑ i : Fin 3, (o.velocityPolynomial i).eval o.stress.volume.chart * o.stress.normalSpectrum i := by
  have U (i : Fin 3) : (o.velocityPolynomial i).eval o.stress.volume.chart =
      GraphFlux.ExactSpectrum.modalAt o.uModes o.stress.volume.chart i :=
    eval_modePolynomial _ _
  let u (i : Fin 3) := GraphFlux.ExactSpectrum.modalAt o.uModes o.stress.volume.chart i
  rw [GraphFlux.Operands.full, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [U]
  change u 2 - (u 0 * o.stress.volume.slope 0 + u 1 * o.stress.volume.slope 1) =
    u 0 * -o.stress.volume.slope 0 + u 1 * -o.stress.volume.slope 1 + u 2 * 1
  ring

theorem value_viscousWork (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.viscousWorkSpectrum =
      ((∑ i : Fin 3, ∑ j : Fin 3, o.velocity (o.graph x) x i *
        o.stress.viscous (o.graph x) x i j * GraphFlux.graphNormal o.graph x j : ℝ) : ℂ) := by
  have U (i : Fin 3) := value_eval o.p (o.graph x) x (o.velocityPolynomial i) _ (o.value_chart x)
  have B (i j : Fin 3) : value (o.p.fundamental • x) (o.stress.stressSpectrum o.stress.volume.chart i j) =
      (o.stress.viscous (o.graph x) x i j : ℂ) :=
    o.stress.value_stress _ _ x (o.value_chart x) i j
  simp only [viscousWorkSpectrum, map_sum, map_mul, U, depthValue_velocity, o.value_normal, B,
    Complex.ofReal_sum, Complex.ofReal_mul]

theorem value_pressureWork (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.pressureWorkSpectrum =
      ((-o.pressure (o.graph x) x * GraphFlux.graphFlux o.velocity o.graph x : ℝ) : ℂ) := by
  have P : value (o.p.fundamental • x)
      (GraphStress.pressureSpectrum o.stress.parameters o.stress.poloidal o.stress.poloidalRate
        o.stress.volume.chart) = (o.pressure (o.graph x) x : ℂ) :=
    GraphStress.value_pressureSpectrum _ _ _ _ _ _ (o.value_chart x)
  simp only [pressureWorkSpectrum, map_mul, map_neg, o.value_full, Complex.ofReal_mul,
    Complex.ofReal_neg, P]

end Operands
end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
