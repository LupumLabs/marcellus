import Navier.FreeSurfaceResponseCurl.GraphStress.Operands
import Navier.FreeSurfaceResponseCurl.GraphFlux.Report

/-! Exact signed Fourier convolution for fixed-depth gradients, followed by
graph substitution and polynomial normalization. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (band modalAt rational value)
open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

namespace Operands

def hessianSpectrum (o : Operands) (i j : Fin 2) : ExactSpectrum :=
  band (fun m ph => -(Projection.waveQ o.parameters.fundamental m i *
    Projection.waveQ o.parameters.fundamental m j) * o.height m ph)

def gradientSpectrum (o : Operands) (r : ExactSpectrum) (i j : Fin 3) : ExactSpectrum :=
  modalAt (fun m a ph => Projection.gradientPolynomials
    o.parameters.depth o.parameters.fundamental o.poloidal o.transverse m a j ph) r i

def stressSpectrum (o : Operands) (r : ExactSpectrum) : Matrix (Fin 3) (Fin 3) ExactSpectrum :=
  fun i j => rational o.parameters.viscosity * (o.gradientSpectrum r i j + o.gradientSpectrum r j i)

def appliedSpectrum (o : Operands) (i : Fin 3) : ExactSpectrum :=
  band (fun m => o.loadPhase m i)

def baseSpectrum (o : Operands) (r : ExactSpectrum) : ExactSpectrum :=
  rational (o.parameters.density * o.parameters.gravity) * band o.height -
    pressureSpectrum o.parameters o.poloidal o.poloidalRate r

def normalSpectrum (o : Operands) : Fin 3 → ExactSpectrum := ![-o.volume.slope 0, -o.volume.slope 1, 1]

def slopeSquareSpectrum (o : Operands) : ExactSpectrum := o.volume.slope 0 ^ 2 + o.volume.slope 1 ^ 2

def curvatureSpectrum (o : Operands) : ExactSpectrum :=
  (1 + o.slopeSquareSpectrum) * (o.hessianSpectrum 0 0 + o.hessianSpectrum 1 1) -
    o.volume.slope ⬝ᵥ ((Matrix.of o.hessianSpectrum).mulVec o.volume.slope)

def normalizationSpectrum (α : ℚ) (q : ExactSpectrum) : ExactSpectrum :=
  1 - rational α * q + rational (α * (α + 1) / 2) * q ^ 2

def spectra (o : Operands) : StressFields ExactSpectrum :=
  let n := o.normalSpectrum
  let b := o.stressSpectrum o.volume.chart
  let bn := b.mulVec n
  let τ := o.appliedSpectrum
  let U := n ⬝ᵥ bn
  let L := n ⬝ᵥ τ
  let V := n ⨯₃ bn
  let T := n ⨯₃ τ
  let C := o.curvatureSpectrum
  let q := o.slopeSquareSpectrum
  let γ := rational o.parameters.surfaceTension
  let b₀ := o.stressSpectrum 1
  let ez : Fin 3 → ExactSpectrum := ![0, 0, 1]
  let f₀ := b₀ 2 2 + o.baseSpectrum 1 - γ * (o.hessianSpectrum 0 0 + o.hessianSpectrum 1 1) - τ 2
  let f := o.baseSpectrum o.volume.chart + normalizationSpectrum 1 q * U -
    normalizationSpectrum (3 / 2) q * (γ * C) - normalizationSpectrum (1 / 2) q * L
  let t₀ := ez ⨯₃ (b₀.mulVec ez - τ)
  let t := normalizationSpectrum 1 q • V - normalizationSpectrum (1 / 2) q • T
  ⟨f₀, f, f - f₀, t₀, t, t - t₀, U, C, L, V, T⟩

theorem value_slope (o : Operands) (x : Horizontal) (i : Fin 2) :
    value (o.p.fundamental • x) (o.volume.slope i) = (o.slope x i : ℂ) :=
  o.volume.value_slope o.p rfl x i

theorem value_hessian (o : Operands) (x : Horizontal) (i j : Fin 2) :
    value (o.p.fundamental • x) (o.hessianSpectrum i j) = (o.hessian x i j : ℂ) := by
  simp only [hessian, heightHessian, heightGradient, graph, GraphFlux.Operands.graph]
  simp_rw [physicalHeight_horizontalPartial]
  rw [hessianSpectrum, GraphFlux.ExactSpectrum.value_band]
  apply congrArg Complex.ofReal
  change physicalHeight o.p _ x = physicalHeight o.p _ x
  congr 1
  funext m
  apply PiLp.ext
  intro ph
  simp only [GraphFlux.ExactSpectrum.phases, PiLp.toLp_apply, Rat.cast_mul, Rat.cast_neg,
    Projection.waveQ_cast o.p o.parameters.fundamental rfl, phaseTurn_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases ph <;> simp [volume] <;> ring

theorem value_stress (o : Operands) (r : ExactSpectrum) (z : ℝ) (x : Horizontal)
    (hr : value (o.p.fundamental • x) r = (depthCoordinate o.p z : ℂ)) (i j : Fin 3) :
    value (o.p.fundamental • x) (o.stressSpectrum r i j) = (o.viscous z x i j : ℂ) := by
  have gradient (i j : Fin 3) : value (o.p.fundamental • x) (o.gradientSpectrum r i j) =
      (Stretching.cartesianGradient o.velocity z x i j : ℂ) := by
    rw [gradientSpectrum, GraphFlux.ExactSpectrum.value_modalAt _ _ _ _ _ hr,
      velocity, GraphFlux.Operands.velocity,
      Projection.physicalGradient_polynomials o.p o.parameters.depth o.parameters.fundamental rfl rfl]
    rfl
  simp only [stressSpectrum, map_mul, map_add, GraphFlux.ExactSpectrum.value_rational, gradient,
    viscous, newtonianViscousStress, Complex.ofReal_mul, Complex.ofReal_add]
  rfl

theorem value_applied (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (o.appliedSpectrum i) = (o.applied x i : ℂ) :=
  GraphFlux.ExactSpectrum.value_band _ _

theorem value_base (o : Operands) (r : ExactSpectrum) (z : ℝ) (x : Horizontal)
    (hr : value (o.p.fundamental • x) r = (depthCoordinate o.p z : ℂ)) :
    value (o.p.fundamental • x) (o.baseSpectrum r) = (o.base z x : ℂ) := by
  have h : value (o.p.fundamental • x) (band o.height) = (o.graph x : ℂ) := o.volume.value_height o.p x
  have pr : value (o.p.fundamental • x) (pressureSpectrum o.parameters o.poloidal o.poloidalRate r) =
      (o.pressure z x : ℂ) := value_pressureSpectrum _ _ _ _ _ _ hr
  simp only [baseSpectrum, base, map_mul, map_sub, GraphFlux.ExactSpectrum.value_rational,
    h, pr, Complex.ofReal_mul, Complex.ofReal_sub]
  rfl

private theorem value_normal (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (o.normalSpectrum i) = (o.normal x i : ℂ) := by
  fin_cases i <;> simp [normalSpectrum, normal, graphNormal, o.value_slope x, Matrix.cons_val_two]

theorem value_slopeSquare (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.slopeSquareSpectrum = (slopeSquare (o.slope x) : ℂ) := by
  simp only [slopeSquareSpectrum, slopeSquare, map_add, map_pow, o.value_slope x,
    Complex.ofReal_add, Complex.ofReal_pow]

private theorem value_dot (x : Horizontal) {a b : Fin 3 → ExactSpectrum} {A B : Vector}
    (ha : ∀ i, value x (a i) = (A i : ℂ)) (hb : ∀ i, value x (b i) = (B i : ℂ)) :
    value x (a ⬝ᵥ b) = (((A ⬝ᵥ B) : ℝ) : ℂ) := by
  simp only [dotProduct, map_sum, map_mul, ha, hb, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem value_mulVec (x : Horizontal) {a : Matrix (Fin 3) (Fin 3) ExactSpectrum}
    {b : Fin 3 → ExactSpectrum} {A : Stress} {B : Vector}
    (ha : ∀ i j, value x (a i j) = (A i j : ℂ)) (hb : ∀ i, value x (b i) = (B i : ℂ))
    (i : Fin 3) : value x (a.mulVec b i) = (A.mulVec B i : ℂ) :=
  value_dot x (ha i) hb

private theorem value_cross (x : Horizontal) {a b : Fin 3 → ExactSpectrum} {A B : Vector}
    (ha : ∀ i, value x (a i) = (A i : ℂ)) (hb : ∀ i, value x (b i) = (B i : ℂ)) (i : Fin 3) :
    value x ((a ⨯₃ b) i) = (((A ⨯₃ B) i : ℝ) : ℂ) := by
  fin_cases i <;> simp [cross_apply, ha, hb, Matrix.cons_val_two]

private theorem value_curvature (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.curvatureSpectrum =
      (curvatureNumerator (o.slope x) (o.hessian x) : ℂ) := by
  simp only [curvatureSpectrum, curvatureNumerator, laplacian, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, map_add, map_sub, map_mul, map_one,
    o.value_slopeSquare, o.value_hessian, o.value_slope, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one]

private theorem value_normalization (x : Horizontal) (α : ℚ) (q : ExactSpectrum) (s : ℝ)
    (hq : value x q = (s : ℂ)) :
    value x (normalizationSpectrum α q) = (normalizationTaylor (α : ℝ) s : ℂ) := by
  simp only [normalizationSpectrum, normalizationTaylor, map_one, map_sub, map_add, map_mul,
    map_pow, GraphFlux.ExactSpectrum.value_rational, hq, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Rat.cast_add, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_mul, Rat.cast_div, Complex.ofReal_div, Complex.ofReal_ofNat]

theorem value_spectra (o : Operands) (x : Horizontal) :
    StressFields.map (value (o.p.fundamental • x)) o.spectra =
      StressFields.map Complex.ofReal (o.physicalFields x) := by
  let y := o.p.fundamental • x
  have graphChart : value y o.volume.chart = (depthCoordinate o.p (o.graph x) : ℂ) :=
    o.volume.value_chart o.p rfl x
  have flatChart : value y 1 = (depthCoordinate o.p 0 : ℂ) := by
    simp [y, depthCoordinate, o.p.physical.2.depth.ne']
  have bn (i : Fin 3) : value y ((o.stressSpectrum o.volume.chart).mulVec o.normalSpectrum i) =
      (o.viscousNormal x i : ℂ) :=
    value_mulVec y (o.value_stress _ _ x graphChart) (o.value_normal x) i
  have U := value_dot y (o.value_normal x) bn
  have L := value_dot y (o.value_normal x) (o.value_applied x)
  have V := value_cross y (o.value_normal x) bn
  have T := value_cross y (o.value_normal x) (o.value_applied x)
  have unit (i : Fin 3) : value y (![0, 0, 1] i) = (verticalUnit i : ℂ) := by
    fin_cases i <;> simp [verticalUnit, Matrix.cons_val_two]
  have flatShear (i : Fin 3) : value y (((o.stressSpectrum 1).mulVec ![0, 0, 1] - o.appliedSpectrum) i) =
      (((o.viscous 0 x).mulVec verticalUnit - o.applied x) i : ℂ) := by
    rw [Pi.sub_apply, map_sub, value_mulVec y (o.value_stress 1 0 x flatChart) unit,
      o.value_applied x, Pi.sub_apply, Complex.ofReal_sub]
  have flatCross := value_cross y unit flatShear
  have invTaylor : ∀ α : ℚ,
      value y (normalizationSpectrum α o.slopeSquareSpectrum) =
        (normalizationTaylor (α : ℝ) (slopeSquare (o.slope x)) : ℂ) :=
    fun α => value_normalization y α _ _ (o.value_slopeSquare x)
  dsimp only [y] at U L V T flatCross invTaylor
  have difference (a b : ExactSpectrum) := map_sub (value (o.p.fundamental • x)) a b
  simp only [StressFields.map, spectra, physicalFields, flatNormalResidual, normalApprox,
    flatRotatedTangentResidual, rotatedTangentApprox, laplacian,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, difference, map_add, map_mul, U, L, V, T, flatCross,
    o.value_stress 1 0 x flatChart, o.value_base 1 0 x flatChart, o.value_applied x, o.value_hessian,
    o.value_curvature, o.value_base _ _ x graphChart, invTaylor, GraphFlux.ExactSpectrum.value_rational,
    taylorInvSqrt, taylorInvDSqrt, taylorInvD, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  rfl

end Operands

end
end Navier.FreeSurfaceResponseCurl.GraphStress
