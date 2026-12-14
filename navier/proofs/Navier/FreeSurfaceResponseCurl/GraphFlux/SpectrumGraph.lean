import Navier.FreeSurfaceResponseCurl.GraphFlux.Kinematics
import Navier.FreeSurfaceResponseCurl.GraphFlux.SpectrumModes

/-! Full graph evaluation, flat value and the linear displacement term for
the same Cartesian polynomials. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open ExactSpectrum
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

structure Operands where
  depth : ℚ
  fundamental : ℚ
  height : Fin 3 → Fin 2 → ℚ
  poloidal : Projection.RatModes
  transverse : Projection.RatModes

namespace Operands

def graph (o : Operands) (p : Parameters) : Horizontal → ℝ :=
  physicalHeight p (fun m => phases (o.height m))

def velocity (o : Operands) (p : Parameters) : Transport.SlabVelocity :=
  physicalVelocity p (Projection.realProfiles o.poloidal) (Projection.realProfiles o.transverse)

def velocityModal (o : Operands) : Projection.Modal :=
  Projection.velocityPolynomials o.depth o.fundamental o.poloidal o.transverse

def verticalGradientModal (o : Operands) : Projection.Modal := fun m i ph =>
  Projection.gradientPolynomials o.depth o.fundamental o.poloidal o.transverse m i 2 ph

theorem verticalGradient_top_component (o : Operands) (m : Fin 3) (ph : Fin 2) :
    o.verticalGradientModal m 2 ph = Polynomial.C o.depth⁻¹ * (o.poloidal m ph).derivative :=
  rfl

def slope (o : Operands) (j : Fin 2) : ExactSpectrum :=
  band (fun m ph => Projection.waveQ o.fundamental m j * Stretching.quarterTurn (o.height m) ph)

def chart (o : Operands) : ExactSpectrum :=
  1 + rational o.depth⁻¹ * band o.height

def full (o : Operands) : ExactSpectrum :=
  modalAt o.velocityModal o.chart 2 -
    ∑ j : Fin 2, modalAt o.velocityModal o.chart j.castSucc * o.slope j

def flat (o : Operands) : ExactSpectrum :=
  modalAt o.velocityModal 1 2

def variation (o : Operands) : ExactSpectrum :=
  band o.height * modalAt o.verticalGradientModal 1 2 -
    ∑ j : Fin 2, modalAt o.velocityModal 1 j.castSucc * o.slope j

theorem value_height (o : Operands) (p : Parameters) (x : Horizontal) :
    value (p.fundamental • x) (band o.height) = (o.graph p x : ℂ) :=
  value_band _ _

theorem value_slope (o : Operands) (p : Parameters) (hk : (o.fundamental : ℝ) = p.fundamental)
    (x : Horizontal) (j : Fin 2) :
    value (p.fundamental • x) (o.slope j) = (horizontalPartial (o.graph p) x j : ℂ) := by
  rw [slope, value_band, graph, physicalHeight_horizontalPartial]
  apply congrArg Complex.ofReal
  change physicalHeight p _ x = physicalHeight p _ x
  congr 1
  funext m
  apply PiLp.ext
  intro ph
  simp only [phases, PiLp.toLp_apply, Rat.cast_mul, Projection.waveQ_cast p _ hk,
    FreeSurfaceModeTraction.phaseTurn_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases ph <;> simp [Stretching.quarterTurn]

theorem value_chart (o : Operands) (p : Parameters) (hh : (o.depth : ℝ) = p.physical.1.depth)
    (x : Horizontal) :
    value (p.fundamental • x) o.chart = (depthCoordinate p (o.graph p x) : ℂ) := by
  simp only [chart, map_add, map_one, map_mul, value_rational, value_height, Rat.cast_inv, hh]
  have dh := p.physical.2.depth.ne'
  norm_cast
  unfold depthCoordinate
  field_simp
  ring

theorem value_velocity (o : Operands) (p : Parameters)
    (hh : (o.depth : ℝ) = p.physical.1.depth) (hk : (o.fundamental : ℝ) = p.fundamental)
    (r : ExactSpectrum) (z : ℝ) (x : Horizontal) (i : Fin 3)
    (hr : value (p.fundamental • x) r = (depthCoordinate p z : ℂ)) :
    value (p.fundamental • x) (modalAt o.velocityModal r i) = (o.velocity p z x i : ℂ) := by
  rw [value_modalAt _ _ _ _ _ hr, velocity,
    Projection.physicalVelocity_polynomials p o.depth o.fundamental hh hk]
  rfl

theorem value_velocity_flat (o : Operands) (p : Parameters)
    (hh : (o.depth : ℝ) = p.physical.1.depth) (hk : (o.fundamental : ℝ) = p.fundamental)
    (x : Horizontal) (i : Fin 3) :
    value (p.fundamental • x) (modalAt o.velocityModal 1 i) = (o.velocity p 0 x i : ℂ) := by
  apply value_velocity _ _ hh hk
  simp [depthCoordinate, p.physical.2.depth.ne']

theorem value_verticalGradient_flat (o : Operands) (p : Parameters)
    (hh : (o.depth : ℝ) = p.physical.1.depth) (hk : (o.fundamental : ℝ) = p.fundamental)
    (x : Horizontal) (i : Fin 3) :
    value (p.fundamental • x) (modalAt o.verticalGradientModal 1 i) =
      (Stretching.cartesianGradient (o.velocity p) 0 x i 2 : ℂ) := by
  have chart0 : value (p.fundamental • x) 1 = (depthCoordinate p 0 : ℂ) := by
    simp [depthCoordinate, p.physical.2.depth.ne']
  rw [value_modalAt _ _ _ _ _ chart0, velocity,
    Projection.physicalGradient_polynomials p o.depth o.fundamental hh hk]
  rfl

theorem value_full (o : Operands) (p : Parameters)
    (hh : (o.depth : ℝ) = p.physical.1.depth) (hk : (o.fundamental : ℝ) = p.fundamental)
    (x : Horizontal) :
    value (p.fundamental • x) o.full = (graphFlux (o.velocity p) (o.graph p) x : ℂ) := by
  simp only [full, graphFlux, map_sub, map_sum, map_mul, value_velocity o p hh hk _ _ _ _
    (value_chart o p hh x), value_slope o p hk, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul]

theorem value_flat (o : Operands) (p : Parameters)
    (hh : (o.depth : ℝ) = p.physical.1.depth) (hk : (o.fundamental : ℝ) = p.fundamental)
    (x : Horizontal) :
    value (p.fundamental • x) o.flat = (graphFlux (o.velocity p) 0 x : ℂ) := by
  rw [flat, graphFlux_flat, value_velocity_flat o p hh hk]

theorem value_variation (o : Operands) (p : Parameters)
    (hh : (o.depth : ℝ) = p.physical.1.depth) (hk : (o.fundamental : ℝ) = p.fundamental)
    (x : Horizontal) :
    value (p.fundamental • x) o.variation = (firstVariation (o.velocity p) (o.graph p) x : ℂ) := by
  simp only [variation, firstVariation, map_sub, map_sum, map_mul, value_height,
    value_verticalGradient_flat o p hh hk, value_velocity_flat o p hh hk, value_slope o p hk,
    Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]

end Operands

end
end Navier.FreeSurfaceResponseCurl.GraphFlux
