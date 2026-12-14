import Navier.FreeSurfaceResponse.Readout
import Mathlib.Analysis.Complex.Trigonometric

/-! Exact pressure-output and boundary-pencil algebra. The boundary jets below
are explicit harmonic/viscous formulas, not traces of a constructed solution.
No positive-time, Dirichlet-to-Neumann, Laplace inversion, or native execution
correspondence theorem is asserted here. -/

namespace Navier.FreeSurfaceResponse.PressureTransfer

open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeTraction
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Unit-longitudinal shear after the original real phase rotation. This `J`
is `phaseTurn`; it is unrelated to the complex Laplace variable below. -/
def rotatedLoad (p : Parameters) (k : Frequency)
    (shear : Fin 2 → PhaseVector) : PhaseVector :=
  -(p.waveNumber k)⁻¹ • phaseTurn (longitudinalShear p k shear)

theorem rotatedLoad_turn (p : Parameters) (k : Frequency)
    (shear : Fin 2 → PhaseVector) :
    phaseTurn (rotatedLoad p k shear) =
      (p.waveNumber k)⁻¹ • longitudinalShear p k shear := by
  simp [rotatedLoad, map_smul, phaseTurn_turn]

/-- Contact with the existing original-load row, for both real phases. -/
theorem poloidalForce_rotated (p : Parameters) (k : Frequency)
    (normal : PhaseVector) (shear : Fin 2 → PhaseVector) (shape : ClampedPolynomial) :
    poloidalForce p k normal shear shape = shape.profile.top • normal +
      (shape.profile.slope 1/(p.waveNumber k*p.physical.1.depth)) •
        rotatedLoad p k shear := by
  apply PiLp.ext
  intro phase
  simp only [poloidalForce, rotatedLoad, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, ← p.waveNumber_sq k]
  field_simp [(p.waveNumber_pos k).ne', p.physical.2.depth.ne']
  ring

/-- Original pressure from longitudinal momentum, with physical-time rate. -/
def phasePressure (p : Parameters) (k : Frequency)
    (wr wrrr wrt : PhaseVector) : PhaseVector :=
  (p.physical.1.viscosity/p.physical.1.depth) •
      ((p.waveSquare k*p.physical.1.depth^2)⁻¹ • wrrr-wr) -
    (p.physical.1.density/(p.waveSquare k*p.physical.1.depth)) • wrt

/-- The Cartesian longitudinal momentum uses the existing readout map. -/
theorem horizontal_momentum (p : Parameters) (k : Frequency)
    (wr wrrr wrt : PhaseVector) (j : Fin 2) :
    p.physical.1.density • horizontalCoefficient p k wrt 0 j -
        p.physical.1.viscosity •
          (p.physical.1.depth⁻¹^2 • horizontalCoefficient p k wrrr 0 j -
            p.waveSquare k • horizontalCoefficient p k wr 0 j) +
        wave p k j • phaseTurn (phasePressure p k wr wrrr wrt) = 0 := by
  apply PiLp.ext
  intro phase
  fin_cases phase <;>
    simp [horizontalCoefficient, phasePressure, phaseTurn_apply] <;>
    field_simp [(p.waveNumber_pos k).ne', (p.waveNumber_sq k).symm,
      p.physical.2.depth.ne'] <;> ring

def phaseNormalStress (p : Parameters) (k : Frequency)
    (wr wrrr wrt : PhaseVector) : PhaseVector :=
  (2*p.physical.1.viscosity/p.physical.1.depth) • wr-phasePressure p k wr wrrr wrt

/-- The acceleration term survives in the natural normal row. -/
theorem natural_normal_row (p : Parameters) (k : Frequency)
    (wr wrrr wrt height : PhaseVector) :
    phaseNormalStress p k wr wrrr wrt + p.restoring k • height =
      (p.physical.1.density/(p.waveSquare k*p.physical.1.depth)) • wrt +
      (3*p.physical.1.viscosity/p.physical.1.depth) • wr -
      (p.physical.1.viscosity/(p.waveSquare k*p.physical.1.depth^3)) • wrrr +
      p.restoring k • height := by
  apply PiLp.ext
  intro phase
  simp only [phaseNormalStress, phasePressure, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [p.physical.2.depth.ne']
  ring

/-- Unit-longitudinal tangential traction, before applying `-J`. -/
def phaseShear (p : Parameters) (k : Frequency)
    (w wrr : PhaseVector) : PhaseVector :=
  (p.physical.1.viscosity/(p.waveNumber k*p.physical.1.depth^2)) •
    phaseTurn (wrr+(p.waveSquare k*p.physical.1.depth^2) • w)

theorem cartesian_shear (p : Parameters) (k : Frequency)
    (w wrr : PhaseVector) (j : Fin 2) :
    p.physical.1.viscosity •
        (p.physical.1.depth⁻¹ • horizontalCoefficient p k wrr 0 j +
          wave p k j • phaseTurn w) =
      (wave p k j/p.waveNumber k) • phaseShear p k w wrr := by
  apply PiLp.ext
  intro phase
  fin_cases phase <;>
    simp [horizontalCoefficient, phaseShear, phaseTurn_apply] <;>
    rw [← p.waveNumber_sq k] <;>
    field_simp [(p.waveNumber_pos k).ne', p.physical.2.depth.ne']
  all_goals ring

theorem rotated_shear (p : Parameters) (k : Frequency) (w wrr : PhaseVector) :
    -phaseTurn (phaseShear p k w wrr) =
      (p.physical.1.viscosity/(p.waveNumber k*p.physical.1.depth^2)) •
        (wrr+(p.waveSquare k*p.physical.1.depth^2) • w) := by
  simp [phaseShear, map_smul, phaseTurn_turn, add_comm]

-- All scalar spectral quantities act on one phase; no complex encoding of J.
abbrev q (p : Parameters) (k : Frequency) : ℂ := p.waveNumber k
abbrev h (p : Parameters) : ℂ := p.physical.1.depth
abbrev rho (p : Parameters) : ℂ := p.physical.1.density
abbrev mu (p : Parameters) : ℂ := p.physical.1.viscosity
abbrev restoring (p : Parameters) (k : Frequency) : ℂ := p.restoring k

theorem q_ne_zero (p : Parameters) (k : Frequency) : q p k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (p.waveNumber_pos k).ne'

theorem h_ne_zero (p : Parameters) : h p ≠ 0 :=
  Complex.ofReal_ne_zero.mpr p.physical.2.depth.ne'

theorem rho_ne_zero (p : Parameters) : rho p ≠ 0 :=
  Complex.ofReal_ne_zero.mpr p.physical.2.density.ne'

theorem mu_ne_zero (p : Parameters) : mu p ≠ 0 :=
  Complex.ofReal_ne_zero.mpr p.physical.2.viscosity.ne'

/-- Spectral admissions for the algebraic chart. Branch selection is explicit;
neither its existence nor holomorphic dependence is inferred from this record. -/
structure SpectralPoint (p : Parameters) (k : Frequency) where
  s : ℂ
  m : ℂ
  frequency_ne_zero : s ≠ 0
  root_equation : mu p*m^2 = mu p*(q p k)^2+rho p*s
  root_right_half_plane : 0 < m.re
  shear_denominator_ne_zero : 1+(q p k/m)^2 ≠ 0
  exponential_denominator_ne_zero : 1-(Complex.exp (-m*h p))^2 ≠ 0

/-- A positive real frequency supplies a genuine instance of the admissions.
This says nothing about inversion of the boundary matrix or a contour. -/
theorem spectralPoint_nonempty (p : Parameters) (k : Frequency) :
    Nonempty (SpectralPoint p k) := by
  have frequency : 0 < 3*p.physical.1.viscosity*p.waveNumber k^2/p.physical.1.density :=
    div_pos (mul_pos (mul_pos (by norm_num) p.physical.2.viscosity)
      (sq_pos_of_pos (p.waveNumber_pos k))) p.physical.2.density
  have ratioEq : q p k/(2*q p k) = (1/2 : ℂ) := by
    field_simp [q_ne_zero p k]
  refine ⟨{
    s := (3*p.physical.1.viscosity*p.waveNumber k^2/p.physical.1.density : ℝ)
    m := 2*q p k
    frequency_ne_zero := Complex.ofReal_ne_zero.mpr frequency.ne'
    root_equation := ?_
    root_right_half_plane := ?_
    shear_denominator_ne_zero := ?_
    exponential_denominator_ne_zero := ?_ }⟩
  · push_cast
    field_simp [rho_ne_zero p]
    ring
  · change 0 < ((2*(p.waveNumber k : ℂ)).re : ℝ)
    simpa using mul_pos (show (0 : ℝ) < 2 by norm_num) (p.waveNumber_pos k)
  · rw [ratioEq]
    norm_num
  · have exponent : -(2*q p k)*h p = ((-2*p.waveNumber k*p.physical.1.depth : ℝ) : ℂ) := by
      push_cast
      ring
    rw [exponent, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub]
    apply Complex.ofReal_ne_zero.mpr
    have negative : -2*p.waveNumber k*p.physical.1.depth < 0 := by
      nlinarith [mul_pos (p.waveNumber_pos k) p.physical.2.depth]
    have small := Real.exp_lt_one_iff.mpr negative
    have positive := Real.exp_pos (-2*p.waveNumber k*p.physical.1.depth)
    nlinarith

namespace SpectralPoint

variable {p : Parameters} {k : Frequency}

def waveRatio (d : SpectralPoint p k) : ℂ := q p k/d.m
def ratio (d : SpectralPoint p k) : ℂ := (1-d.waveRatio^2)/(1+d.waveRatio^2)
def epsilon (d : SpectralPoint p k) : ℂ := restoring p k*q p k/(rho p*d.s^2)
def topTanh (_d : SpectralPoint p k) : ℂ := Real.tanh (p.waveNumber k*p.physical.1.depth)
def topSech (_d : SpectralPoint p k) : ℂ := (Real.cosh (p.waveNumber k*p.physical.1.depth))⁻¹
def decayingExponential (d : SpectralPoint p k) : ℂ := Complex.exp (-d.m*h p)
def viscousCoth (d : SpectralPoint p k) : ℂ :=
  (1+d.decayingExponential^2)/(1-d.decayingExponential^2)
def viscousCsch (d : SpectralPoint p k) : ℂ :=
  2*d.decayingExponential/(1-d.decayingExponential^2)

theorem m_ne_zero (d : SpectralPoint p k) : d.m ≠ 0 := by
  intro zero
  have positive := d.root_right_half_plane
  rw [zero] at positive
  exact (lt_irrefl (0 : ℝ)) positive

theorem dispersion_factor (d : SpectralPoint p k) :
    mu p*d.m^2*(1-d.waveRatio^2) = rho p*d.s := by
  have ratioSquare : d.m^2*d.waveRatio^2 = (q p k)^2 := by
    unfold waveRatio
    field_simp [d.m_ne_zero]
  calc
    _ = mu p*d.m^2-mu p*(q p k)^2 := by
      rw [mul_sub, mul_one, mul_assoc (mu p) (d.m^2), ratioSquare]
    _ = rho p*d.s := by linear_combination d.root_equation

theorem ratio_viscous (d : SpectralPoint p k) :
    mu p*(d.m^2+(q p k)^2)*d.ratio = rho p*d.s := by
  have relation : d.m^2*d.waveRatio^2 = (q p k)^2 := by
    unfold waveRatio
    field_simp [d.m_ne_zero]
  have expand : d.m^2*(1+d.waveRatio^2) = d.m^2+(q p k)^2 := by
    rw [mul_add, mul_one, relation]
  have plus : 1+d.waveRatio^2 ≠ 0 := d.shear_denominator_ne_zero
  calc
    _ = mu p*(d.m^2*(1+d.waveRatio^2))*d.ratio := by rw [expand]
    _ = mu p*d.m^2*(1-d.waveRatio^2) := by
      unfold ratio
      field_simp [plus]
    _ = rho p*d.s := d.dispersion_factor

theorem minus_ne_zero (d : SpectralPoint p k) : 1-d.waveRatio^2 ≠ 0 := by
  intro zero
  have eq := d.dispersion_factor
  rw [zero, mul_zero] at eq
  exact mul_ne_zero (rho_ne_zero p) d.frequency_ne_zero eq.symm

theorem plus_ne_zero (d : SpectralPoint p k) : 1+d.waveRatio^2 ≠ 0 :=
  d.shear_denominator_ne_zero

theorem fourth_ne_zero (d : SpectralPoint p k) : 1-d.waveRatio^4 ≠ 0 := by
  rw [show 1-d.waveRatio^4 = (1-d.waveRatio^2)*(1+d.waveRatio^2) by ring]
  exact mul_ne_zero d.minus_ne_zero d.plus_ne_zero

/-- Pressure coordinates are P=p(top), V=p_y(bottom)/q, both in Pa. -/
def harmonicTopDerivative (d : SpectralPoint p k) (P V : ℂ) : ℂ :=
  q p k*(d.topTanh*P+d.topSech*V)

def harmonicBottomValue (d : SpectralPoint p k) (P V : ℂ) : ℂ :=
  d.topSech*P-d.topTanh*V

/-- Top velocity obtained by eliminating the physical shear row, not normal balance. -/
def topVelocity (d : SpectralPoint p k) (P V S : ℂ) : ℂ :=
  -q p k*d.ratio/(rho p*d.s)*(d.topTanh*P+d.topSech*V-S)

def height (d : SpectralPoint p k) (P V S : ℂ) : ℂ := d.topVelocity P V S/d.s

def viscousBottomValue (d : SpectralPoint p k) (V : ℂ) : ℂ := q p k*V/(rho p*d.s)

def viscousTopValue (d : SpectralPoint p k) (P V S : ℂ) : ℂ :=
  d.topVelocity P V S+d.harmonicTopDerivative P V/(rho p*d.s)

def viscousTopSlope (d : SpectralPoint p k) (P V S : ℂ) : ℂ :=
  d.m*(d.viscousCoth*d.viscousTopValue P V S-d.viscousCsch*d.viscousBottomValue V)

def bottomSlope (d : SpectralPoint p k) (P V S : ℂ) : ℂ :=
  -(q p k)^2*d.harmonicBottomValue P V/(rho p*d.s) +
    d.m*(d.viscousCsch*d.viscousTopValue P V S-d.viscousCoth*d.viscousBottomValue V)

/-- Explicit r-jets: each physical-y derivative is multiplied by h^order. -/
structure Jet where
  value : ℂ
  radialSlope : ℂ
  radialSecond : ℂ
  radialThird : ℂ
  radialSlopeRate : ℂ

def topJet (d : SpectralPoint p k) (P V S : ℂ) : Jet where
  value := d.topVelocity P V S
  radialSlope := h p*(-(q p k)^2*P/(rho p*d.s)+d.viscousTopSlope P V S)
  radialSecond := (h p)^2*(-(q p k)^2*d.harmonicTopDerivative P V/(rho p*d.s) +
    d.m^2*d.viscousTopValue P V S)
  radialThird := (h p)^3*(-(q p k)^4*P/(rho p*d.s)+d.m^2*d.viscousTopSlope P V S)
  radialSlopeRate := d.s*(h p*(-(q p k)^2*P/(rho p*d.s)+d.viscousTopSlope P V S))

def pressure (j : Jet) : ℂ :=
  mu p/h p*(j.radialThird/((q p k)^2*(h p)^2)-j.radialSlope) -
    rho p/((q p k)^2*h p)*j.radialSlopeRate

/-- The spectral jet readout is the complex extension of the original real
phase readout; no normalized clock or extra phase factor is inserted. -/
theorem pressure_real_component (wr wrrr wrt : PhaseVector) (phase : Fin 2)
    (value second : ℂ) :
    pressure (p := p) (k := k)
        ⟨value, wr phase, second, wrrr phase, wrt phase⟩ =
      ((phasePressure p k wr wrrr wrt phase : ℝ) : ℂ) := by
  simp only [pressure, phasePressure, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  push_cast
  rw [← p.waveNumber_sq k]
  push_cast
  field_simp [h_ne_zero p]

def shear (j : Jet) : ℂ :=
  mu p/(q p k*(h p)^2)*(j.radialSecond+(q p k)^2*(h p)^2*j.value)

theorem shear_real_component (w wrr : PhaseVector) (phase : Fin 2)
    (slope third rate : ℂ) :
    shear (p := p) (k := k) ⟨w phase, slope, wrr phase, third, rate⟩ =
      (((-phaseTurn (phaseShear p k w wrr)) phase : ℝ) : ℂ) := by
  rw [rotated_shear]
  simp only [shear, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  push_cast
  rw [← p.waveNumber_sq k]
  push_cast
  rfl

def normalStress (j : Jet) : ℂ := -pressure (p := p) (k := k) j+2*mu p/h p*j.radialSlope

def normalResidual (d : SpectralPoint p k) (P V S N : ℂ) : ℂ :=
  normalStress (p := p) (k := k) (d.topJet P V S)+restoring p k*d.height P V S-N

def matrix11 (d : SpectralPoint p k) : ℂ :=
  (1+d.waveRatio^2)/(1-d.waveRatio^2)-4*d.waveRatio^3*d.viscousCoth*d.topTanh/(1-d.waveRatio^4) +
    d.epsilon*d.ratio*d.topTanh
def matrix12 (d : SpectralPoint p k) : ℂ :=
  2*d.waveRatio*d.viscousCsch/(1-d.waveRatio^2)-4*d.waveRatio^3*d.viscousCoth*d.topSech/(1-d.waveRatio^4) +
    d.epsilon*d.ratio*d.topSech
def matrix21 (d : SpectralPoint p k) : ℂ :=
  d.waveRatio*d.topSech-2*d.waveRatio^2*d.viscousCsch*d.topTanh/(1+d.waveRatio^2)
def matrix22 (d : SpectralPoint p k) : ℂ :=
  d.viscousCoth-d.waveRatio*d.topTanh-2*d.waveRatio^2*d.viscousCsch*d.topSech/(1+d.waveRatio^2)
def topLoad (d : SpectralPoint p k) : ℂ :=
  2*d.waveRatio*d.viscousCoth/(1+d.waveRatio^2)+d.epsilon*d.ratio
def bottomLoad (d : SpectralPoint p k) : ℂ := d.viscousCsch*d.ratio

def row1 (d : SpectralPoint p k) (P V S N : ℂ) : ℂ :=
  d.matrix11*P+d.matrix12*V+N-d.topLoad*S
def row2 (d : SpectralPoint p k) (P V S : ℂ) : ℂ :=
  d.matrix21*P+d.matrix22*V-d.bottomLoad*S

theorem kinematic (d : SpectralPoint p k) (P V S : ℂ) :
    d.s*d.height P V S = (d.topJet P V S).value := by
  dsimp [height, topJet]
  field_simp [d.frequency_ne_zero]

/-- Pressure cancellation uses dispersion and the rate, independently of N. -/
theorem reconstructed_pressure (d : SpectralPoint p k) (P V S : ℂ) :
    pressure (p := p) (k := k) (d.topJet P V S) = P := by
  unfold pressure topJet
  dsimp only
  field_simp [q_ne_zero p k, h_ne_zero p, rho_ne_zero p, d.frequency_ne_zero]
  linear_combination rho p*d.s*d.viscousTopSlope P V S*d.root_equation

theorem reconstructed_shear (d : SpectralPoint p k) (P V S : ℂ) :
    shear (p := p) (k := k) (d.topJet P V S) = S := by
  unfold shear topJet viscousTopValue topVelocity harmonicTopDerivative
  dsimp only
  field_simp [q_ne_zero p k, h_ne_zero p, rho_ne_zero p, d.frequency_ne_zero]
  linear_combination -(d.topTanh*P+d.topSech*V-S)*d.ratio_viscous +
    (d.topTanh*P+d.topSech*V)*d.root_equation

theorem viscous_top_value (d : SpectralPoint p k) (P V S : ℂ) :
    d.viscousTopValue P V S = q p k/(rho p*d.s)*
      (2*d.waveRatio^2/(1+d.waveRatio^2)*(d.topTanh*P+d.topSech*V)+d.ratio*S) := by
  unfold viscousTopValue topVelocity harmonicTopDerivative ratio
  field_simp [rho_ne_zero p, d.frequency_ne_zero, d.plus_ne_zero]
  ring

theorem viscous_gain (d : SpectralPoint p k) :
    mu p*d.m*q p k/(rho p*d.s) = d.waveRatio/(1-d.waveRatio^2) := by
  calc
    _ = d.waveRatio*(mu p*d.m^2/(rho p*d.s)) := by
      unfold waveRatio
      field_simp [d.m_ne_zero]
    _ = d.waveRatio/(1-d.waveRatio^2) := by
      rw [← d.dispersion_factor]
      field_simp [mu_ne_zero p, d.m_ne_zero, d.minus_ne_zero]

theorem normal_viscous_term (d : SpectralPoint p k) (P V S : ℂ) :
    2*mu p/h p*(d.topJet P V S).radialSlope =
      2*d.waveRatio/(1-d.waveRatio^2)*(-d.waveRatio*P +
        d.viscousCoth*(2*d.waveRatio^2/(1+d.waveRatio^2)*(d.topTanh*P+d.topSech*V)+d.ratio*S)-
        d.viscousCsch*V) := by
  have mAlpha : d.m*d.waveRatio = q p k := by
    unfold waveRatio
    field_simp [d.m_ne_zero]
  calc
    _ = 2*(mu p*d.m*q p k/(rho p*d.s))*(-d.waveRatio*P +
        d.viscousCoth*(2*d.waveRatio^2/(1+d.waveRatio^2)*(d.topTanh*P+d.topSech*V)+d.ratio*S)-
        d.viscousCsch*V) := by
      dsimp only [topJet]
      rw [viscousTopSlope, d.viscous_top_value]
      unfold viscousBottomValue
      rw [← mAlpha]
      field_simp [h_ne_zero p, rho_ne_zero p, d.frequency_ne_zero]
      ring
    _ = _ := by rw [d.viscous_gain]; ring

theorem normal_row (d : SpectralPoint p k) (P V S N : ℂ) :
    d.normalResidual P V S N = -d.row1 P V S N := by
  unfold normalResidual normalStress
  rw [d.reconstructed_pressure, d.normal_viscous_term]
  unfold row1 matrix11 matrix12 topLoad height topVelocity epsilon ratio
  field_simp [rho_ne_zero p, d.frequency_ne_zero,
    d.minus_ne_zero, d.plus_ne_zero, d.fourth_ne_zero]
  ring

theorem bottom_row (d : SpectralPoint p k) (P V S : ℂ) :
    d.bottomSlope P V S = -(d.m*q p k/(rho p*d.s))*d.row2 P V S := by
  unfold bottomSlope
  rw [d.viscous_top_value]
  unfold harmonicBottomValue viscousBottomValue row2 matrix21 matrix22 bottomLoad ratio
  have mAlpha : d.m*d.waveRatio = q p k := by
    unfold waveRatio
    field_simp [d.m_ne_zero]
  field_simp [rho_ne_zero p, d.frequency_ne_zero, d.plus_ne_zero]
  linear_combination (q p k)*(1+d.waveRatio^2)*(d.topSech*P-d.topTanh*V)*mAlpha

theorem boundary_rows_iff (d : SpectralPoint p k) (P V S N : ℂ) :
    (d.normalResidual P V S N = 0 ∧ d.bottomSlope P V S = 0) ↔
      (d.row1 P V S N = 0 ∧ d.row2 P V S = 0) := by
  have scale : d.m*q p k/(rho p*d.s) ≠ 0 :=
    div_ne_zero (mul_ne_zero d.m_ne_zero (q_ne_zero p k))
      (mul_ne_zero (rho_ne_zero p) d.frequency_ne_zero)
  rw [d.normal_row, d.bottom_row, neg_eq_zero, mul_eq_zero]
  simp only [neg_ne_zero.mpr scale, false_or]

def determinant (d : SpectralPoint p k) : ℂ := d.matrix11*d.matrix22-d.matrix12*d.matrix21

def solvedPressure (d : SpectralPoint p k) (S N : ℂ) : ℂ :=
  ((-N+d.topLoad*S)*d.matrix22-d.matrix12*(d.bottomLoad*S))/d.determinant

def solvedBottomPressure (d : SpectralPoint p k) (S N : ℂ) : ℂ :=
  (d.matrix11*(d.bottomLoad*S)-(-N+d.topLoad*S)*d.matrix21)/d.determinant

/-- The finite solve is conditional on a nonzero determinant, not a sampled
determinant or a claimed sector theorem. -/
theorem cramer_rows (d : SpectralPoint p k) (S N : ℂ) (invertible : d.determinant ≠ 0) :
    d.row1 (d.solvedPressure S N) (d.solvedBottomPressure S N) S N = 0 ∧
      d.row2 (d.solvedPressure S N) (d.solvedBottomPressure S N) S = 0 := by
  constructor
  all_goals simp only [row1, row2, solvedPressure, solvedBottomPressure]
  all_goals field_simp [invertible]
  all_goals unfold determinant
  all_goals ring

theorem cramer_unique (d : SpectralPoint p k) (P V S N : ℂ)
    (invertible : d.determinant ≠ 0) (first : d.row1 P V S N = 0)
    (second : d.row2 P V S = 0) :
    P = d.solvedPressure S N ∧ V = d.solvedBottomPressure S N := by
  constructor
  · unfold solvedPressure
    apply (eq_div_iff invertible).2
    unfold row1 at first
    unfold row2 at second
    unfold determinant
    linear_combination d.matrix22*first-d.matrix12*second
  · unfold solvedBottomPressure
    apply (eq_div_iff invertible).2
    unfold row1 at first
    unfold row2 at second
    unfold determinant
    linear_combination d.matrix11*second-d.matrix21*first

/-- The solved scaled pencil satisfies the explicit physical rows, and its
independently recovered pressure equals the Cramer pressure coordinate. -/
theorem solved_boundary_pressure (d : SpectralPoint p k) (S N : ℂ)
    (invertible : d.determinant ≠ 0) :
    pressure (p := p) (k := k) (d.topJet (d.solvedPressure S N) (d.solvedBottomPressure S N) S) =
        d.solvedPressure S N ∧
      d.normalResidual (d.solvedPressure S N) (d.solvedBottomPressure S N) S N = 0 ∧
      d.bottomSlope (d.solvedPressure S N) (d.solvedBottomPressure S N) S = 0 := by
  exact ⟨d.reconstructed_pressure _ _ _,
    (d.boundary_rows_iff _ _ _ _).2 (d.cramer_rows S N invertible)⟩

end SpectralPoint
end
end Navier.FreeSurfaceResponse.PressureTransfer
