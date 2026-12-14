import Navier.FreeSurfaceResponse.PressureTransfer
import Navier.FreeSurfaceResponseCurl.GraphFlux.SpectrumModes

/-! Pressure from the poloidal profile and its physical-time rate. The finite
signed carriers give the perturbation pressure with no absolute mean mode. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (modalAt value)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Pressure in Pa at chart coordinate `r`, with `rate` in units per second. -/
def pressurePolynomials (a : RationalParameters) (w rate : Projection.RatModes) :
    Projection.RatModes := fun m ph =>
  let h := a.depth
  let k₂ := Projection.squareQ a.fundamental m
  let wr := (w m ph).derivative
  C (a.viscosity / h) * (C (k₂ * h ^ 2)⁻¹ * wr.derivative.derivative - wr) -
    C (a.density / (k₂ * h)) * (rate m ph).derivative

def phaseJet (w : Projection.RatModes) (r : ℝ) (m : Fin 3) (order : ℕ) : PhaseVector :=
  WithLp.toLp 2 (fun ph => Projection.evalQ r (Polynomial.derivative^[order] (w m ph)))

def phasePressure (p : Parameters) (w rate : Projection.RatModes) (r : ℝ) (m : Fin 3) :
    PhaseVector :=
  PressureTransfer.phasePressure p (responseBand.frequency m)
    (phaseJet w r m 1) (phaseJet w r m 3) (phaseJet rate r m 1)

/-- The same pressure polynomial is evaluated at any real `z`, including graph
points above the fixed reference surface. -/
def physicalPressure (p : Parameters) (w rate : Projection.RatModes) (z : ℝ)
    (x : Horizontal) : ℝ :=
  physicalHeight p (phasePressure p w rate (depthCoordinate p z)) x

def pressureSpectrum (a : RationalParameters) (w rate : Projection.RatModes)
    (chart : ExactSpectrum) : ExactSpectrum :=
  modalAt (fun m _ ph => pressurePolynomials a w rate m ph) chart 0

theorem evaluate_pressurePolynomials (a : RationalParameters) (w rate : Projection.RatModes)
    (r : ℝ) (m : Fin 3) :
    Projection.evaluateModal (fun n _ ph => pressurePolynomials a w rate n ph) r m 0 =
      phasePressure a.parameters w rate r m := by
  apply PiLp.ext
  intro ph
  simp only [Projection.evaluateModal, PiLp.toLp_apply, pressurePolynomials, map_sub, map_mul,
    Projection.evalQ_C, phasePressure, PressureTransfer.phasePressure, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, phaseJet, Function.iterate_succ_apply', Function.iterate_zero_apply,
    Rat.cast_div, Rat.cast_inv, Rat.cast_mul, Rat.cast_pow,
    Projection.squareQ_cast a.parameters a.fundamental rfl]
  rfl

theorem value_pressureSpectrum (a : RationalParameters) (w rate : Projection.RatModes)
    (chart : ExactSpectrum) (z : ℝ) (x : Horizontal)
    (hc : value (a.parameters.fundamental • x) chart =
      (depthCoordinate a.parameters z : ℂ)) :
    value (a.parameters.fundamental • x) (pressureSpectrum a w rate chart) =
      (physicalPressure a.parameters w rate z x : ℂ) := by
  rw [pressureSpectrum, GraphFlux.ExactSpectrum.value_modalAt _ _ _ _ _ hc]
  simp only [evaluate_pressurePolynomials, physicalPressure, physicalHeight]

end
end Navier.FreeSurfaceResponseCurl.GraphStress
