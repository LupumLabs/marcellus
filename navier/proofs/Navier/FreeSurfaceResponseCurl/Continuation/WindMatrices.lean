import Navier.FreeSurfaceResponseCurl.Continuation.Forcing
import Navier.FreeSurfaceResponse.Matrices

/-! Original undivided mass, viscous and height coupling entries. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseDetail (Sector)
open Navier.Semantics FreeSurfaceModeFamily Polynomial FreeSurfacePolynomialDenotation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def poloidalMassQ (p : RationalParameters) (k : Frequency) (i j : Fin 8) : ℚ :=
  let a := (poloidal i).polynomial
  let b := (poloidal j).polynomial
  p.density * p.depth * (moment (a * b) + moment (a.derivative * b.derivative) /
    (p.lambda k * p.depth ^ 2))

def poloidalStrainQ (p : RationalParameters) (k : Frequency) (i j : Fin 8) : ℚ :=
  let a := (poloidal i).polynomial
  let b := (poloidal j).polynomial
  let relative := p.lambda k * p.depth ^ 2
  p.viscosity / p.depth * (4 * moment (a.derivative * b.derivative) +
    moment ((a.derivative.derivative + C relative * a) * (b.derivative.derivative + C relative * b)) /
      relative)

def transverseMassQ (p : RationalParameters) (k : Frequency) (i j : Fin 8) : ℚ :=
  let a := (transversePotential i).polynomial.derivative
  let b := (transversePotential j).polynomial.derivative
  p.density * p.depth * p.lambda k * moment (a * b)

def transverseStrainQ (p : RationalParameters) (k : Frequency) (i j : Fin 8) : ℚ :=
  let a := (transversePotential i).polynomial.derivative
  let b := (transversePotential j).polynomial.derivative
  p.viscosity * p.lambda k / p.depth * (moment (a.derivative * b.derivative) +
    p.lambda k * p.depth ^ 2 * moment (a * b))

private theorem waveSquare_ne_zero (p : Parameters) (k : Frequency) : p.waveSquare k ≠ 0 := by
  rw [← p.waveNumber_sq k]
  exact pow_ne_zero _ (p.waveNumber_pos k).ne'

theorem poloidalMassQ_cast (p : RationalParameters) (k : Frequency) (i j : Fin 8) :
    (poloidalMassQ p k i j : ℝ) = massEntry p.parameters k (poloidal i) (poloidal j) := by
  simp only [poloidalMassQ, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_pow, p.lambda_cast]
  unfold massEntry
  have hq := waveSquare_ne_zero p.parameters k
  have hd : (p.depth : ℝ) ≠ 0 := by exact_mod_cast p.depth_pos.ne'
  generalize p.parameters.waveSquare k = q at hq ⊢
  dsimp only [RationalParameters.parameters]
  field_simp [hq, hd]

private theorem moment_curvature (a b : Polynomial ℚ) (c : ℚ) :
    moment ((a.derivative.derivative + C c * a) * (b.derivative.derivative + C c * b)) =
      moment (a.derivative.derivative * b.derivative.derivative) +
      c * moment (a.derivative.derivative * b + a * b.derivative.derivative) +
      c ^ 2 * moment (a * b) := by
  rw [show (a.derivative.derivative + C c * a) * (b.derivative.derivative + C c * b) =
      a.derivative.derivative * b.derivative.derivative +
      c • (a.derivative.derivative * b + a * b.derivative.derivative) + c ^ 2 • (a * b) by
    simp only [smul_eq_C_mul, map_pow]
    ring]
  simp only [FreeSurfacePolynomial.moment_add, moment_smul]

theorem poloidalStrainQ_cast (p : RationalParameters) (k : Frequency) (i j : Fin 8) :
    (poloidalStrainQ p k i j : ℝ) = strainEntry p.parameters k (poloidal i) (poloidal j) := by
  simp only [poloidalStrainQ, moment_curvature, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
    Rat.cast_pow, Rat.cast_ofNat, p.lambda_cast]
  unfold strainEntry
  have hq := waveSquare_ne_zero p.parameters k
  have hd : (p.depth : ℝ) ≠ 0 := by exact_mod_cast p.depth_pos.ne'
  generalize p.parameters.waveSquare k = q at hq ⊢
  dsimp only [RationalParameters.parameters]
  field_simp [hq, hd]

theorem transverseMassQ_cast (p : RationalParameters) (k : Frequency) (i j : Fin 8) :
    (transverseMassQ p k i j : ℝ) = transverseMassEntry p.parameters k
      (transversePotential i) (transversePotential j) := by
  simp only [transverseMassQ, transverseMassEntry, Rat.cast_mul, p.lambda_cast]
  rfl

theorem transverseStrainQ_cast (p : RationalParameters) (k : Frequency) (i j : Fin 8) :
    (transverseStrainQ p k i j : ℝ) = transverseStrainEntry p.parameters k
      (transversePotential i) (transversePotential j) := by
  simp only [transverseStrainQ, transverseStrainEntry, Rat.cast_mul, Rat.cast_div,
    Rat.cast_add, Rat.cast_pow, p.lambda_cast]
  have hd : (p.depth : ℝ) ≠ 0 := by exact_mod_cast p.depth_pos.ne'
  generalize p.parameters.waveSquare k = q
  dsimp only [RationalParameters.parameters]
  field_simp [hd]

end
end Navier.FreeSurfaceResponseCurl.Continuation
