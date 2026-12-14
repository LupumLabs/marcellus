import Navier.FreeSurfaceResponse.Parameters
import Navier.FreeSurfaceResponse.Traction
import Navier.Semantics.FreeSurfaceModeIndex

/-! Original-frequency readout and normalized area. Metre coordinates pull back
by k0; turn coordinates are fractions of 2π/k0. Amplitudes are not rescaled. -/

namespace Navier.FreeSurfaceResponse

open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceModeTraction
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def catalogue : Fin 3 → Index :=
  ![xAxis 0, yAxis 1, ⟨![1,2], Or.inl (by norm_num)⟩]

def responseBand : Band (Fin 3) where
  frequency := fun i => frequency (catalogue i)
  distinct := by
    intro i j same
    have first := congrFun same 0
    have second := congrFun same 1
    fin_cases i <;> fin_cases j
    all_goals try norm_num [catalogue, frequency, xAxis, yAxis] at first
    all_goals try norm_num [catalogue, frequency, xAxis, yAxis] at second
    all_goals rfl
  noOpposite := fun i j => positive_neg_exclusive (catalogue i).2 (catalogue j).2

theorem catalogue_words (i : Fin 3) :
    (responseBand.frequency i).wavevector = (![![1,0], ![0,2], ![1,2]] : Fin 3 → Fin 2 → ℤ) i := by
  fin_cases i <;> rfl

def physicalHeight (p : Parameters) (a : Fin 3 → PhaseVector) (metres : Horizontal) : ℝ :=
  bandHeight responseBand a (p.fundamental • metres)

def turnHeight (a : Fin 3 → PhaseVector) (turns : Horizontal) : ℝ :=
  bandHeight responseBand a ((2*Real.pi) • turns)

theorem turnHeight_eq (p : Parameters) (a : Fin 3 → PhaseVector) (turns : Horizontal) :
    physicalHeight p a (p.period • turns) = turnHeight a turns := by
  have scale : p.fundamental*p.period = 2*Real.pi := by
    simpa only [mul_one] using p.turn_coordinate 1
  simp only [physicalHeight, turnHeight, smul_smul, scale]

def physicalSlope (p : Parameters) (a : Fin 3 → PhaseVector) (direction metres : Horizontal) : ℝ :=
  p.fundamental * bandSlope responseBand a direction (p.fundamental • metres)

def horizontalCoefficient (p : Parameters) (k : Frequency)
    (verticalSlope transverse : PhaseVector) (j : Fin 2) : PhaseVector :=
  (wave p k j/(p.waveSquare k*p.physical.1.depth)) • phaseTurn verticalSlope +
    perpendicular p k j • transverse

/-- Horizontal derivatives use `k_j*T`; vertical differentiation uses `1/h`.
This coefficient identity applies to every depth and both real phases. -/
theorem incompressible_coefficients (p : Parameters) (k : Frequency)
    (verticalSlope transverse : PhaseVector) :
    (∑ j, wave p k j • phaseTurn (horizontalCoefficient p k verticalSlope transverse j)) +
      p.physical.1.depth⁻¹ • verticalSlope = 0 := by
  have square := (FreeSurfaceModeFamily.waveSquare_pos k).ne'
  dsimp [FreeSurfaceModeFamily.waveSquare] at square
  apply PiLp.ext
  intro phase
  fin_cases phase <;>
    simp [horizontalCoefficient, wave, perpendicular, phaseTurn_apply, Fin.sum_univ_two,
      Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare] <;>
    field_simp [square, p.fundamental_pos.ne', p.physical.2.depth.ne'] <;> ring

def normalizedMean (p : Parameters) (f : Horizontal → ℝ) : ℝ :=
  patchMean (fun y => f (p.fundamental⁻¹ • y))

theorem physicalHeight_mean_square (p : Parameters) (a : Fin 3 → PhaseVector) :
    normalizedMean p (fun x => physicalHeight p a x^2) = ∑ i, ‖a i‖^2 := by
  simp only [normalizedMean, physicalHeight, smul_smul,
    mul_inv_cancel₀ p.fundamental_pos.ne', one_smul]
  exact bandHeight_mean_square responseBand a

theorem physicalSlope_mean_square (p : Parameters) (a : Fin 3 → PhaseVector) (direction : Horizontal) :
    normalizedMean p (fun x => physicalSlope p a direction x^2) =
      p.fundamental^2 * ∑ i, directionFactor (responseBand.frequency i).wavevector direction^2 * ‖a i‖^2 := by
  simp only [normalizedMean, physicalSlope, smul_smul,
    mul_inv_cancel₀ p.fundamental_pos.ne', one_smul, mul_pow]
  change patchMean (p.fundamental^2 • (fun y => bandSlope responseBand a direction y^2)) = _
  rw [patchMean_smul, bandSlope_mean_square]

/-- Whole-patch energy/work is a separate area conversion, in physical units. -/
def totalFromMean (p : Parameters) (mean : ℝ) : ℝ := p.period^2*mean

end
end Navier.FreeSurfaceResponse
