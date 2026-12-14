import Navier.Channel3.Certificate.StagePressure
import Navier.Channel3.Certificate.PressureRegressions
import Navier.Channel3.Certificate.WallRegressions

/-! Independent finite time, original-source pressure and strictness controls. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.StageRegressions

open FaceTable PressureGraph StageAlgebra StageResidual
open SourceRegressions CenteredRegressionEvaluation PressureEvaluation
noncomputable section

def asymmetric (grid : ChannelLayout3) : Stages .radau grid := fun stage _ => if stage.val = 0 then 2 else -3
def equalStages (grid : ChannelLayout3) : Stages .radau grid := fun _ _ => 2

theorem time_rows (grid : ChannelLayout3) (face : Faces grid) :
    timeLinear .radau grid (1 / 8) (asymmetric grid) 0 face = 12 ∧
    timeLinear .radau grid (1 / 8) (asymmetric grid) 1 face = -132 ∧
    weighted .radau (fun stage => asymmetric grid stage face * timeLinear .radau grid (1 / 8) (asymmetric grid) stage face) = 117 ∧
    weighted .radau (fun stage => equalStages grid stage face * timeLinear .radau grid (1 / 8) (equalStages grid) stage face) = 32 := by
  norm_num [timeLinear, timeEntry, asymmetric, equalStages, weighted, weight, Fin.sum_univ_two]

theorem noncubic_time_work :
    stagePair .radau noncubicLayout (asymmetric noncubicLayout)
      (timeLinear .radau noncubicLayout (1 / 8) (asymmetric noncubicLayout)) = 19305 ∧
    stageSquared .radau noncubicLayout (asymmetric noncubicLayout) = 3465 / 4 := by
  norm_num [stagePair, pair, stageSquared, squaredNorm, weighted, weight, asymmetric, timeLinear, timeEntry,
    Fin.sum_univ_two, noncubicLayout]

theorem q_convection_zero (grid : ChannelLayout3) (coefficients : Axis3 → ℚ) (face : Nat) :
    qConvection grid coefficients (fun _ => 0) face = 0 := by
  have fluxZero (boundary : CenteredCoordinates.Datum) : fluxValue (fun _ => 0) boundary = 0 := by
    cases boundary <;> norm_num [fluxValue]
  simp only [qConvection, fluxZero, sub_self, mul_zero, sum_const_zero]

theorem source_convection_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) :
    CenteredTransport.convection grid admitted spacings (0 : Faces grid → ℝ) = 0 := by
  have zero : CenteredRegressionEvaluation.lift grid (fun _ => 0) = 0 := by
    funext face
    norm_num [CenteredRegressionEvaluation.lift]
  calc
    _ = CenteredTransport.convection grid admitted spacings (CenteredRegressionEvaluation.lift grid (fun _ => 0)) := by rw [zero]
    _ = 0 := by
      funext face
      rw [convection_cast grid admitted spacings coefficients coefficients_exact, q_convection_zero]
      norm_num

abbrev grid := noncubicLayout
abbrev admitted := noncubic_layout_admitted
def q : Cells grid → ℝ := pressureLift grid (PressureFinite.pressure grid)
def old : Faces grid → ℝ := gradientMap grid admitted spacings q
def physicalPressures : Pressures .radau grid := fun stage => (if stage.val = 0 then (16 : ℝ) else -16) • q

theorem original_source_nonzero : divergenceMap grid admitted spacings old ⟨0, by decide⟩ = 405 := by
  have lap := PressureRegressions.raw_noncubic_axes_and_seams.2.2.2.2.2
  change -divergenceMap grid admitted spacings old ⟨0, by decide⟩ = -405 at lap
  linarith

theorem physical_pressure_words :
    physicalPressures 0 (cell0 grid admitted) = 0 ∧ physicalPressures 1 (cell0 grid admitted) = 0 ∧
    physicalPressures 0 ⟨1, by decide⟩ = 16 ∧ physicalPressures 1 ⟨1, by decide⟩ = -16 := by
  norm_num [physicalPressures, q, pressureLift, PressureFinite.pressure, cell0,
    grid, noncubicLayout, nx, component, Std.Array.make]

theorem original_radau_equations :
    StageResidual.residual .radau grid admitted spacings WallFinite.rate (1 / 8) old 0 0 physicalPressures = 0 := by
  have zeroC : convectionStages .radau grid admitted spacings 0 = 0 := by
    funext stage
    exact source_convection_zero grid admitted
  simp only [StageResidual.residual, bare, derivative, map_zero, zero_add, zeroC, add_zero, sub_zero]
  funext stage face
  change sourceTerm .radau grid (1 / 8) old stage face + gradientMap grid admitted spacings (physicalPressures stage) face = 0
  fin_cases stage
  · simp only [sourceTerm, physicalPressures, ↓reduceIte, map_smul,
      Pi.smul_apply, smul_eq_mul, old]
    ring
  · simp only [sourceTerm, physicalPressures, one_ne_zero, ↓reduceIte, map_smul,
      Pi.smul_apply, smul_eq_mul, old]
    ring

theorem original_be_equations :
    StageResidual.residual .backwardEuler grid admitted spacings WallFinite.rate (1 / 8) old 0 0 (fun _ => (8 : ℝ) • q) = 0 := by
  have zeroC : convectionStages .backwardEuler grid admitted spacings 0 = 0 := by
    funext stage
    exact source_convection_zero grid admitted
  simp only [StageResidual.residual, bare, derivative, map_zero, zero_add, zeroC, add_zero, sub_zero]
  funext stage face
  fin_cases stage
  change sourceTerm .backwardEuler grid (1 / 8) old 0 face + gradientMap grid admitted spacings ((8 : ℝ) • q) face = 0
  rw [map_smul]
  simp only [sourceTerm, Pi.smul_apply, smul_eq_mul, old]
  ring

theorem stage_pressure_not_one_potential : physicalPressures 0 ≠ physicalPressures 1 := by
  intro same
  have value := congrFun same ⟨1, by decide⟩
  rw [physical_pressure_words.2.2.1, physical_pressure_words.2.2.2] at value
  norm_num at value

def repairs : Stages .radau grid := fun stage => (if stage.val = 0 then (1 : ℝ) else -2) • old

theorem coupled_repair_words (face : Faces grid) :
    timeLinear .radau grid (1 / 8) repairs 0 face = 4 * old face ∧
    timeLinear .radau grid (1 / 8) repairs 1 face = -76 * old face := by
  norm_num [timeLinear, timeEntry, repairs, Fin.sum_univ_two]
  constructor <;> ring

theorem full_temporal_repair_coefficients :
    (∑ j : Fin 2, |timeEntry .radau (1 / 8) 0 j| * (if j.val = 0 then 1 else 2)) = 20 ∧
    (∑ j : Fin 2, |timeEntry .radau (1 / 8) 1 j| * (if j.val = 0 then 1 else 2)) = 76 ∧
    StagePressure.stageRadius .radau 3 1 = 6 := by
  have squareRoot : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [timeEntry, Fin.sum_univ_two, StagePressure.stageRadius, weight, Real.sqrt_div, squareRoot]

def originalForces : Stages .radau grid := fun stage face =>
  if stage.val = 0 then 3 * old face else -5 * old face

theorem unsolved_distinct_original_forces :
    StageResidual.residual .radau grid admitted spacings WallFinite.rate (1 / 8) old originalForces 0 physicalPressures = -originalForces ∧
    scaledResidual .radau grid admitted spacings WallFinite.rate (1 / 8) old originalForces 0 physicalPressures =
      (-(1 / 4 : ℝ)) • originalForces := by
  have zero := original_radau_equations
  have identity : StageResidual.residual .radau grid admitted spacings WallFinite.rate (1 / 8) old originalForces 0 physicalPressures =
      StageResidual.residual .radau grid admitted spacings WallFinite.rate (1 / 8) old 0 0 physicalPressures - originalForces := by
    unfold StageResidual.residual bare
    abel
  have raw : StageResidual.residual .radau grid admitted spacings WallFinite.rate (1 / 8) old originalForces 0 physicalPressures = -originalForces := by
    rw [identity, zero, zero_sub]
  constructor
  · exact raw
  · have zeroC : convectionStages .radau grid admitted spacings 0 = 0 := by
      funext stage
      exact source_convection_zero grid admitted
    unfold scaledResidual
    rw [zeroC, map_zero]
    funext stage face
    fin_cases stage <;>
      simp only [numerator, sigma, RadauWork.numerator, physicalPressures, gradientStages, ↓reduceIte,
        Fin.ext_iff, one_ne_zero, map_smul, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, old] <;> norm_num <;> ring

theorem projected_coupled_repair :
    liftMap .radau grid (Projection.P grid admitted spacings PressureRegressions.spacings_positive)
      (timeLinear .radau grid (1 / 8) repairs) = 0 := by
  funext stage
  change Projection.P grid admitted spacings PressureRegressions.spacings_positive
    (timeLinear .radau grid (1 / 8) repairs stage) = 0
  rw [timeLinear_stage]
  rw [map_sum]
  apply sum_eq_zero
  intro j _
  rw [map_smul]
  change _ • Projection.P grid admitted spacings PressureRegressions.spacings_positive ((if j.val = 0 then (1 : ℝ) else -2) • old) = 0
  rw [map_smul, old, P_gradient, smul_zero, smul_zero]

theorem thin_mean_rows :
    thinOne.normal_faces.val = 0 ∧
    (∀ face : Faces thinOne, qConvection thinOne coefficients (WallFinite.uniformX thinOne) face.val = 0) ∧
    (∀ face : Faces thinOne, -qViscous thinOne WallFinite.qRate (WallFinite.uniformX thinOne) face.val =
      28 * WallFinite.uniformX thinOne face.val) := by
  decide +kernel

theorem strict_boundary_and_zero_radius :
    ¬((2 : ℚ) * 3 < 6) ∧ ((2 : ℚ) * (5 / 2) < 6) ∧ ((0 : ℚ) / 7 = 0) ∧
    ¬((1 : ℚ) * 1 < 1) := by decide +kernel

theorem local_invertibility_not_all_root_uniqueness :
    (0 : ℚ) ^ 2 - 0 = 0 ∧ (1 : ℚ) ^ 2 - 1 = 0 ∧ (0 : ℚ) ≠ 1 ∧
    2 * (0 : ℚ) - 1 ≠ 0 := by decide +kernel

end
end Navier.Channel3.Certificate.StageRegressions
