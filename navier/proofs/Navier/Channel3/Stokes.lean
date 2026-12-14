import Navier.Channel3.Viscosity

/-! Full original-state backward Euler work on actual compact channel tables.
All rates, inverse spacings and the common physical volume are independent exact
inputs. This is an identity for arbitrary candidate fields and residuals. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

namespace Navier.Channel3.Stokes

open FaceTable Semantics
noncomputable section

abbrev Velocity (grid : ChannelLayout3) := Faces grid → ℝ
abbrev Pressure (grid : ChannelLayout3) := Cells grid → ℝ

def energy (grid : ChannelLayout3) (volume : ℝ) (u : Velocity grid) : ℝ :=
  volume * TransientStokes.energy u

def residual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old u force : Velocity grid) (pressure : Pressure grid) : Velocity grid :=
  TransientStokes.momentumResidual (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    dt old u force pressure

def temporalLoss (grid : ChannelLayout3) (volume : ℝ) (old u : Velocity grid) : ℝ := energy grid volume (u - old)

def interiorLoss (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Velocity grid) : ℝ :=
  volume * dt * (Viscosity.model grid admitted rate).interiorDissipation u

def wallLoss (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Velocity grid) (lower : Bool) : ℝ :=
  volume * dt * Viscosity.wallDissipation grid admitted rate u lower

def externalWork (grid : ChannelLayout3) (volume dt : ℝ) (u force : Velocity grid) : ℝ :=
  volume * dt * TransientStokes.dot u force

def residualWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old u force : Velocity grid) (pressure : Pressure grid) : ℝ :=
  volume * dt * TransientStokes.dot u (residual grid admitted c rate dt old u force pressure)

def pressureWork (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Velocity grid) (pressure : Pressure grid) : ℝ :=
  volume * dt * TransientStokes.dot pressure ((FaceTable.model grid admitted c).divergence u)

theorem original_residual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old u force : Velocity grid) (pressure : Pressure grid) (face : Faces grid) :
    residual grid admitted c rate dt old u force pressure face =
      (u face - old face) / dt - (Viscosity.model grid admitted rate).rhs u face +
        (FaceTable.model grid admitted c).gradient pressure face - force face := by
  simp only [residual, TransientStokes.momentumResidual]
  ring

/-- Signed full account, retaining each wall, pressure and original-state residual. -/
theorem backwardEuler_account (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0)
    (old u force : Velocity grid) (pressure : Pressure grid) :
    energy grid volume u - energy grid volume old + temporalLoss grid volume old u +
      interiorLoss grid admitted rate volume dt u + wallLoss grid admitted rate volume dt u true +
      wallLoss grid admitted rate volume dt u false - externalWork grid volume dt u force -
      residualWork grid admitted c rate volume dt old u force pressure -
      pressureWork grid admitted c volume dt u pressure = 0 := by
  have account := TransientStokes.backwardEuler_energy (Viscosity.model grid admitted rate)
    (FaceTable.model grid admitted c) dt nonzero old u force pressure
  rw [Viscosity.dissipation_split] at account
  have scaled := congrArg (fun value : ℝ => volume * value) account
  simp only [energy, temporalLoss, interiorLoss, wallLoss, externalWork, residualWork, pressureWork, residual]
  nlinarith [scaled]

theorem temporal_nonnegative (grid : ChannelLayout3) (volume : ℝ) (positive : 0 ≤ volume)
    (old u : Velocity grid) : 0 ≤ temporalLoss grid volume old u :=
  mul_nonneg positive (div_nonneg (TransientStokes.dot_self_nonnegative _) (by norm_num))

/-- Exact solved, divergence-free, unforced candidates lose only temporal and
physical energy. This does not assert that a native solver produces them. -/
theorem unforced_decay (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (positive_volume : 0 ≤ volume) (positive_dt : 0 < dt)
    (old u : Velocity grid) (pressure : Pressure grid)
    (solved : residual grid admitted c rate dt old u 0 pressure = 0)
    (closed : (FaceTable.model grid admitted c).divergence u = 0) :
    energy grid volume u ≤ energy grid volume old := by
  exact mul_le_mul_of_nonneg_left
    (TransientStokes.backwardEuler_unforced_decay (Viscosity.model grid admitted rate)
      (FaceTable.model grid admitted c) dt positive_dt old u pressure solved closed) positive_volume

end
end Navier.Channel3.Stokes
