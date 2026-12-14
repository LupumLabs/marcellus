import Navier.Grid3.MomentumTransport

/-! Exact centered endpoint momentum transport on the existing source-backed
periodic MAC topology. The nonlinear residual is the full original-state BE
equation. No nonlinear solve, native arithmetic or convergence is authenticated. -/

namespace Navier.Grid3.CenteredMomentumTransport

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

def centered (a left right : ℝ) : ℝ := a * (left + right) / 2

def flux (u : Faces grid → ℝ) (component direction : Fin 3) (cell : Cells grid) : ℝ :=
  centered (speed grid admitted u component direction cell)
    (faceValue grid admitted u component cell)
    (faceValue grid admitted u component (shift grid admitted direction true cell))

def convection (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) : Cells grid → ℝ :=
  fluxDivergence grid admitted c (flux grid admitted u component)

/-- A shared centered flux cancels independently of discrete divergence. -/
theorem momentum_cancellation (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) :
    ∑ cell, convection grid admitted c u component cell = 0 :=
  flux_total grid admitted c (flux grid admitted u component)

theorem dual_divergence (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    dualDivergence grid admitted c u component cell =
      (divergence grid admitted c u cell +
        divergence grid admitted c u (shift grid admitted component true cell)) / 2 :=
  MomentumTransport.dual_divergence grid admitted c u component cell

theorem centered_identity (a left right : ℝ) :
    2 * ((left - right) * centered a left right) = (left ^ 2 - right ^ 2) * a := by
  unfold centered
  ring

/-- Centered convection retains the signed dual-divergence work. -/
theorem component_energy_work (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) :
    2 * (∑ cell, faceValue grid admitted u component cell * convection grid admitted c u component cell) =
      MomentumTransport.divergenceWork grid admitted c u component := by
  rw [convection, flux_pairing]
  unfold MomentumTransport.divergenceWork dualDivergence
  rw [flux_pairing, mul_sum]
  apply sum_congr rfl
  intro direction _
  calc
    _ = (c (axisOf direction) : ℝ) *
        ∑ cell, 2 * ((faceValue grid admitted u component cell -
          faceValue grid admitted u component (shift grid admitted direction true cell)) *
            flux grid admitted u component direction cell) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro cell _
      ring
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro cell _
      exact centered_identity _ _ _

def transport (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid) : ℝ :=
  convection grid admitted c u (FaceTable.decode grid admitted face).1
    (FaceTable.decode grid admitted face).2

@[simp] theorem transport_encode (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component : Fin 3) (cell : Cells grid) :
    transport grid admitted c u (FaceTable.encode grid admitted (component, cell)) =
      convection grid admitted c u component cell := by
  simp only [transport, decode_encode]

theorem energy_work (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    2 * (∑ face, u face * transport grid admitted c u face) =
      ∑ component : Fin 3, MomentumTransport.divergenceWork grid admitted c u component := by
  rw [Stencils.face_sum grid admitted, mul_sum]
  apply sum_congr rfl
  intro component _
  simpa only [faceValue, transport_encode] using component_energy_work grid admitted c u component

theorem divergence_free_work_zero (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (closed : ∀ cell, divergence grid admitted c u cell = 0) :
    (∑ face, u face * transport grid admitted c u face) = 0 := by
  have identity := energy_work grid admitted c u
  have zero (component : Fin 3) : MomentumTransport.divergenceWork grid admitted c u component = 0 := by
    simp only [MomentumTransport.divergenceWork, dual_divergence_zero grid admitted c u closed,
      Pi.zero_apply, mul_zero, sum_const_zero]
  simp only [zero, sum_const_zero] at identity
  linarith

theorem constant_convection (c : Axis3 → ℝ≥0) (values : Fin 3 → ℝ) (component : Fin 3) :
    convection grid admitted c (constant grid admitted values) component = 0 := by
  funext cell
  simp only [convection, fluxDivergence, flux, speed, faceValue_constant, sub_self, mul_zero,
    sum_const_zero, Pi.zero_apply]

/-- The endpoint residual contains the original source, force and final centered
convection. A linear inner-solve residual is not substituted for this equation. -/
def residual (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old u force : Faces grid → ℝ)
    (pressure : Cells grid → ℝ) : Faces grid → ℝ :=
  fun face => (u face - old face) / dt + transport grid admitted c u face -
    (Viscosity.model grid admitted rate).rhs u face +
    (FaceTable.model grid admitted c).gradient pressure face - force face

theorem linear_residual (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old u force : Faces grid → ℝ)
    (pressure : Cells grid → ℝ) :
    Semantics.TransientStokes.momentumResidual (Viscosity.model grid admitted rate)
        (FaceTable.model grid admitted c) dt old u force pressure =
      residual grid admitted c rate dt old u force pressure - transport grid admitted c u := by
  funext face
  simp only [residual, Semantics.TransientStokes.momentumResidual, Pi.sub_apply]
  ring

theorem energy_scale (volume : ℝ) (u : Faces grid → ℝ) :
    energy grid volume u = volume * Semantics.TransientStokes.energy u := by
  simp only [energy, Semantics.TransientStokes.energy, Semantics.TransientStokes.dot, pow_two]
  ring

def temporalLoss (volume : ℝ) (old u : Faces grid → ℝ) : ℝ := energy grid volume (u - old)

def viscousLoss (rate : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Faces grid → ℝ) : ℝ :=
  volume * dt * (Viscosity.model grid admitted rate).dissipation u

def divergenceWork (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Faces grid → ℝ) : ℝ :=
  volume * dt / 2 * ∑ component : Fin 3, MomentumTransport.divergenceWork grid admitted c u component

def externalWork (volume dt : ℝ) (u force : Faces grid → ℝ) : ℝ :=
  volume * dt * ∑ face, u face * force face

def residualWork (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old u force : Faces grid → ℝ)
    (pressure : Cells grid → ℝ) : ℝ :=
  volume * dt * ∑ face, u face * residual grid admitted c rate dt old u force pressure face

def pressureWork (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Faces grid → ℝ)
    (pressure : Cells grid → ℝ) : ℝ :=
  volume * dt * ∑ cell, pressure cell * divergence grid admitted c u cell

/-- The full original-state account holds for every candidate, with its actual
nonlinear residual and signed divergence/pressure work retained. -/
theorem backwardEuler_account (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0)
    (old u force : Faces grid → ℝ) (pressure : Cells grid → ℝ) :
    energy grid volume u - energy grid volume old + temporalLoss grid volume old u +
        viscousLoss grid admitted rate volume dt u + divergenceWork grid admitted c volume dt u -
        externalWork grid volume dt u force - residualWork grid admitted c rate volume dt old u force pressure -
        pressureWork grid admitted c volume dt u pressure = 0 := by
  have base := Semantics.TransientStokes.backwardEuler_energy
    (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c) dt nonzero old u force pressure
  rw [linear_residual] at base
  simp only [Semantics.TransientStokes.dot, Pi.sub_apply, mul_sub, sum_sub_distrib] at base
  have scaled := congrArg (fun value : ℝ => volume * value) base
  have convectionWork := congrArg (fun value : ℝ => volume * dt / 2 * value) (energy_work grid admitted c u)
  simp only [temporalLoss, viscousLoss, divergenceWork, externalWork, residualWork, pressureWork,
    energy_scale, MomentumTransport.divergence]
  linear_combination scaled - convectionWork

theorem divergenceWork_zero (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Faces grid → ℝ)
    (closed : ∀ cell, divergence grid admitted c u cell = 0) :
    divergenceWork grid admitted c volume dt u = 0 := by
  simp only [divergenceWork, MomentumTransport.divergenceWork,
    dual_divergence_zero grid admitted c u closed, Pi.zero_apply, mul_zero, sum_const_zero]

theorem pressureWork_zero (c : Axis3 → ℝ≥0) (volume dt : ℝ) (u : Faces grid → ℝ)
    (pressure : Cells grid → ℝ) (closed : ∀ cell, divergence grid admitted c u cell = 0) :
    pressureWork grid admitted c volume dt u pressure = 0 := by
  simp only [pressureWork, closed, mul_zero, sum_const_zero]

theorem solved_unforced_account (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0)
    (old u : Faces grid → ℝ) (pressure : Cells grid → ℝ)
    (closed : ∀ cell, divergence grid admitted c u cell = 0)
    (solved : residual grid admitted c rate dt old u 0 pressure = 0) :
    energy grid volume u + temporalLoss grid volume old u + viscousLoss grid admitted rate volume dt u =
      energy grid volume old := by
  have identity := backwardEuler_account grid admitted c rate volume dt nonzero old u 0 pressure
  simp only [divergenceWork_zero grid admitted c volume dt u closed,
    pressureWork_zero grid admitted c volume dt u pressure closed, externalWork, residualWork,
    solved, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero, add_zero] at identity
  linarith

theorem temporalLoss_nonnegative (volume : ℝ) (nonnegative : 0 ≤ volume) (old u : Faces grid → ℝ) :
    0 ≤ temporalLoss grid volume old u := by
  rw [temporalLoss, energy_scale]
  exact mul_nonneg nonnegative (div_nonneg (Semantics.TransientStokes.dot_self_nonnegative _) (by norm_num))

theorem viscousLoss_nonnegative (rate : Axis3 → ℝ≥0) (volume dt : ℝ)
    (volume_nonnegative : 0 ≤ volume) (dt_nonnegative : 0 ≤ dt) (u : Faces grid → ℝ) :
    0 ≤ viscousLoss grid admitted rate volume dt u :=
  mul_nonneg (mul_nonneg volume_nonnegative dt_nonnegative)
    (Viscosity.dissipation_nonnegative grid admitted rate u)

theorem unforced_decay (c rate : Axis3 → ℝ≥0) (volume dt : ℝ)
    (volume_nonnegative : 0 ≤ volume) (positive : 0 < dt)
    (old u : Faces grid → ℝ) (pressure : Cells grid → ℝ)
    (closed : ∀ cell, divergence grid admitted c u cell = 0)
    (solved : residual grid admitted c rate dt old u 0 pressure = 0) :
    energy grid volume u ≤ energy grid volume old := by
  have identity := solved_unforced_account grid admitted c rate volume dt positive.ne' old u pressure closed solved
  have temporal := temporalLoss_nonnegative grid volume volume_nonnegative old u
  have physical := viscousLoss_nonnegative grid admitted rate volume dt volume_nonnegative positive.le u
  linarith

end
end Navier.Grid3.CenteredMomentumTransport
