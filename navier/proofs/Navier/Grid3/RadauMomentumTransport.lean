import Navier.Grid3.CenteredMomentumTransport

/-! Exact two-stage Radau IIA on the existing source-backed periodic MAC model.
The inverse tableau defines both derivatives from the original source and the
two actual stages. Full stage residuals, divergence and pressure work remain in
the account. No nonlinear solver or native arithmetic is authenticated. -/

namespace Navier.Grid3.RadauMomentumTransport

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

/-- Index 0 is the one-third-time stage; index 1 is the endpoint. -/
abbrev Stages := Fin 2 → Faces grid → ℝ
abbrev Pressures := Fin 2 → Cells grid → ℝ

def weighted (quantity : Fin 2 → ℝ) : ℝ := 3 / 4 * quantity 0 + 1 / 4 * quantity 1

/-- Twice the inverse-tableau combination, before division by the timestep. -/
def numerator (old : Faces grid → ℝ) (stages : Stages grid) (stage : Fin 2) : Faces grid → ℝ :=
  fun face => if stage = 0 then 3 * stages 0 face + stages 1 face - 4 * old face
    else -9 * stages 0 face + 5 * stages 1 face + 4 * old face

def derivative (dt : ℝ) (old : Faces grid → ℝ) (stages : Stages grid) (stage : Fin 2) : Faces grid → ℝ :=
  fun face => numerator grid old stages stage face / (2 * dt)

/-- The exact original-source stage equation, with an independent physical force
and pressure at each stage. It is not a lagged inner-solve equation. -/
def residual (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (stages forces : Stages grid) (pressures : Pressures grid) (stage : Fin 2) : Faces grid → ℝ :=
  fun face => derivative grid dt old stages stage face +
    CenteredMomentumTransport.transport grid admitted c (stages stage) face -
    (Viscosity.model grid admitted rate).rhs (stages stage) face +
    (FaceTable.model grid admitted c).gradient (pressures stage) face - forces stage face

/-- Integer-scaled stage defect. It avoids division by dt in residual work. -/
def scaledResidual (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (stages forces : Stages grid) (pressures : Pressures grid) (stage : Fin 2) : Faces grid → ℝ :=
  fun face => numerator grid old stages stage face + 2 * dt *
    (CenteredMomentumTransport.transport grid admitted c (stages stage) face -
      (Viscosity.model grid admitted rate).rhs (stages stage) face +
      (FaceTable.model grid admitted c).gradient (pressures stage) face - forces stage face)

theorem scaledResidual_eq (c rate : Axis3 → ℝ≥0) (dt : ℝ) (nonzero : dt ≠ 0)
    (old : Faces grid → ℝ) (stages forces : Stages grid) (pressures : Pressures grid) (stage : Fin 2) :
    scaledResidual grid admitted c rate dt old stages forces pressures stage =
      fun face => 2 * dt * residual grid admitted c rate dt old stages forces pressures stage face := by
  funext face
  simp only [scaledResidual, residual, derivative]
  field_simp
  ring

theorem stage_reconstruction (dt : ℝ) (nonzero : dt ≠ 0) (old : Faces grid → ℝ)
    (stages : Stages grid) (face : Faces grid) :
    old face + dt * (5 / 12 * derivative grid dt old stages 0 face -
        1 / 12 * derivative grid dt old stages 1 face) = stages 0 face ∧
      old face + dt * (3 / 4 * derivative grid dt old stages 0 face +
        1 / 4 * derivative grid dt old stages 1 face) = stages 1 face := by
  simp only [derivative, numerator, Fin.isValue, reduceIte, one_ne_zero]
  constructor <;> field_simp <;> ring

/-- Stiff accuracy installs the actual last velocity stage. -/
theorem endpoint_identity (dt : ℝ) (nonzero : dt ≠ 0) (old : Faces grid → ℝ)
    (stages : Stages grid) (face : Faces grid) :
    old face + dt * weighted (fun stage => derivative grid dt old stages stage face) = stages 1 face :=
  (stage_reconstruction grid dt nonzero old stages face).2

def temporalLoss (volume : ℝ) (old : Faces grid → ℝ) (stages : Stages grid) : ℝ :=
  volume / 8 * ∑ face, (3 * stages 0 face - stages 1 face - 2 * old face) ^ 2

theorem temporalLoss_derivatives (volume dt : ℝ) (nonzero : dt ≠ 0)
    (old : Faces grid → ℝ) (stages : Stages grid) :
    temporalLoss grid volume old stages =
      volume * dt ^ 2 / 32 * ∑ face,
        (derivative grid dt old stages 0 face - derivative grid dt old stages 1 face) ^ 2 := by
  simp only [temporalLoss, mul_sum]
  apply sum_congr rfl
  intro face _
  simp only [derivative, numerator, Fin.isValue, reduceIte, one_ne_zero]
  field_simp
  ring

theorem time_pairing (volume : ℝ) (old : Faces grid → ℝ) (stages : Stages grid) :
    volume / 2 * weighted (fun stage => ∑ face, stages stage face * numerator grid old stages stage face) =
      energy grid volume (stages 1) - energy grid volume old + temporalLoss grid volume old stages := by
  simp only [weighted, numerator, Fin.isValue, reduceIte, one_ne_zero, energy, temporalLoss,
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro face _
  ring

def viscousLoss (rate : Axis3 → ℝ≥0) (volume dt : ℝ) (stages : Stages grid) : ℝ :=
  weighted (fun stage => CenteredMomentumTransport.viscousLoss grid admitted rate volume dt (stages stage))

def divergenceWork (c : Axis3 → ℝ≥0) (volume dt : ℝ) (stages : Stages grid) : ℝ :=
  weighted (fun stage => CenteredMomentumTransport.divergenceWork grid admitted c volume dt (stages stage))

def externalWork (volume dt : ℝ) (stages forces : Stages grid) : ℝ :=
  weighted (fun stage => CenteredMomentumTransport.externalWork grid volume dt (stages stage) (forces stage))

def residualWork (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Faces grid → ℝ)
    (stages forces : Stages grid) (pressures : Pressures grid) : ℝ :=
  volume / 2 * weighted (fun stage => ∑ face, stages stage face *
    scaledResidual grid admitted c rate dt old stages forces pressures stage face)

def pressureWork (c : Axis3 → ℝ≥0) (volume dt : ℝ) (stages : Stages grid)
    (pressures : Pressures grid) : ℝ :=
  weighted (fun stage => CenteredMomentumTransport.pressureWork grid admitted c volume dt
    (stages stage) (pressures stage))

theorem residualWork_eq (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (nonzero : dt ≠ 0)
    (old : Faces grid → ℝ) (stages forces : Stages grid) (pressures : Pressures grid) :
    residualWork grid admitted c rate volume dt old stages forces pressures =
      volume * dt * weighted (fun stage => ∑ face, stages stage face *
        residual grid admitted c rate dt old stages forces pressures stage face) := by
  have pairing (stage : Fin 2) : (∑ face, stages stage face *
      (2 * dt * residual grid admitted c rate dt old stages forces pressures stage face)) =
      2 * dt * ∑ face, stages stage face *
        residual grid admitted c rate dt old stages forces pressures stage face := by
    rw [mul_sum]
    apply sum_congr rfl
    intro face _
    ring
  simp only [residualWork, scaledResidual_eq grid admitted c rate dt nonzero, weighted, pairing]
  ring

theorem stage_account (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Faces grid → ℝ)
    (stages forces : Stages grid) (pressures : Pressures grid) (stage : Fin 2) :
    volume / 2 * (∑ face, stages stage face * numerator grid old stages stage face) +
        CenteredMomentumTransport.viscousLoss grid admitted rate volume dt (stages stage) +
        CenteredMomentumTransport.divergenceWork grid admitted c volume dt (stages stage) -
        CenteredMomentumTransport.externalWork grid volume dt (stages stage) (forces stage) -
        volume / 2 * (∑ face, stages stage face *
          scaledResidual grid admitted c rate dt old stages forces pressures stage face) -
        CenteredMomentumTransport.pressureWork grid admitted c volume dt (stages stage) (pressures stage) = 0 := by
  have convection := CenteredMomentumTransport.energy_work grid admitted c (stages stage)
  have viscosity := Viscosity.work grid admitted rate (stages stage)
  have pressure := (FaceTable.model grid admitted c).pairing (pressures stage) (stages stage)
  have expanded : (∑ face, stages stage face *
      scaledResidual grid admitted c rate dt old stages forces pressures stage face) =
      (∑ face, stages stage face * numerator grid old stages stage face) + 2 * dt *
        ((∑ face, stages stage face * CenteredMomentumTransport.transport grid admitted c (stages stage) face) -
          (∑ face, stages stage face * (Viscosity.model grid admitted rate).rhs (stages stage) face) +
          (∑ face, stages stage face * (FaceTable.model grid admitted c).gradient (pressures stage) face) -
          (∑ face, stages stage face * forces stage face)) := by
    calc
      _ = ∑ face, (stages stage face * numerator grid old stages stage face + 2 * dt *
          (stages stage face * CenteredMomentumTransport.transport grid admitted c (stages stage) face -
            stages stage face * (Viscosity.model grid admitted rate).rhs (stages stage) face +
            stages stage face * (FaceTable.model grid admitted c).gradient (pressures stage) face -
            stages stage face * forces stage face)) := by
        apply sum_congr rfl
        intro face _
        simp only [scaledResidual]
        ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, mul_sum, mul_add, mul_sub]
  rw [expanded]
  simp only [CenteredMomentumTransport.viscousLoss,
    CenteredMomentumTransport.divergenceWork, CenteredMomentumTransport.externalWork,
    CenteredMomentumTransport.pressureWork, MomentumTransport.divergence]
  have grad : (∑ face, stages stage face *
      (FaceTable.model grid admitted c).gradient (pressures stage) face) =
      -(∑ cell, pressures stage cell * (FaceTable.model grid admitted c).divergence (stages stage) cell) := by
    have reversed := congrArg Neg.neg pressure
    simpa only [neg_neg, mul_comm] using reversed.symm
  rw [viscosity, grad]
  linear_combination -(volume * dt / 2) * convection

/-- This holds for arbitrary candidates and all signed defects. No stage solve
or exact continuity premise is required by the account. -/
theorem radau_account (c rate : Axis3 → ℝ≥0) (volume dt : ℝ) (old : Faces grid → ℝ)
    (stages forces : Stages grid) (pressures : Pressures grid) :
    energy grid volume (stages 1) - energy grid volume old + temporalLoss grid volume old stages +
        viscousLoss grid admitted rate volume dt stages + divergenceWork grid admitted c volume dt stages -
        externalWork grid volume dt stages forces -
        residualWork grid admitted c rate volume dt old stages forces pressures -
        pressureWork grid admitted c volume dt stages pressures = 0 := by
  have first := stage_account grid admitted c rate volume dt old stages forces pressures 0
  have last := stage_account grid admitted c rate volume dt old stages forces pressures 1
  have time := time_pairing grid volume old stages
  simp only [viscousLoss, divergenceWork, externalWork, residualWork, pressureWork, weighted] at time ⊢
  linear_combination 3 / 4 * first + 1 / 4 * last - time

theorem temporalLoss_nonnegative (volume : ℝ) (nonnegative : 0 ≤ volume)
    (old : Faces grid → ℝ) (stages : Stages grid) : 0 ≤ temporalLoss grid volume old stages :=
  mul_nonneg (div_nonneg nonnegative (by norm_num)) (sum_nonneg (fun _ _ => sq_nonneg _))

theorem viscousLoss_nonnegative (rate : Axis3 → ℝ≥0) (volume dt : ℝ)
    (volume_nonnegative : 0 ≤ volume) (dt_nonnegative : 0 ≤ dt) (stages : Stages grid) :
    0 ≤ viscousLoss grid admitted rate volume dt stages := by
  exact add_nonneg
    (mul_nonneg (by norm_num) (CenteredMomentumTransport.viscousLoss_nonnegative grid admitted rate
      volume dt volume_nonnegative dt_nonnegative (stages 0)))
    (mul_nonneg (by norm_num) (CenteredMomentumTransport.viscousLoss_nonnegative grid admitted rate
      volume dt volume_nonnegative dt_nonnegative (stages 1)))

theorem solved_unforced_account (c rate : Axis3 → ℝ≥0) (volume dt : ℝ)
    (old : Faces grid → ℝ) (stages : Stages grid) (pressures : Pressures grid)
    (closed : ∀ stage cell, divergence grid admitted c (stages stage) cell = 0)
    (solved : ∀ stage, scaledResidual grid admitted c rate dt old stages 0 pressures stage = 0) :
    energy grid volume (stages 1) + temporalLoss grid volume old stages +
        viscousLoss grid admitted rate volume dt stages = energy grid volume old := by
  have identity := radau_account grid admitted c rate volume dt old stages 0 pressures
  simp only [divergenceWork, pressureWork, CenteredMomentumTransport.divergenceWork_zero grid admitted c
    volume dt _ (closed _), CenteredMomentumTransport.pressureWork_zero grid admitted c
    volume dt _ _ (closed _), externalWork, CenteredMomentumTransport.externalWork,
    residualWork, solved, Pi.zero_apply, mul_zero, sum_const_zero, weighted, add_zero, sub_zero] at identity
  linarith

theorem unforced_decay (c rate : Axis3 → ℝ≥0) (volume dt : ℝ)
    (volume_nonnegative : 0 ≤ volume) (positive : 0 < dt)
    (old : Faces grid → ℝ) (stages : Stages grid) (pressures : Pressures grid)
    (closed : ∀ stage cell, divergence grid admitted c (stages stage) cell = 0)
    (solved : ∀ stage, scaledResidual grid admitted c rate dt old stages 0 pressures stage = 0) :
    energy grid volume (stages 1) ≤ energy grid volume old := by
  have identity := solved_unforced_account grid admitted c rate volume dt old stages pressures closed solved
  have time := temporalLoss_nonnegative grid volume volume_nonnegative old stages
  have physical := viscousLoss_nonnegative grid admitted rate volume dt volume_nonnegative positive.le stages
  linarith

/-- Divergence linearity is proved for the actual existing incidence model. -/
theorem divergence_combination (c : Axis3 → ℝ≥0) (a b d : ℝ) (u v w : Faces grid → ℝ) :
    divergence grid admitted c (fun face => a * u face + b * v face + d * w face) =
      fun cell => a * divergence grid admitted c u cell + b * divergence grid admitted c v cell +
        d * divergence grid admitted c w cell := by
  funext cell
  simp only [divergence, Semantics.CartesianProjection.Model.divergence, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro face _
  split_ifs <;> ring

theorem derivative_divergence_zero (c : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (stages : Stages grid) (old_closed : ∀ cell, divergence grid admitted c old cell = 0)
    (closed : ∀ stage cell, divergence grid admitted c (stages stage) cell = 0) (stage : Fin 2) :
    divergence grid admitted c (derivative grid dt old stages stage) = 0 := by
  have represented : derivative grid dt old stages stage =
      fun face => (if stage = 0 then 3 / (2 * dt) else -9 / (2 * dt)) * stages 0 face +
        (if stage = 0 then 1 / (2 * dt) else 5 / (2 * dt)) * stages 1 face +
        (if stage = 0 then -4 / (2 * dt) else 4 / (2 * dt)) * old face := by
    funext face
    simp only [derivative, numerator]
    split_ifs <;> ring
  rw [represented, divergence_combination]
  funext cell
  simp only [old_closed, closed, mul_zero, add_zero, Pi.zero_apply]

/-- Pressure compatibility retains both the stage residual and the divergence
of the reconstructed derivative for inexact stages. -/
theorem pressure_compatibility_inexact (c rate : Axis3 → ℝ≥0) (dt : ℝ)
    (old : Faces grid → ℝ) (stages forces : Stages grid) (pressures : Pressures grid)
    (stage : Fin 2) (cell : Cells grid) :
    divergence grid admitted c ((FaceTable.model grid admitted c).gradient (pressures stage)) cell =
      divergence grid admitted c (fun face => forces stage face -
        CenteredMomentumTransport.transport grid admitted c (stages stage) face +
        (Viscosity.model grid admitted rate).rhs (stages stage) face +
        residual grid admitted c rate dt old stages forces pressures stage face) cell -
      divergence grid admitted c (derivative grid dt old stages stage) cell := by
  have equation : (fun face => forces stage face -
      CenteredMomentumTransport.transport grid admitted c (stages stage) face +
      (Viscosity.model grid admitted rate).rhs (stages stage) face +
      residual grid admitted c rate dt old stages forces pressures stage face) =
      fun face => 1 * (FaceTable.model grid admitted c).gradient (pressures stage) face +
        1 * derivative grid dt old stages stage face + 0 * old face := by
    funext face
    simp only [residual]
    ring
  rw [equation, divergence_combination]
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel_right]

/-- The endpoint pressure carries divergence from both stages and the original
source, with the inverse-tableau coefficients of the second stage. -/
theorem endpoint_derivative_divergence (c : Axis3 → ℝ≥0) (dt : ℝ)
    (old : Faces grid → ℝ) (stages : Stages grid) (cell : Cells grid) :
    divergence grid admitted c (derivative grid dt old stages 1) cell =
      (-9 * divergence grid admitted c (stages 0) cell +
        5 * divergence grid admitted c (stages 1) cell +
        4 * divergence grid admitted c old cell) / (2 * dt) := by
  have represented : derivative grid dt old stages 1 = fun face =>
      (-9 / (2 * dt)) * stages 0 face + (5 / (2 * dt)) * stages 1 face +
      (4 / (2 * dt)) * old face := by
    funext face
    simp only [derivative, numerator, Fin.isValue, one_ne_zero, if_false]
    ring
  rw [represented, divergence_combination]
  ring

/-- Absolute divergence allowances for the two stages and source can be
charged directly to the endpoint pressure equation. -/
theorem endpoint_derivative_divergence_bound (c : Axis3 → ℝ≥0) {dt : ℝ} (step : 0 < dt)
    (old : Faces grid → ℝ) (stages : Stages grid) (cell : Cells grid)
    {d₀ d₁ d₂ : ℝ}
    (source : |divergence grid admitted c old cell| ≤ d₀)
    (oneThird : |divergence grid admitted c (stages 0) cell| ≤ d₁)
    (endpoint : |divergence grid admitted c (stages 1) cell| ≤ d₂) :
    |divergence grid admitted c (derivative grid dt old stages 1) cell| ≤
      (9 * d₁ + 5 * d₂ + 4 * d₀) / (2 * dt) := by
  rw [endpoint_derivative_divergence grid admitted c dt old stages cell,
    abs_div, abs_of_pos (mul_pos (by norm_num) step)]
  apply (div_le_div_iff_of_pos_right (mul_pos (by norm_num) step)).2
  obtain ⟨oldLo, oldHi⟩ := abs_le.mp source
  obtain ⟨firstLo, firstHi⟩ := abs_le.mp oneThird
  obtain ⟨endLo, endHi⟩ := abs_le.mp endpoint
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Solenoidal source and stage velocities remove the derivative contribution. -/
theorem pressure_compatibility (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (stages forces : Stages grid) (pressures : Pressures grid)
    (old_closed : ∀ cell, divergence grid admitted c old cell = 0)
    (closed : ∀ stage cell, divergence grid admitted c (stages stage) cell = 0) (stage : Fin 2) :
    divergence grid admitted c ((FaceTable.model grid admitted c).gradient (pressures stage)) =
      divergence grid admitted c (fun face => forces stage face -
        CenteredMomentumTransport.transport grid admitted c (stages stage) face +
        (Viscosity.model grid admitted rate).rhs (stages stage) face +
        residual grid admitted c rate dt old stages forces pressures stage face) := by
  funext cell
  rw [pressure_compatibility_inexact grid admitted c rate dt old stages forces pressures,
    derivative_divergence_zero grid admitted c dt old stages old_closed closed]
  simp only [Pi.zero_apply, sub_zero]

theorem solved_pressure_compatibility (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (stages forces : Stages grid) (pressures : Pressures grid)
    (old_closed : ∀ cell, divergence grid admitted c old cell = 0)
    (closed : ∀ stage cell, divergence grid admitted c (stages stage) cell = 0)
    (solved : ∀ stage, residual grid admitted c rate dt old stages forces pressures stage = 0) :
    divergence grid admitted c ((FaceTable.model grid admitted c).gradient (pressures 1)) =
      divergence grid admitted c (fun face => forces 1 face -
        CenteredMomentumTransport.transport grid admitted c (stages 1) face +
        (Viscosity.model grid admitted rate).rhs (stages 1) face) := by
  simpa only [solved, Pi.zero_apply, add_zero] using
    pressure_compatibility grid admitted c rate dt old stages forces pressures old_closed closed 1

end
end Navier.Grid3.RadauMomentumTransport
