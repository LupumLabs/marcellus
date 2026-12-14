import Navier.Semantics.TransientStokes

/-! Two-stage Radau work on finite compatible velocity/pressure models.
This isolates the time algebra from spatial topology. Concrete channel source
tables are supplied by the channel integration, rather than a periodic layout. -/

namespace Navier.Channel3.RadauWork

open Finset Navier.Semantics

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {cells faces links walls : ℕ}

abbrev Stages (faces : ℕ) := Fin 2 → Fin faces → ℝ
abbrev Pressures (cells : ℕ) := Fin 2 → Fin cells → ℝ

def weighted (quantity : Fin 2 → ℝ) : ℝ := 3 / 4 * quantity 0 + 1 / 4 * quantity 1

def numerator (old : Fin faces → ℝ) (stages : Stages faces) (stage : Fin 2) : Fin faces → ℝ :=
  fun face => if stage = 0 then 3 * stages 0 face + stages 1 face - 4 * old face
    else -9 * stages 0 face + 5 * stages 1 face + 4 * old face

def derivative (dt : ℝ) (old : Fin faces → ℝ) (stages : Stages faces) (stage : Fin 2) : Fin faces → ℝ :=
  fun face => numerator old stages stage face / (2 * dt)

def residual (m : ChannelViscosity.Model faces links walls) (p : CartesianProjection.Model cells faces)
    (dt : ℝ) (old : Fin faces → ℝ) (stages forces : Stages faces)
    (pressures : Pressures cells) (stage : Fin 2) : Fin faces → ℝ :=
  fun face => derivative dt old stages stage face - m.rhs (stages stage) face +
    p.gradient (pressures stage) face - forces stage face

def scaledResidual (m : ChannelViscosity.Model faces links walls) (p : CartesianProjection.Model cells faces)
    (dt : ℝ) (old : Fin faces → ℝ) (stages forces : Stages faces)
    (pressures : Pressures cells) (stage : Fin 2) : Fin faces → ℝ :=
  fun face => numerator old stages stage face + 2 * dt *
    (-m.rhs (stages stage) face + p.gradient (pressures stage) face - forces stage face)

theorem scaledResidual_eq (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (dt : ℝ) (nonzero : dt ≠ 0)
    (old : Fin faces → ℝ) (stages forces : Stages faces) (pressures : Pressures cells) (stage : Fin 2) :
    scaledResidual m p dt old stages forces pressures stage =
      fun face => 2 * dt * residual m p dt old stages forces pressures stage face := by
  funext face
  simp only [scaledResidual, residual, derivative]
  field_simp
  ring

theorem stage_reconstruction (dt : ℝ) (nonzero : dt ≠ 0) (old : Fin faces → ℝ)
    (stages : Stages faces) (face : Fin faces) :
    old face + dt * (5 / 12 * derivative dt old stages 0 face -
        1 / 12 * derivative dt old stages 1 face) = stages 0 face ∧
      old face + dt * (3 / 4 * derivative dt old stages 0 face +
        1 / 4 * derivative dt old stages 1 face) = stages 1 face := by
  simp only [derivative, numerator, Fin.isValue, reduceIte, one_ne_zero]
  constructor <;> field_simp <;> ring

def energy (volume : ℝ) (u : Fin faces → ℝ) : ℝ := volume / 2 * ∑ face, u face ^ 2

def temporalLoss (volume : ℝ) (old : Fin faces → ℝ) (stages : Stages faces) : ℝ :=
  volume / 8 * ∑ face, (3 * stages 0 face - stages 1 face - 2 * old face) ^ 2

theorem temporalLoss_derivatives (volume dt : ℝ) (nonzero : dt ≠ 0)
    (old : Fin faces → ℝ) (stages : Stages faces) :
    temporalLoss volume old stages = volume * dt ^ 2 / 32 * ∑ face,
      (derivative dt old stages 0 face - derivative dt old stages 1 face) ^ 2 := by
  simp only [temporalLoss, mul_sum]
  apply sum_congr rfl
  intro face _
  simp only [derivative, numerator, Fin.isValue, reduceIte, one_ne_zero]
  field_simp
  ring

theorem time_pairing (volume : ℝ) (old : Fin faces → ℝ) (stages : Stages faces) :
    volume / 2 * weighted (fun stage => ∑ face, stages stage face * numerator old stages stage face) =
      energy volume (stages 1) - energy volume old + temporalLoss volume old stages := by
  simp only [weighted, numerator, Fin.isValue, reduceIte, one_ne_zero, energy, temporalLoss,
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro face _
  ring

def viscousLoss (m : ChannelViscosity.Model faces links walls) (volume dt : ℝ) (stages : Stages faces) : ℝ :=
  volume * dt * weighted (fun stage => m.dissipation (stages stage))

def interiorLoss (m : ChannelViscosity.Model faces links walls) (volume dt : ℝ) (stages : Stages faces) : ℝ :=
  volume * dt * weighted (fun stage => m.interiorDissipation (stages stage))

def wallLoss (m : ChannelViscosity.Model faces links walls) (volume dt : ℝ) (stages : Stages faces) : ℝ :=
  volume * dt * weighted (fun stage => m.wallDissipation (stages stage))

theorem loss_split (m : ChannelViscosity.Model faces links walls) (volume dt : ℝ) (stages : Stages faces) :
    viscousLoss m volume dt stages = interiorLoss m volume dt stages + wallLoss m volume dt stages := by
  simp only [viscousLoss, interiorLoss, wallLoss, weighted, ChannelViscosity.Model.dissipation]
  ring

def externalWork (volume dt : ℝ) (stages forces : Stages faces) : ℝ :=
  volume * dt * weighted (fun stage => ∑ face, stages stage face * forces stage face)

def residualWork (m : ChannelViscosity.Model faces links walls) (p : CartesianProjection.Model cells faces)
    (volume dt : ℝ) (old : Fin faces → ℝ) (stages forces : Stages faces) (pressures : Pressures cells) : ℝ :=
  volume / 2 * weighted (fun stage => ∑ face, stages stage face *
    scaledResidual m p dt old stages forces pressures stage face)

def pressureWork (p : CartesianProjection.Model cells faces) (volume dt : ℝ)
    (stages : Stages faces) (pressures : Pressures cells) : ℝ :=
  volume * dt * weighted (fun stage => ∑ cell, pressures stage cell * p.divergence (stages stage) cell)

theorem stage_account (m : ChannelViscosity.Model faces links walls) (p : CartesianProjection.Model cells faces)
    (volume dt : ℝ) (old : Fin faces → ℝ) (stages forces : Stages faces)
    (pressures : Pressures cells) (stage : Fin 2) :
    volume / 2 * (∑ face, stages stage face * numerator old stages stage face) +
        volume * dt * m.dissipation (stages stage) -
        volume * dt * (∑ face, stages stage face * forces stage face) -
        volume / 2 * (∑ face, stages stage face * scaledResidual m p dt old stages forces pressures stage face) -
        volume * dt * (∑ cell, pressures stage cell * p.divergence (stages stage) cell) = 0 := by
  have viscosity := m.work (stages stage)
  have pressure := p.pairing (pressures stage) (stages stage)
  have grad : (∑ face, stages stage face * p.gradient (pressures stage) face) =
      -(∑ cell, pressures stage cell * p.divergence (stages stage) cell) := by
    have reversed := congrArg Neg.neg pressure
    simpa only [neg_neg, mul_comm] using reversed.symm
  have expanded : (∑ face, stages stage face * scaledResidual m p dt old stages forces pressures stage face) =
      (∑ face, stages stage face * numerator old stages stage face) + 2 * dt *
        (-(∑ face, stages stage face * m.rhs (stages stage) face) +
          (∑ face, stages stage face * p.gradient (pressures stage) face) -
          (∑ face, stages stage face * forces stage face)) := by
    calc
      _ = ∑ face, (stages stage face * numerator old stages stage face + 2 * dt *
          (-stages stage face * m.rhs (stages stage) face +
            stages stage face * p.gradient (pressures stage) face - stages stage face * forces stage face)) := by
        apply sum_congr rfl
        intro face _
        simp only [scaledResidual]
        ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, mul_sum, mul_add, mul_sub, mul_neg, neg_mul]
  rw [expanded, viscosity, grad]
  ring

/-- All candidates retain their actual original-source residual and continuity
work. Neither a solve nor a zero-divergence premise supplies this identity. -/
theorem radau_account (m : ChannelViscosity.Model faces links walls) (p : CartesianProjection.Model cells faces)
    (volume dt : ℝ) (old : Fin faces → ℝ) (stages forces : Stages faces) (pressures : Pressures cells) :
    energy volume (stages 1) - energy volume old + temporalLoss volume old stages +
        viscousLoss m volume dt stages - externalWork volume dt stages forces -
        residualWork m p volume dt old stages forces pressures - pressureWork p volume dt stages pressures = 0 := by
  have first := stage_account m p volume dt old stages forces pressures 0
  have last := stage_account m p volume dt old stages forces pressures 1
  have time := time_pairing volume old stages
  simp only [viscousLoss, externalWork, residualWork, pressureWork, weighted] at time ⊢
  linear_combination 3 / 4 * first + 1 / 4 * last - time

theorem temporalLoss_nonnegative (volume : ℝ) (nonnegative : 0 ≤ volume)
    (old : Fin faces → ℝ) (stages : Stages faces) : 0 ≤ temporalLoss volume old stages :=
  mul_nonneg (div_nonneg nonnegative (by norm_num)) (sum_nonneg (fun _ _ => sq_nonneg _))

theorem viscousLoss_nonnegative (m : ChannelViscosity.Model faces links walls) (volume dt : ℝ)
    (volume_nonnegative : 0 ≤ volume) (dt_nonnegative : 0 ≤ dt) (stages : Stages faces) :
    0 ≤ viscousLoss m volume dt stages := by
  exact mul_nonneg (mul_nonneg volume_nonnegative dt_nonnegative)
    (add_nonneg (mul_nonneg (by norm_num) (m.dissipation_nonnegative (stages 0)))
      (mul_nonneg (by norm_num) (m.dissipation_nonnegative (stages 1))))

theorem solved_unforced_account (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (volume dt : ℝ) (old : Fin faces → ℝ)
    (stages : Stages faces) (pressures : Pressures cells)
    (closed : ∀ stage, p.divergence (stages stage) = 0)
    (solved : ∀ stage, scaledResidual m p dt old stages 0 pressures stage = 0) :
    energy volume (stages 1) + temporalLoss volume old stages + viscousLoss m volume dt stages = energy volume old := by
  have account := radau_account m p volume dt old stages 0 pressures
  simp only [externalWork, pressureWork, residualWork, closed, solved, Pi.zero_apply,
    mul_zero, sum_const_zero, weighted, add_zero, sub_zero] at account
  linarith

theorem unforced_decay (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (volume dt : ℝ)
    (volume_nonnegative : 0 ≤ volume) (dt_nonnegative : 0 ≤ dt) (old : Fin faces → ℝ)
    (stages : Stages faces) (pressures : Pressures cells)
    (closed : ∀ stage, p.divergence (stages stage) = 0)
    (solved : ∀ stage, scaledResidual m p dt old stages 0 pressures stage = 0) :
    energy volume (stages 1) ≤ energy volume old := by
  have account := solved_unforced_account m p volume dt old stages pressures closed solved
  have time := temporalLoss_nonnegative volume volume_nonnegative old stages
  have physical := viscousLoss_nonnegative m volume dt volume_nonnegative dt_nonnegative stages
  linarith

end
end Navier.Channel3.RadauWork
