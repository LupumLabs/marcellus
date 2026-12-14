import Navier.FreeSurfaceResponseSource.Meaning
import Navier.FreeSurfaceResponseSource.Basis

/-! Original-owner row meaning and arbitrary-candidate finite-model accounts.
Every active row is obtained from the actual prepared capture call. The
kinematic row remains unweighted in its denotation and is restoring-weighted
in work. These identities supply neither an evaluated residual bound nor a
whole-time kinematic certificate or a continuum accuracy privilege. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceResponseSource.API

open NavierFreeSurfaceResponseSource
open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open Navier.FreeSurfaceResponse.Reconstruction
open Capture Meaning
open scoped BigOperators

noncomputable section

def equation (row : Fin 17) : Equation :=
  if hp : row.val < 8 then .Poloidal (finiteWord ⟨row.val, hp⟩ (by decide))
  else if ht : row.val < 16 then .Transverse (finiteWord (⟨row.val-8, by omega⟩ : Fin 8) (by decide))
  else .Kinematic

def ActiveRow (self : Receipt) (row : Fin 17) : Prop :=
  if row.val < 8 then row.val < np self
  else if row.val < 16 then row.val-8 < nt self
  else True

theorem equation_valid (self : Receipt) (row : Fin 17) (active : ActiveRow self row) :
    validEquation self (equation row) := by
  unfold equation
  split_ifs with hp ht
  · simpa [validEquation, ActiveRow, np, hp] using active
  · simpa [validEquation, ActiveRow, nt, hp, ht] using active
  · trivial

def rowWords (self : Receipt) (mode : Fin 3) (stage phase : Fin 2) (row : Fin 17) : RowWords :=
  captured self mode phase (finiteWord stage (by decide)) (equation row)

theorem all_active_calls (self : free_surface.response.Prepared) (mode : Fin 3)
    (stage phase : Fin 2) (row : Fin 17) (activeStage : stage.val < stageCount self.receipt.method)
    (activeRow : ActiveRow self.receipt row) :
    free_surface.response.words.Prepared.capture self (finiteWord mode (by decide))
      (finiteWord phase (by decide)) (finiteWord stage (by decide)) (equation row) =
      ok (some (rowWords self.receipt mode stage phase row)) := by
  exact prepared_call self mode phase (finiteWord stage (by decide)) (equation row)
    activeStage (equation_valid self.receipt row activeRow)

/-- Metadata used by the owner-context denotation is the metadata of the actual
returned packet. This is not a validator for independently supplied packets. -/
theorem actual_metadata (self : free_surface.response.Prepared) (mode : Fin 3)
    (stage phase : Fin 2) (row : Fin 17) (words : RowWords)
    (activeStage : stage.val < stageCount self.receipt.method) (activeRow : ActiveRow self.receipt row)
    (actual : free_surface.response.words.Prepared.capture self (finiteWord mode (by decide))
      (finiteWord phase (by decide)) (finiteWord stage (by decide)) (equation row) = ok (some words)) :
    words.«parameters» = self.receipt.operator.«parameters».bits ∧
    words.integer_wave = arrayAt free_surface.response.WAVES mode ∧
    words.order = Array.make 2#usize [self.receipt.operator.order.poloidal, self.receipt.operator.order.transverse] ∧
    words.temporal = descriptor self.receipt.method ∧ words.equation = equation row ∧
    words.phase = finiteWord phase (by decide) ∧ words.stage = finiteWord stage (by decide) ∧
    words.start = self.receipt.start.bits ∧ words.duration = self.receipt.duration.bits ∧
    words.stage_times = Array.make 2#usize [(arrayAt self.receipt.stage_times ⟨0, by decide⟩).bits,
      (arrayAt self.receipt.stage_times ⟨1, by decide⟩).bits] := by
  rw [all_active_calls self mode stage phase row activeStage activeRow] at actual
  injection actual with same
  injection same with sameWords
  subst words
  repeat' constructor

theorem raw_kinematic (self : Receipt) (domain : Domain self) (mode : Fin 3)
    (stage phase : Fin 2) (words : RowWords) :
    rowResidual self domain mode stage phase 16 words =
      Navier.FreeSurfaceResponse.kinematicResidual (parameters self domain).semanticPoint (frequency mode)
        (formVelocity (parameters self domain).semanticPoint (frequency mode)
          (value (parameters self domain) (frequency mode) (np self) (nt self) (Data.stage words phase stage)))
        (formPhysicalHeight (parameters self domain).semanticPoint (frequency mode)
          (value (parameters self domain) (frequency mode) (np self) (nt self) (packetRate self words stage phase))) phase := by
  simp [rowResidual, physicalRow]

theorem actual_row (self : free_surface.response.Prepared) (domain : Domain self.receipt)
    (mode : Fin 3) (stage phase : Fin 2) (row : Fin 17) (words : RowWords)
    (activeStage : stage.val < stageCount self.receipt.method) (activeRow : ActiveRow self.receipt row)
    (actual : free_surface.response.words.Prepared.capture self (finiteWord mode (by decide))
      (finiteWord phase (by decide)) (finiteWord stage (by decide)) (equation row) = ok (some words)) :
    rowScale (parameters self.receipt domain) (frequency mode) row *
        rowResidual self.receipt domain mode stage phase row words =
      Navier.FreeSurfaceResponse.fullResidual (parameters self.receipt domain).semanticPoint (frequency mode)
        (stateInclusion (parameters self.receipt domain).semanticPoint (frequency mode)
          (value (parameters self.receipt domain) (frequency mode) (np self.receipt) (nt self.receipt)
            (Temporal.rate self.receipt.method (duration self.receipt) (old self.receipt mode) (stages self.receipt mode) stage)))
        (value (parameters self.receipt domain) (frequency mode) (np self.receipt) (nt self.receipt) (stages self.receipt mode stage))
        (load self.receipt domain mode stage) (basisForm (parameters self.receipt domain) (frequency mode) row phase) := by
  rw [all_active_calls self mode stage phase row activeStage activeRow] at actual
  injection actual with same
  injection same with sameWords
  subst words
  exact captured_row_meaning self.receipt domain mode stage phase row
    (finiteWord stage (by decide)) (equation row) activeStage

def rowWork (self : Receipt) (domain : Domain self) (mode : Fin 3) (stage : Fin 2) : ℝ :=
  ∑ row : Fin 17, ∑ phase : Fin 2,
    active (np self) (nt self) row * stages self mode stage row phase *
      (rowScale (parameters self domain) (frequency mode) row *
        rowResidual self domain mode stage phase row (rowWords self mode stage phase row))

theorem rowWork_meaning (self : Receipt) (domain : Domain self) (mode : Fin 3) (stage : Fin 2)
    (activeStage : stage.val < stageCount self.method) :
    rowWork self domain mode stage =
      Navier.FreeSurfaceResponse.Reconstruction.rowWork
        (parameters self domain) (frequency mode) (np self) (nt self) (stages self mode stage)
        (Navier.FreeSurfaceResponse.fullResidual (parameters self domain).semanticPoint (frequency mode)
          (stateInclusion (parameters self domain).semanticPoint (frequency mode)
            (value (parameters self domain) (frequency mode) (np self) (nt self)
              (Temporal.rate self.method (duration self) (old self mode) (stages self mode) stage)))
          (value (parameters self domain) (frequency mode) (np self) (nt self) (stages self mode stage))
          (load self domain mode stage)) := by
  unfold rowWork Navier.FreeSurfaceResponse.Reconstruction.rowWork
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro phase _
  rw [show rowWords self mode stage phase row =
    captured self mode phase (finiteWord stage (by decide)) (equation row) from rfl]
  rw [captured_row_meaning self domain mode stage phase row (finiteWord stage (by decide)) (equation row) activeStage]

def form (self : Receipt) (domain : Domain self) (mode : Fin 3) (coefficients : Coefficients) :
    W (parameters self domain).semanticPoint (frequency mode) :=
  value (parameters self domain) (frequency mode) (np self) (nt self) coefficients

def energyState (self : Receipt) (domain : Domain self) (mode : Fin 3) (coefficients : Coefficients) :
    X (parameters self domain).semanticPoint (frequency mode) :=
  stateInclusion (parameters self domain).semanticPoint (frequency mode) (form self domain mode coefficients)

theorem euler_account (self : Receipt) (domain : Domain self) (mode : Fin 3)
    (methodEq : self.method = .BackwardEuler) :
    Navier.FreeSurfaceResponse.Temporal.energy (energyState self domain mode (stages self mode 0)) -
        Navier.FreeSurfaceResponse.Temporal.energy (energyState self domain mode (old self mode)) +
      ‖energyState self domain mode (stages self mode 0)-energyState self domain mode (old self mode)‖^2/2 +
      duration self * ‖formVelocity (parameters self domain).semanticPoint (frequency mode)
        (form self domain mode (stages self mode 0))‖^2 =
      duration self * load self domain mode 0
        (formVelocity (parameters self domain).semanticPoint (frequency mode) (form self domain mode (stages self mode 0))) +
      duration self * rowWork self domain mode 0 := by
  rw [rowWork_meaning self domain mode 0 (by simp [stageCount, methodEq])]
  simp only [Temporal.rate, methodEq, euler_rate_reconstruction]
  exact Navier.FreeSurfaceResponse.Reconstruction.euler_account
    (parameters self domain) (frequency mode) (np self) (nt self) (duration self)
    (duration_positive self domain).ne' (old self mode) (stages self mode 0) (load self domain mode 0)

theorem radau_account (self : Receipt) (domain : Domain self) (mode : Fin 3)
    (methodEq : self.method = .RadauIIA) :
    Navier.FreeSurfaceResponse.Temporal.energy (energyState self domain mode (stages self mode 1)) -
        Navier.FreeSurfaceResponse.Temporal.energy (energyState self domain mode (old self mode)) +
      Navier.FreeSurfaceResponse.Temporal.radauLoss (energyState self domain mode (old self mode))
        (fun stage => energyState self domain mode (stages self mode stage)) +
      duration self * Navier.FreeSurfaceResponse.Temporal.weighted (fun stage =>
        ‖formVelocity (parameters self domain).semanticPoint (frequency mode) (form self domain mode (stages self mode stage))‖^2) =
      duration self * Navier.FreeSurfaceResponse.Temporal.weighted (fun stage =>
        load self domain mode stage (formVelocity (parameters self domain).semanticPoint (frequency mode)
          (form self domain mode (stages self mode stage)))) +
      duration self * Navier.FreeSurfaceResponse.Temporal.weighted (fun stage => rowWork self domain mode stage) := by
  have activeStage (stage : Fin 2) : stage.val < stageCount self.method := by
    simpa only [stageCount, methodEq] using stage.isLt
  simp_rw [rowWork_meaning self domain mode _ (activeStage _)]
  simp only [Temporal.rate, methodEq, radau_rate_reconstruction]
  exact Navier.FreeSurfaceResponse.Reconstruction.radau_account
    (parameters self domain) (frequency mode) (np self) (nt self) (duration self)
    (duration_positive self domain).ne' (old self mode) (stages self mode) (load self domain mode)

end
end Navier.FreeSurfaceResponseSource.API
