import Navier.FreeSurfaceResponseSource.Data
import Navier.FreeSurfaceResponseSource.Temporal

/-! A captured original-word row denotes a physical finite-model test.
Admission below is explicit: capture copies words and does not independently
validate all proposal words, order, or clock data. The bitcast correspondence
is external. No floating solve, exact-zero row, norm enclosure or continuum
accuracy follows from this row meaning. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceResponseSource.Meaning

open NavierFreeSurfaceResponseSource
open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open Navier.FreeSurfaceResponse (wordValue PositiveWord ParameterWords Parameters)
open Navier.FreeSurfaceResponse.Reconstruction
open Capture
open scoped BigOperators

noncomputable section

abbrev Receipt := free_surface.response.Receipt
abbrev RowWords := free_surface.response.words.RowWords
abbrev Equation := free_surface.response.words.Equation

def FiniteWord (value : F64) : Prop :=
  ∃ units, BinaryEncoding.decode .binary64 (value.bits.val % 2^63) = some units

def FiniteMode (values : free_surface.response.ModeCoefficients) : Prop :=
  (∀ i : Fin 8, ∀ phase : Fin 2,
    FiniteWord (arrayAt (arrayAt values.poloidal i) phase) ∧
      FiniteWord (arrayAt (arrayAt values.transverse i) phase)) ∧
  ∀ phase : Fin 2, FiniteWord (arrayAt values.height phase)

def FiniteLoad (load : free_surface.response.Traction) : Prop :=
  (∀ phase : Fin 2, FiniteWord (arrayAt load.normal phase)) ∧
    ∀ j phase : Fin 2, FiniteWord (arrayAt (arrayAt load.shear j) phase)

/-- Physical data admission is not a residual tolerance or an accuracy grant.
The parameter field has a producer in Admission.successful; the other fields
state the remaining native admission/clock premises of this source slice. -/
structure Domain (self : Receipt) : Prop where
  parameters : Admission.AdmittedPrefix self.operator.«parameters».bits 6
  poloidal_lower : 2 ≤ self.operator.order.poloidal.val
  poloidal_upper : self.operator.order.poloidal.val ≤ 8
  transverse_lower : 1 ≤ self.operator.order.transverse.val
  transverse_upper : self.operator.order.transverse.val ≤ 8
  duration : PositiveWord self.duration.bits.val
  source : ∀ mode : Fin 3, FiniteMode (arrayAt self.source mode)
  stages : ∀ stage : Fin 2, ∀ mode : Fin 3, FiniteMode (arrayAt (arrayAt self.stages stage) mode)
  firstLoad : ∀ mode : Fin 3, FiniteLoad (arrayAt self.start_load mode)
  lastLoad : ∀ mode : Fin 3, FiniteLoad (arrayAt self.end_load mode)
  start : FiniteWord self.start
  stageClocks : ∀ stage : Fin 2, FiniteWord (arrayAt self.stage_times stage)

def parameters (self : Receipt) (domain : Domain self) : Parameters :=
  (Admission.originalWords self.operator.«parameters».bits (Domain.parameters (self := self) domain)).parameters

def frequency (mode : Fin 3) : Frequency := Navier.FreeSurfaceResponse.responseBand.frequency mode
def duration (self : Receipt) : ℝ := wordValue self.duration.bits.val
def np (self : Receipt) : ℕ := self.operator.order.poloidal.val
def nt (self : Receipt) : ℕ := self.operator.order.transverse.val
def old (self : Receipt) (mode : Fin 3) : Coefficients := Data.originalCoefficients (arrayAt self.source mode)
def stages (self : Receipt) (mode : Fin 3) (stage : Fin 2) : Coefficients :=
  Data.originalCoefficients (arrayAt (arrayAt self.stages stage) mode)

def load (self : Receipt) (domain : Domain self) (mode : Fin 3) (stage : Fin 2) :
    StrongDual ℝ (V (parameters self domain).semanticPoint (frequency mode)) :=
  Navier.FreeSurfaceResponse.OriginalLoad.physical (parameters self domain) (frequency mode)
    (Navier.FreeSurfaceResponse.OriginalLoad.affine
      (Data.originalLoad (arrayAt self.start_load mode)) (Data.originalLoad (arrayAt self.end_load mode))
      (Temporal.node self.method stage))

def packetLoad (self : Receipt) (domain : Domain self) (mode : Fin 3) (stage : Fin 2) (words : RowWords) :
    StrongDual ℝ (V (parameters self domain).semanticPoint (frequency mode)) :=
  Navier.FreeSurfaceResponse.OriginalLoad.physical (parameters self domain) (frequency mode)
    (Navier.FreeSurfaceResponse.OriginalLoad.affine
      (Data.capturedLoad words 0) (Data.capturedLoad words 1) (Temporal.node self.method stage))

def packetRate (self : Receipt) (words : RowWords) (stage phase : Fin 2) : Coefficients :=
  Temporal.rate self.method (wordValue words.duration.val) (Data.old words phase)
    (fun j => Data.stage words phase j) stage

def rowResidual (self : Receipt) (domain : Domain self) (mode : Fin 3) (stage phase : Fin 2)
    (row : Fin 17) (words : RowWords) : ℝ :=
  let p := parameters self domain
  let k := frequency mode
  let rateForm := value p k (np self) (nt self) (packetRate self words stage phase)
  let candidate := value p k (np self) (nt self) (Data.stage words phase stage)
  physicalRow p k (formVelocity p.semanticPoint k rateForm) (formVelocity p.semanticPoint k candidate)
    (formPhysicalHeight p.semanticPoint k rateForm) (formPhysicalHeight p.semanticPoint k candidate)
    (packetLoad self domain mode stage words) row phase

theorem duration_positive (self : Receipt) (domain : Domain self) : 0 < duration self :=
  Navier.FreeSurfaceResponse.wordValue_positive _ (Domain.duration (self := self) domain)

theorem packet_load_captured (self : Receipt) (domain : Domain self) (mode : Fin 3)
    (stage phase : Fin 2) (index : Usize) (equation : Equation) :
    packetLoad self domain mode stage (captured self mode phase index equation) = load self domain mode stage := by
  simp [packetLoad, load, Data.load_captured]

theorem packet_rate_captured (self : Receipt) (mode : Fin 3) (stage phase : Fin 2)
    (index : Usize) (equation : Equation) :
    packetRate self (captured self mode phase index equation) stage phase =
      phaseCoefficients (Temporal.rate self.method (duration self) (old self mode) (stages self mode) stage) phase := by
  unfold packetRate
  change Temporal.rate self.method (duration self) (Data.old (captured self mode phase index equation) phase)
      (fun j => Data.stage (captured self mode phase index equation) phase j) stage = _
  cases methodEq : self.method with
  | BackwardEuler =>
    have first := Data.stage_captured self mode phase index equation (0 : Fin 2)
      (by simp [methodEq, stageCount])
    simp only [Temporal.rate, Data.old_captured, first, old, stages]
    exact phaseCoefficients_euler _ _ _ _
  | RadauIIA =>
    have allStages : (fun j => Data.stage (captured self mode phase index equation) phase j) =
        fun j => phaseCoefficients (stages self mode j) phase := by
      funext j
      exact Data.stage_captured self mode phase index equation j (by simpa only [methodEq, stageCount] using j.isLt)
    simp only [Temporal.rate, Data.old_captured, allStages, old]
    exact phaseCoefficients_radau _ _ _ _ _

theorem captured_row_meaning (self : Receipt) (domain : Domain self) (mode : Fin 3)
    (stage phase : Fin 2) (row : Fin 17) (index : Usize) (equation : Equation)
    (activeStage : stage.val < stageCount self.method) :
    rowScale (parameters self domain) (frequency mode) row *
        rowResidual self domain mode stage phase row (captured self mode phase index equation) =
      Navier.FreeSurfaceResponse.fullResidual (parameters self domain).semanticPoint (frequency mode)
        (stateInclusion (parameters self domain).semanticPoint (frequency mode)
          (value (parameters self domain) (frequency mode) (np self) (nt self)
            (Temporal.rate self.method (duration self) (old self mode) (stages self mode) stage)))
        (value (parameters self domain) (frequency mode) (np self) (nt self) (stages self mode stage))
        (load self domain mode stage) (basisForm (parameters self domain) (frequency mode) row phase) := by
  unfold rowResidual
  rw [← physicalRow_meaning, ← stateInclusion_encodeForm, encodeForm_decode, encodeForm_decode]
  rw [packet_rate_captured, Data.stage_captured self mode phase index equation stage activeStage,
    packet_load_captured]
  exact row_phase_locality (parameters self domain) (frequency mode) (np self) (nt self)
    (Temporal.rate self.method (duration self) (old self mode) (stages self mode) stage)
    (stages self mode stage) (load self domain mode stage) row phase

end
end Navier.FreeSurfaceResponseSource.Meaning
