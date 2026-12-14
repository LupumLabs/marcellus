import Navier.FreeSurfaceResponseSource.Funs

/-! Complete original-word selection by the actual receipt and prepared owner.
The bit model is a stored-word model; native f64/to_bits correspondence remains
an explicit compiler/runtime boundary, not an axiom of these copying proofs. -/

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceResponseSource.Capture

open NavierFreeSurfaceResponseSource
open free_surface.response free_surface.response.words

local instance : NeZero (2#usize).val := ⟨by decide⟩
local instance : NeZero (3#usize).val := ⟨by decide⟩
local instance : NeZero (8#usize).val := ⟨by decide⟩

def arrayAt {α : Type} {n : Usize} (values : Array α n) (i : Fin n.val) : α :=
  values.val[i.val]'(by simpa only [Array.length_eq] using i.isLt)

def finiteWord {n : ℕ} (i : Fin n) (bounded : n ≤ 8) : Usize :=
  Usize.ofNatCore i.val (by have := i.isLt; scalar_tac)

@[simp] theorem finiteWord_val {n : ℕ} (i : Fin n) (bounded : n ≤ 8) :
    (finiteWord i bounded).val = i.val := rfl

theorem read_array {α : Type} {n : Usize} (values : Array α n)
    (i : Usize) (inside : i.val < n.val) :
    Array.index_usize values i = ok (arrayAt values ⟨i.val, inside⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec values i (by simpa only [Array.length_eq] using inside))
  simpa only [arrayAt, same] using called

def descriptor (method : Method) : TemporalDescriptor :=
  eval_global (words.Method.descriptor method) (by cases method <;> rfl)

theorem descriptor_call (method : Method) : words.Method.descriptor method = ok (descriptor method) := by
  cases method <;> rfl

def stageCount : Method → ℕ | .BackwardEuler => 1 | .RadauIIA => 2

theorem stages_call (method : Method) :
    Method.stages method = ok (match method with | .BackwardEuler => 1#usize | .RadauIIA => 2#usize) := by
  cases method <;> rfl

def phaseBits (values : Array (Array F64 2#usize) 8#usize) (phase : Fin 2) : Array U64 8#usize :=
  Array.make 8#usize [
    (arrayAt (arrayAt values ⟨0, by decide⟩) phase).bits, (arrayAt (arrayAt values ⟨1, by decide⟩) phase).bits,
    (arrayAt (arrayAt values ⟨2, by decide⟩) phase).bits, (arrayAt (arrayAt values ⟨3, by decide⟩) phase).bits,
    (arrayAt (arrayAt values ⟨4, by decide⟩) phase).bits, (arrayAt (arrayAt values ⟨5, by decide⟩) phase).bits,
    (arrayAt (arrayAt values ⟨6, by decide⟩) phase).bits, (arrayAt (arrayAt values ⟨7, by decide⟩) phase).bits]

theorem phase_words_call (values : Array (Array F64 2#usize) 8#usize) (phase : Fin 2) :
    words.phase_words values (finiteWord phase (by decide)) = ok (phaseBits values phase) := by
  simp [words.phase_words, read_array, finiteWord, phase.isLt, core.f64.F64.to_bits,
    phaseBits]

def loadBits (load : Traction) : Array (Array U64 2#usize) 3#usize :=
  Array.make 3#usize [
    Array.make 2#usize [(arrayAt load.normal ⟨0, by decide⟩).bits, (arrayAt load.normal ⟨1, by decide⟩).bits],
    Array.make 2#usize [(arrayAt (arrayAt load.shear ⟨0, by decide⟩) ⟨0, by decide⟩).bits, (arrayAt (arrayAt load.shear ⟨0, by decide⟩) ⟨1, by decide⟩).bits],
    Array.make 2#usize [(arrayAt (arrayAt load.shear ⟨1, by decide⟩) ⟨0, by decide⟩).bits, (arrayAt (arrayAt load.shear ⟨1, by decide⟩) ⟨1, by decide⟩).bits]]

theorem load_words_call (load : Traction) : words.load_words load = ok (loadBits load) := by
  simp [words.load_words, read_array, core.f64.F64.to_bits, loadBits]

def validEquation (self : Receipt) : Equation → Prop
  | .Poloidal row => row.val < self.operator.order.poloidal.val
  | .Transverse row => row.val < self.operator.order.transverse.val
  | .Kinematic => True

/-- No proposal matrix or diagnostic field occurs in the captured authority. -/
def captured (self : Receipt) (mode : Fin 3) (phase : Fin 2) (stage : Usize)
    (equation : Equation) : RowWords :=
  let source := arrayAt self.source mode
  let first := arrayAt (arrayAt self.stages ⟨0, by decide⟩) mode
  let second := arrayAt (arrayAt self.stages ⟨1, by decide⟩) mode
  { «parameters» := self.operator.«parameters».bits,
    integer_wave := arrayAt WAVES mode,
    order := Array.make 2#usize [self.operator.order.poloidal, self.operator.order.transverse],
    temporal := descriptor self.method, equation, phase := finiteWord phase (by decide), stage,
    start := self.start.bits, duration := self.duration.bits,
    stage_times := Array.make 2#usize [(arrayAt self.stage_times ⟨0, by decide⟩).bits, (arrayAt self.stage_times ⟨1, by decide⟩).bits],
    source_poloidal := phaseBits source.poloidal phase,
    source_transverse := phaseBits source.transverse phase,
    source_height := (arrayAt source.height phase).bits,
    stage_poloidal := match self.method with
      | .BackwardEuler => Array.make 2#usize [phaseBits first.poloidal phase, Array.repeat 8#usize 0#u64]
      | .RadauIIA => Array.make 2#usize [phaseBits first.poloidal phase, phaseBits second.poloidal phase],
    stage_transverse := match self.method with
      | .BackwardEuler => Array.make 2#usize [phaseBits first.transverse phase, Array.repeat 8#usize 0#u64]
      | .RadauIIA => Array.make 2#usize [phaseBits first.transverse phase, phaseBits second.transverse phase],
    stage_height := match self.method with
      | .BackwardEuler => Array.make 2#usize [(arrayAt first.height phase).bits, 0#u64]
      | .RadauIIA => Array.make 2#usize [(arrayAt first.height phase).bits, (arrayAt second.height phase).bits],
    original_load := Array.make 2#usize [loadBits (arrayAt self.start_load mode), loadBits (arrayAt self.end_load mode)] }

theorem receipt_call (self : Receipt) (mode : Fin 3) (phase : Fin 2) (stage : Usize)
    (equation : Equation) (activeStage : stage.val < stageCount self.method)
    (activeEquation : validEquation self equation) :
    words.Receipt.capture self (finiteWord mode (by decide)) (finiteWord phase (by decide)) stage equation =
      ok (some (captured self mode phase stage equation)) := by
  have modeBound : ¬ (3 : ℕ) ≤ mode.val := by omega
  have phaseBound : ¬ (2 : ℕ) ≤ phase.val := by omega
  cases equation <;> cases methodEq : self.method
  all_goals simp only [stageCount, methodEq] at activeStage
  all_goals simp only [validEquation] at activeEquation
  all_goals have stageBound := not_le_of_gt activeStage
  all_goals try have equationBound := not_le_of_gt activeEquation
  all_goals simp only [words.Receipt.capture, free_surface.response.MODES, Method.stages,
    methodEq, UScalar.le_equiv, finiteWord_val, bind_tc_ok]
  all_goals try simp only [equationBound, reduceIte]
  all_goals simp [read_array, finiteWord, mode.isLt, phase.isLt, modeBound, phaseBound, stageBound, methodEq,
    words.phase_words, phaseBits, load_words_call, Parameters.impl.bits, descriptor_call,
    core.f64.F64.to_bits, captured]

theorem prepared_call (self : Prepared) (mode : Fin 3) (phase : Fin 2) (stage : Usize)
    (equation : Equation) (activeStage : stage.val < stageCount self.receipt.method)
    (activeEquation : validEquation self.receipt equation) :
    words.Prepared.capture self (finiteWord mode (by decide)) (finiteWord phase (by decide)) stage equation =
      ok (some (captured self.receipt mode phase stage equation)) := by
  exact receipt_call self.receipt mode phase stage equation activeStage activeEquation

end Navier.FreeSurfaceResponseSource.Capture
