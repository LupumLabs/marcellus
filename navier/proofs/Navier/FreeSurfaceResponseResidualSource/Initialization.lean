import Navier.FreeSurfaceResponseResidualSource.FunsParts.OwnerInputsReadouts

/-! The actual owner constructor initializes every workspace field and retains
the original receipt. These identities seed the arithmetic invariant; they do
not give an arbitrary assessment or ratio any physical authority. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.Initialization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev Small := free_surface.response.residual.arithmetic.Integer 64#usize
abbrev Workspace := free_surface.response.residual.Workspace
abbrev Receipt := free_surface.response.Receipt
abbrev Assessment := free_surface.response.residual.ResidualAssessment

def zeroRow (size : Usize) : Array Small size :=
  Array.repeat size (free_surface.response.residual.arithmetic.Integer.ZERO 64#usize)

def zeroRows (size : Usize) : Array (Array Small size) 3#usize :=
  Array.repeat 3#usize (zeroRow size)

theorem zero_row_call (size : Usize) :
    free_surface.response.residual.zero_small_row size = ok (zeroRow size) := rfl

theorem zero_rows_call (size : Usize) :
    free_surface.response.residual.zero_small_rows size = ok (zeroRows size) := by
  simp only [free_surface.response.residual.zero_small_rows, zero_row_call, bind_tc_ok]
  rfl

def zeroWorkspace : Workspace where
  inputs := ⟨Array.repeat 8#usize (reference.Register.ZERO 4#usize), 0#u32⟩
  factors := free_surface.response.residual.assembly.Factors.ZERO
  w := zeroRows 10#usize
  chi := zeroRows 9#usize
  eta := zeroRow 3#usize
  fp := zeroRows 12#usize
  ft := zeroRows 10#usize
  kappa := zeroRow 3#usize
  moments := Array.repeat 3#usize
    (free_surface.response.residual.arithmetic.Integer.ZERO 128#usize)
  charges := Array.repeat 3#usize
    (free_surface.response.residual.arithmetic.Integer.ZERO 160#usize)
  denominator := reference.Register.ZERO 160#usize
  checked_denominator := none
  total := reference.Register.ZERO 160#usize

theorem workspace_call :
    free_surface.response.residual.Workspace.zero = ok zeroWorkspace := by
  simp only [free_surface.response.residual.Workspace.zero, zero_rows_call,
    zero_row_call, bind_tc_ok]
  unfold zeroWorkspace
  delta free_surface.response.residual.arithmetic.Integer.ZERO reference.Register.ZERO
  rfl

def entry {T : Type} {size : Usize} (values : Array T size) (index : Fin size.val) : T :=
  values.val[index.val]'(by simpa only [values.property] using index.isLt)

theorem entry_call {T : Type} {size : Usize} (values : Array T size)
    (index : Usize) (inside : index.val < size.val) :
    Array.index_usize values index = ok (entry values ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec values index (by simpa only [Array.length, values.property] using inside))
  have exact_read : read = entry values ⟨index.val, inside⟩ := same
  simpa only [exact_read] using called

def activeStages (method : free_surface.response.Method) : Usize :=
  match method with
  | .BackwardEuler => 1#usize
  | .RadauIIA => 2#usize

def initial (receipt : Receipt) : Assessment where
  receipt := receipt
  state := {
    workspace := zeroWorkspace
    stage := .Admission
    terminal := none
    mode_phase := 0#usize
    index := 0#usize
    channel := 0#usize
    first := 0#usize
    second := 0#usize
    minimum_exponent := 0#i32
    maximum_top := 0#i32
    completed_batches := 0#u64
    chart := {
      start_bits := receipt.start.bits
      duration_bits := receipt.duration.bits
      stage_time_bits := Array.make 2#usize
        [(entry receipt.stage_times ⟨(0#usize).val, by decide⟩).bits,
         (entry receipt.stage_times ⟨(1#usize).val, by decide⟩).bits]
      active_stages := activeStages receipt.method
      clock_defect_nonzero := Array.repeat 2#usize false
      strict_recorded_order := Array.repeat 2#usize false
    }
  }

theorem begin_call (receipt : Receipt) :
    free_surface.response.residual.begin receipt = ok (initial receipt) := by
  unfold free_surface.response.residual.begin
  rw [workspace_call, bind_tc_ok]
  simp only [core.f64.F64.to_bits, bind_tc_ok]
  rw [entry_call receipt.stage_times 0#usize (by decide), bind_tc_ok]
  rw [entry_call receipt.stage_times 1#usize (by decide), bind_tc_ok]
  cases method : receipt.method <;>
    simp only [free_surface.response.Method.stages, method, bind_tc_ok, initial, activeStages]

theorem receipt_call (receipt : Receipt) :
    free_surface.response.residual.Receipt.residual_assessment receipt =
      ok (initial receipt) := begin_call receipt

theorem prepared_call (prepared : free_surface.response.Prepared) :
    free_surface.response.residual.Prepared.residual_assessment prepared =
      ok (initial prepared.receipt) := begin_call prepared.receipt

theorem initial_receipt (receipt : Receipt) : (initial receipt).receipt = receipt := rfl

theorem initial_progress (receipt : Receipt) :
    (initial receipt).state.stage = .Admission ∧
    (initial receipt).state.terminal = none ∧
    (initial receipt).state.completed_batches = 0#u64 ∧
    (initial receipt).state.mode_phase = 0#usize ∧
    (initial receipt).state.index = 0#usize := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end
end Navier.FreeSurfaceResponseResidualSource.Initialization
