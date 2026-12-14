import Navier.FreeSurfaceResponseResidualSource.TraversalContext
import Navier.FreeSurfaceResponseResidualSource.ReconstructionAssembly

/-! The current visit's sixty reconstructed storage locations. Only the written
prefix is constrained; old values in its unwritten suffix are reusable. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ReconstructionPrefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore TraversalContext

noncomputable section

def mode (visit : Fin 6) : Fin 3 := ⟨visit.val / 2, by have := visit.isLt; omega⟩
def phase (visit : Fin 6) : Fin 2 := ⟨visit.val % 2, by omega⟩

def component (index : Fin 60) : Fin 3 :=
  if index.val < 30 then 0 else if index.val < 57 then 1 else 2

def time (index : Fin 60) : Fin 3 :=
  if low : index.val < 30 then ⟨index.val / 10, by omega⟩
  else if middle : index.val < 57 then ⟨(index.val - 30) / 9, by omega⟩
  else ⟨index.val - 57, by have := index.isLt; omega⟩

def depth (index : Fin 60) : Nat :=
  if index.val < 30 then index.val % 10 else if index.val < 57 then (index.val - 30) % 9 else 0

theorem depth_valid (index : Fin 60) : ReconstructionAssembly.DepthValid (component index) (depth index) := by
  unfold ReconstructionAssembly.DepthValid component depth
  split_ifs <;> simp_all
  all_goals omega

def stored (workspace : Workspace) (index : Fin 60) : Integer64 :=
  if low : index.val < 30 then
    readAt (readAt workspace.w ⟨index.val / 10, by change index.val / 10 < 3; omega⟩)
      ⟨index.val % 10, by change index.val % 10 < 10; omega⟩
  else if middle : index.val < 57 then
    readAt (readAt workspace.chi ⟨(index.val - 30) / 9, by change (index.val - 30) / 9 < 3; omega⟩)
      ⟨(index.val - 30) % 9, by change (index.val - 30) % 9 < 9; omega⟩
  else readAt workspace.eta ⟨index.val - 57, by change index.val - 57 < 3; have := index.isLt; omega⟩

def target (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (index : Fin 60) : ℚ :=
  (5040 : ℚ) * 2^inputs.fractional_bits.val *
    ReconstructionAssembly.reconstructionValue receipt (mode visit) (phase visit)
      (component index) (time index) (depth index)

structure Prefix (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6)
    (workspace : Workspace) (count : Nat) : Prop where
  bound : count ≤ 60
  values : ∀ index : Fin 60, index.val < count → rational (stored workspace index) = target receipt inputs visit index

abbrev Completed (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (workspace : Workspace) :=
  Prefix receipt inputs visit workspace 60

theorem initial (receipt : Receipt) (inputs : assembly.Inputs) (visit : Fin 6) (workspace : Workspace) :
    Prefix receipt inputs visit workspace 0 := ⟨by decide, by intro index outside; omega⟩

def setStored (workspace : Workspace) (index : Fin 60) (value : Integer64) : Workspace :=
  if low : index.val < 30 then
    {workspace with w := (setRows workspace.w
      (word (index.val / 10) (by omega)) (word (index.val % 10) (by omega)) (by simp; omega) value)}
  else if middle : index.val < 57 then
    {workspace with chi := (setRows workspace.chi
      (word ((index.val - 30) / 9) (by omega)) (word ((index.val - 30) % 9) (by omega)) (by simp; omega) value)}
  else {workspace with eta := workspace.eta.set (word (index.val - 57) (by have := index.isLt; omega)) value}

set_option backward.isDefEq.respectTransparency false in
theorem stored_set (workspace : Workspace) (index other : Fin 60) (value : Integer64) :
    stored (setStored workspace index value) other =
      if index.val = other.val then value else stored workspace other := by
  have index_bound := index.isLt
  have other_bound := other.isLt
  unfold stored setStored
  split_ifs <;> first | rfl | omega | skip
  all_goals simp only [readAt_setRows, readAt_set, word_val]
  all_goals try split_ifs
  all_goals first | rfl | omega

theorem setStored_frame (workspace : Workspace) (index : Fin 60) (value : Integer64) :
    {workspace with
      w := (setStored workspace index value).w
      chi := (setStored workspace index value).chi
      eta := (setStored workspace index value).eta} =
      setStored workspace index value := by
  unfold setStored
  split_ifs <;> rfl

theorem setStored_inputs (workspace : Workspace) (index : Fin 60) (value : Integer64) :
    (setStored workspace index value).inputs = workspace.inputs := by
  unfold setStored
  split_ifs <;> rfl

theorem advance {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6}
    {workspace : Workspace} {index : Fin 60} {value : Integer64}
    (invariant : Prefix receipt inputs visit workspace index.val)
    (exact_value : rational value = target receipt inputs visit index) :
    Prefix receipt inputs visit (setStored workspace index value) (index.val + 1) := by
  refine ⟨by have := index.isLt; omega, ?_⟩
  intro other written
  rw [stored_set]
  by_cases same : index.val = other.val
  · have equal : index = other := Fin.ext same
    subst other
    simpa using exact_value
  · rw [if_neg same]
    exact invariant.values other (by omega)

theorem completed_values {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6}
    {workspace : Workspace} (complete : Completed receipt inputs visit workspace) (index : Fin 60) :
    rational (stored workspace index) = target receipt inputs visit index := complete.values index index.isLt

end
end Navier.FreeSurfaceResponseResidualSource.ReconstructionPrefix
