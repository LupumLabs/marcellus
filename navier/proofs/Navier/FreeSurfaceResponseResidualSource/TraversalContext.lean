import Navier.FreeSurfaceResponseResidualSource.PreparationStages
import Navier.FreeSurfaceResponseResidualSource.SetupInputs
import Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyCore

/-! Shared source provenance and array-update facts for the workspace traversals.
Setup bounds are recovered from an actual call on the same admitted receipt.
No arithmetic availability or residual coefficient is submitted here. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.TraversalContext

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore

noncomputable section

abbrev Receipt := free_surface.response.Receipt

def SetupContext (receipt : Receipt) (inputs : assembly.Inputs) : Prop :=
  ∃ admitted prepared, AdmissionPrefix.History receipt 352 admitted ∧
    step receipt admitted = ok (.Ok (), prepared) ∧ prepared.workspace.inputs = inputs

theorem SetupContext.of_setup (receipt : Receipt) (admitted prepared : State)
    (history : AdmissionPrefix.History receipt 352 admitted)
    (called : step receipt admitted = ok (.Ok (), prepared)) :
    SetupContext receipt prepared.workspace.inputs := ⟨admitted, prepared, history, called, rfl⟩

theorem SetupContext.bits {receipt : Receipt} {inputs : assembly.Inputs}
    (context : SetupContext receipt inputs) : inputs.fractional_bits.val < 256 := by
  obtain ⟨admitted, prepared, history, called, installed⟩ := context
  obtain ⟨bits, _, _, bound, _, _, _, _, output_installed, _, _, fractional, _⟩ :=
    SetupInputs.setup_successful receipt admitted prepared history called
  have same : prepared.workspace.inputs.fractional_bits = bits := by
    rw [output_installed]
    exact fractional
  rw [← installed, same]
  exact bound

theorem SetupContext.order {receipt : Receipt} {inputs : assembly.Inputs}
    (context : SetupContext receipt inputs) : PreparationStages.OrderValid receipt := by
  obtain ⟨admitted, prepared, history, called, _⟩ := context
  exact PreparationStages.admitted_setup_order receipt admitted prepared history called

theorem bind_success {α β : Type} {input : Result α} {next : α → Result β}
    {returned : β} (called : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

theorem increment_success (before after : U64) (called : before + 1#u64 = ok after) :
    before.val < 18446744073709551615 ∧ after.val = before.val + 1 := by
  have exact_value := UScalar.add_equiv before 1#u64
  rw [called] at exact_value
  constructor <;> scalar_tac

def word (value : Nat) (bound : value ≤ 128) : Usize :=
  Usize.ofNatCore value (by scalar_tac)

@[simp] theorem word_val (value : Nat) (bound : value ≤ 128) : (word value bound).val = value := rfl

theorem word_source (value : Usize) (bound : value.val ≤ 128) : word value.val bound = value := by
  apply UScalar.eq_of_val_eq
  rfl

theorem readAt_set {α : Type} {N : Usize} (values : Array α N) (updated : Usize)
    (value : α) (index : Fin N.val) :
    readAt (values.set updated value) index =
      if updated.val = index.val then value else readAt values index := by
  by_cases same : updated.val = index.val
  · rw [if_pos same]
    exact Array.getElem_Nat_set_eq values updated index.val value (by simp) same
  · rw [if_neg same]
    exact Array.getElem_Nat_set_ne values updated index.val value (by simp) same

def setRows {α : Type} {N : Usize} (values : Array (Array α N) 3#usize)
    (time depth : Usize) (inside : time.val < 3) (value : α) : Array (Array α N) 3#usize :=
  values.set time ((readAt values ⟨time.val, inside⟩).set depth value)

def updateRows {α : Type} {N : Usize} (values : Array (Array α N) 3#usize)
    (time depth : Usize) (value : α) : Result (Array (Array α N) 3#usize) := do
  let _ ← Array.index_usize values time
  let (row, back) ← Array.index_mut_usize values time
  let updated ← Array.update row depth value
  ok (back updated)

set_option backward.isDefEq.respectTransparency false in
theorem updateRows_call {α : Type} {N : Usize} (values : Array (Array α N) 3#usize)
    (time depth : Usize) (time_bound : time.val < 3) (depth_bound : depth.val < N.val) (value : α) :
    updateRows values time depth value = ok (setRows values time depth time_bound value) := by
  obtain ⟨updated, called, same⟩ := spec_imp_exists
    (Array.update_spec (readAt values ⟨time.val, time_bound⟩) depth value (by simpa using depth_bound))
  subst updated
  simp only [updateRows, readAt_call values time time_bound, bind_tc_ok,
    Array.index_mut_usize, setRows]
  dsimp! only
  rw [called, bind_tc_ok]

theorem readAt_setRows {α : Type} {N : Usize} (values : Array (Array α N) 3#usize)
    (time depth : Usize) (inside : time.val < 3) (value : α)
    (t : Fin 3) (d : Fin N.val) :
    readAt (readAt (setRows values time depth inside value) t) d =
      if time.val = t.val ∧ depth.val = d.val then value else readAt (readAt values t) d := by
  simp only [setRows, readAt_set]
  by_cases same_time : time.val = t.val
  · simp [same_time, readAt_set]
  · simp [same_time]

end
end Navier.FreeSurfaceResponseResidualSource.TraversalContext
