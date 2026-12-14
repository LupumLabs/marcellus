import Navier.FreeSurfaceResponseResidualSource.FunsParts.Reconstruction
import Mathlib.Tactic.FinCases

/-! Minimal actual reconstruction selectors. Their contact with the accepted
owner selectors and BE/Radau interpolation is checked separately, keeping the
word-arithmetic proof independent of the full initialization model. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ReconstructionSelections

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response free_surface.response.residual

private def arrayAt {α : Type} {N : Usize} (words : Array α N) (index : Fin N.val) : α :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

private theorem read_array {α : Type} {N : Usize} (words : Array α N) (index : Usize) (bound : index.val < N.val) :
    Array.index_usize words index = ok (arrayAt words ⟨index.val, bound⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Array.index_usize_spec words index (by simpa using bound))
  have exact_value : value = arrayAt words ⟨index.val, bound⟩ := same
  simpa only [exact_value] using called

private def small (value : ℕ) (bounded : value ≤ 352) : Usize :=
  Usize.ofNatCore value (by scalar_tac)

def address {n : ℕ} (index : Fin n) (bounded : n ≤ 352) : Usize :=
  small index.val (by have := index.isLt; omega)

@[simp] theorem address_val {n : ℕ} (index : Fin n) (bounded : n ≤ 352) :
    (address index bounded).val = index.val := rfl

private theorem sub_small (left right : Usize) (bounded : left.val ≤ 352)
    (ordered : right.val ≤ left.val) :
    left - right = ok (small (left.val - right.val) (by omega)) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists (Usize.sub_spec (x := left) (y := right) ordered)
  have same : result = small (left.val - right.val) (by omega) :=
    UScalar.eq_imp _ _ value.1
  simpa only [same] using called

def coefficientWord (value : ModeCoefficients) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) : U64 :=
  if component = 0 then (arrayAt (arrayAt value.poloidal index) phase).bits
  else if component = 1 then (arrayAt (arrayAt value.transverse index) phase).bits
  else (arrayAt value.height phase).bits

/-- Stage zero is the original source; one and two are the stored candidates. -/
def candidate (receipt : Receipt) (mode : Fin 3) (stage : Fin 3) : ModeCoefficients :=
  if zero : stage.val = 0 then arrayAt receipt.source mode
  else arrayAt (arrayAt receipt.stages ⟨stage.val - 1, by
    change stage.val - 1 < 2
    have := stage.isLt
    omega⟩) mode

theorem reconstruction_call (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (component : Fin 3) (index : Fin 8) (stage : Fin 3) :
    assembly.reconstruction_word receipt (address mode (by decide))
        (address phase (by decide)) (address component (by decide))
        (address index (by decide)) (address stage (by decide)) =
      ok (coefficientWord (candidate receipt mode stage) phase component index) := by
  fin_cases stage <;> fin_cases component
  all_goals norm_num [assembly.reconstruction_word, address, read_array,
    core.f64.F64.to_bits, candidate, coefficientWord, arrayAt, mode.isLt, phase.isLt, index.isLt,
    sub_small, small, UScalar.eq_equiv]

def pair (method : Method) (power stage : Fin 3) : I64 × U64 :=
  match method with
  | .BackwardEuler =>
    (![![(1#i64, 1#u64), (0#i64, 1#u64), (0#i64, 1#u64)],
       ![((-1)#i64, 1#u64), (1#i64, 1#u64), (0#i64, 1#u64)],
       ![(0#i64, 1#u64), (0#i64, 1#u64), (0#i64, 1#u64)]] :
      Fin 3 → Fin 3 → I64 × U64) power stage
  | .RadauIIA =>
    (![![(1#i64, 1#u64), (0#i64, 1#u64), (0#i64, 1#u64)],
       ![((-4)#i64, 1#u64), (9#i64, 2#u64), ((-1)#i64, 2#u64)],
       ![(3#i64, 1#u64), ((-9)#i64, 2#u64), (3#i64, 2#u64)]] :
      Fin 3 → Fin 3 → I64 × U64) power stage

theorem actual_call (method : Method) (power stage : Fin 3) :
    assembly.time_weight method (address power (by decide))
        (address stage (by decide)) = ok (pair method power stage) := by
  cases method <;> fin_cases power <;> fin_cases stage
  all_goals rfl

theorem bounds (method : Method) (power stage : Fin 3) :
    -9 ≤ (pair method power stage).1.val ∧ (pair method power stage).1.val ≤ 9 ∧
      ((pair method power stage).2.val = 1 ∨ (pair method power stage).2.val = 2) := by
  cases method <;> fin_cases power <;> fin_cases stage
  all_goals norm_num [pair]

def weight (method : Method) (power stage : Fin 3) : ℚ :=
  ((pair method power stage).1.val : ℚ) / ((pair method power stage).2.val : ℚ)

end
end Navier.FreeSurfaceResponseResidualSource.ReconstructionSelections
