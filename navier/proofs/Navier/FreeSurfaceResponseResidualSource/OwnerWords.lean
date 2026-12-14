import Navier.FreeSurfaceResponseResidualSource.Initialization

/-! Actual original-word reads used by the residual assembly. The selector
identities retain all source and stage fields; finite-word admission and their
physical interpretation are separate obligations of the producer invariant. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerWords

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response free_surface.response.residual

abbrev arrayAt := @Initialization.entry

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

private theorem div_small (left right : Usize) (bounded : left.val ≤ 352)
    (nonzero : right.val ≠ 0) :
    left / right = ok (small (left.val / right.val) (le_trans (Nat.div_le_self _ _) bounded)) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists (Usize.div_spec left nonzero)
  have same : result = small (left.val / right.val) (le_trans (Nat.div_le_self _ _) bounded) := UScalar.eq_imp _ _ value
  simpa only [same] using called

private theorem rem_small (left right : Usize) (bounded : left.val ≤ 352)
    (nonzero : right.val ≠ 0) :
    left % right = ok (small (left.val % right.val) (le_trans (Nat.mod_le _ _) bounded)) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists (Usize.rem_spec left nonzero)
  have same : result = small (left.val % right.val) (le_trans (Nat.mod_le _ _) bounded) := UScalar.eq_imp _ _ value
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
  all_goals norm_num [assembly.reconstruction_word, address, Initialization.entry_call,
    core.f64.F64.to_bits, candidate, coefficientWord, arrayAt, mode.isLt, phase.isLt, index.isLt,
    sub_small, small, UScalar.eq_equiv]

def modeWord (value : ModeCoefficients) (index : Fin 34) : U64 :=
  if poloidal : index.val < 16 then
    (arrayAt (arrayAt value.poloidal ⟨index.val / 2, by change index.val / 2 < 8; omega⟩)
      ⟨index.val % 2, by change index.val % 2 < 2; omega⟩).bits
  else if transverse : index.val < 32 then
    (arrayAt (arrayAt value.transverse ⟨(index.val - 16) / 2, by change (index.val - 16) / 2 < 8; omega⟩)
      ⟨index.val % 2, by change index.val % 2 < 2; omega⟩).bits
  else
    (arrayAt value.height ⟨index.val - 32, by change index.val - 32 < 2; have := index.isLt; omega⟩).bits

theorem mode_call (value : ModeCoefficients) (index : Fin 34) :
    mode_word value (address index (by decide)) = ok (modeWord value index) := by
  fin_cases index
  all_goals norm_num [mode_word, modeWord, address, Initialization.entry_call,
    core.f64.F64.to_bits, arrayAt, div_small, rem_small, sub_small, small, UScalar.eq_equiv]

theorem parameter_call (receipt : Receipt) (index : Fin 6) :
    owner_word receipt (address index (by decide)) =
      ok (some (arrayAt receipt.operator.«parameters».bits index)) := by
  simp only [owner_word, address, small]
  have inside : Usize.ofNatCore index.val (by have := index.isLt; scalar_tac) < 6#usize := by
    have := index.isLt
    scalar_tac
  simp only [if_pos inside, Parameters.impl.bits, bind_tc_ok]
  rw [Initialization.entry_call _ _ (by exact index.isLt), bind_tc_ok]
  rfl

theorem duration_call (receipt : Receipt) :
    owner_word receipt 6#usize = ok (some receipt.duration.bits) := by
  simp [owner_word, core.f64.F64.to_bits]

theorem outside_call (receipt : Receipt) (index : Usize) (outside : 352 ≤ index.val) :
    owner_word receipt index = ok none := by
  simp only [owner_word]
  have a : ¬ index < 6#usize := by scalar_tac
  have b : index ≠ 6#usize := by scalar_tac
  have c : ¬ index < 109#usize := by scalar_tac
  have d : ¬ index < 313#usize := by scalar_tac
  have e : ¬ index < 349#usize := by scalar_tac
  have f : index ≠ 349#usize := by scalar_tac
  have g : ¬ index < 352#usize := by scalar_tac
  simp only [if_neg a, if_neg b, if_neg c, if_neg d, if_neg e, if_neg f, if_neg g]

end Navier.FreeSurfaceResponseResidualSource.OwnerWords
