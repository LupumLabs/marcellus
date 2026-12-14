import Navier.FreeSurfaceResponseResidualSource.OwnerWords

/-! The admission traversal reads the actual owner's complete finite word
inventory. Clocks are included in finite admission but are outside the common
physical dyadic scale. No copied inventory is accepted as caller authority. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OriginalWords

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response free_surface.response.residual
open OwnerWords (arrayAt)

private def small (value : ℕ) (bounded : value ≤ 352) : Usize :=
  Usize.ofNatCore value (by scalar_tac)

def address (index : Fin 352) : Usize := small index.val (by have := index.isLt; omega)

@[simp] theorem address_val (index : Fin 352) : (address index).val = index.val := rfl

private theorem sub_small (left right : Usize) (bounded : left.val ≤ 352)
    (ordered : right.val ≤ left.val) :
    left - right = ok (small (left.val - right.val) (by omega)) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := left) (y := right) ordered)
  have same : result = small (left.val - right.val) (by omega) := UScalar.eq_imp _ _ value.1
  simpa only [same] using called

private theorem div_small (left right : Usize) (bounded : left.val ≤ 352)
    (nonzero : right.val ≠ 0) :
    left / right = ok (small (left.val / right.val) (le_trans (Nat.div_le_self _ _) bounded)) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists (Usize.div_spec left nonzero)
  have same : result = small (left.val / right.val) (le_trans (Nat.div_le_self _ _) bounded) :=
    UScalar.eq_imp _ _ value
  simpa only [same] using called

private theorem rem_small (left right : Usize) (bounded : left.val ≤ 352)
    (nonzero : right.val ≠ 0) :
    left % right = ok (small (left.val % right.val) (le_trans (Nat.mod_le _ _) bounded)) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists (Usize.rem_spec left nonzero)
  have same : result = small (left.val % right.val) (le_trans (Nat.mod_le _ _) bounded) :=
    UScalar.eq_imp _ _ value
  simpa only [same] using called

private theorem mode_read (value : ModeCoefficients) (index : Usize)
    (inside : index.val < 34) :
    mode_word value index = ok (OwnerWords.modeWord value ⟨index.val, inside⟩) := by
  have same : OwnerWords.address ⟨index.val, inside⟩ (by decide) = index :=
    UScalar.eq_imp _ _ rfl
  simpa only [same] using OwnerWords.mode_call value ⟨index.val, inside⟩

def tractionWord (load : Traction) (index : Fin 6) : U64 :=
  if normal : index.val < 2 then
    (arrayAt load.normal ⟨index.val, by simpa using normal⟩).bits
  else
    (arrayAt (arrayAt load.shear ⟨index.val / 2 - 1, by
      change index.val / 2 - 1 < 2
      have := index.isLt
      omega⟩) ⟨index.val % 2, by change index.val % 2 < 2; omega⟩).bits

def originalWord (receipt : Receipt) (index : Fin 352) : U64 :=
  if parameter : index.val < 6 then
    arrayAt receipt.operator.«parameters».bits ⟨index.val, by simpa using parameter⟩
  else if duration : index.val = 6 then receipt.duration.bits
  else if source : index.val < 109 then
    let j := index.val - 7
    OwnerWords.modeWord (arrayAt receipt.source ⟨j / 34, by
      change (index.val - 7) / 34 < 3
      omega⟩) ⟨j % 34, by dsimp only [j]; omega⟩
  else if stages : index.val < 313 then
    let j := index.val - 109
    OwnerWords.modeWord
      (arrayAt (arrayAt receipt.stages ⟨j / 102, by
        change (index.val - 109) / 102 < 2
        omega⟩) ⟨(j % 102) / 34, by dsimp only [j]; change (index.val - 109) % 102 / 34 < 3; omega⟩)
      ⟨j % 34, by dsimp only [j]; omega⟩
  else if load : index.val < 349 then
    let j := index.val - 313
    let value := if j < 18 then
      arrayAt receipt.start_load ⟨j % 18 / 6, by dsimp only [j]; change (index.val - 313) % 18 / 6 < 3; omega⟩
    else
      arrayAt receipt.end_load ⟨j % 18 / 6, by dsimp only [j]; change (index.val - 313) % 18 / 6 < 3; omega⟩
    tractionWord value ⟨j % 6, by dsimp only [j]; omega⟩
  else if start : index.val = 349 then receipt.start.bits
  else
    (arrayAt receipt.stage_times ⟨index.val - 350, by
      change index.val - 350 < 2
      have := index.isLt
      omega⟩).bits

theorem owner_call (receipt : Receipt) (index : Fin 352) :
    owner_word receipt (address index) = ok (some (originalWord receipt index)) := by
  have bounded := index.isLt
  by_cases parameter : index.val < 6
  · simp (disch := scalar_tac) [*, owner_word, originalWord, address, small,
      Parameters.impl.bits, Initialization.entry_call, arrayAt]
  · by_cases duration : index.val = 6
    · simp_all [owner_word, originalWord, address, small, core.f64.F64.to_bits,
        UScalar.eq_equiv]
    · by_cases source : index.val < 109
      · simp (disch := scalar_tac) [*, owner_word, originalWord, address, small,
          Initialization.entry_call, mode_read, sub_small, div_small, rem_small,
          arrayAt]
      · by_cases stages : index.val < 313
        · simp (disch := scalar_tac) [*, owner_word, originalWord, address, small,
            Initialization.entry_call, mode_read, sub_small, div_small, rem_small,
            arrayAt]
        · by_cases load : index.val < 349
          · by_cases endpoint : index.val - 313 < 18 <;>
              by_cases normal : (index.val - 313) % 6 < 2
            all_goals have phase_eq : (index.val - 313) % 6 < 2 →
                (index.val - 313) % 2 = (index.val - 313) % 6 := by omega
            all_goals simp (disch := scalar_tac) [*, owner_word, originalWord, tractionWord,
              address, small, Initialization.entry_call, sub_small, div_small,
              rem_small, core.f64.F64.to_bits, UScalar.eq_equiv, arrayAt]
          · by_cases start : index.val = 349
            · simp_all [owner_word, originalWord, address, small,
                core.f64.F64.to_bits, UScalar.eq_equiv]
            · simp (disch := scalar_tac) [*, owner_word, originalWord, address, small,
                Initialization.entry_call, sub_small, core.f64.F64.to_bits,
                arrayAt]

theorem owner_successful (receipt : Receipt) (index : Usize) (inside : index.val < 352) :
    owner_word receipt index = ok (some (originalWord receipt ⟨index.val, inside⟩)) := by
  have same : address ⟨index.val, inside⟩ = index := UScalar.eq_imp _ _ rfl
  simpa only [same] using owner_call receipt ⟨index.val, inside⟩

theorem parameter_word (receipt : Receipt) (index : Fin 6) :
    originalWord receipt ⟨index.val, by have := index.isLt; omega⟩ =
      arrayAt receipt.operator.«parameters».bits index := by
  simp only [originalWord, dif_pos index.isLt]
  exact congrArg (arrayAt receipt.operator.«parameters».bits) (Fin.ext rfl)

theorem duration_word (receipt : Receipt) :
    originalWord receipt ⟨6, by decide⟩ = receipt.duration.bits := rfl

end Navier.FreeSurfaceResponseResidualSource.OriginalWords
