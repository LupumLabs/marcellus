import Navier.FreeSurfaceResponseSurfaceNormalSource.Context
import Navier.FreeSurfaceResponseSurfaceNormalSource.WordMeaning
import Navier.FreeSurfaceResponseSurfaceNormalSource.CapturedWords

/-! Exact emitted endpoint selectors, top weights and original-word widening. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceNormalSource

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.Reconstruction

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open SharedArithmetic
open free_surface.response.surface_normal
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
local instance : NeZero (2#usize).val := ⟨by decide⟩
local instance : NeZero (3#usize).val := ⟨by decide⟩
local instance : NeZero (8#usize).val := ⟨by decide⟩

abbrev Signed := Integer 160#usize
abbrev State := Signed × Signed × Signed × Usize

def address (i : Fin 8) : Usize := Usize.ofNatCore i.val (by scalar_tac)
def slopeWord (i : Fin 8) : U64 := if i = 0 then 2#u64 else if i = 1 then 1#u64 else 0#u64
def thirdWord (i : Fin 8) : U64 := ![0#u64,6#u64,6#u64,12#u64,20#u64,30#u64,42#u64,56#u64] i

private theorem top_tail (index : Usize) (inside : index.val < 8)
    (zero : index.val ≠ 0) (one : index.val ≠ 1) :
    ∃ value : U64, kernel.top_weights index = ok (0#u64, value) ∧ value.val = index.val * (index.val + 1) := by
  unfold kernel.top_weights
  split
  · omega
  · omega
  · obtain ⟨next, added, nextValue⟩ := spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = index.val + 1 := by scalar_tac
    have productBound : index.val * next.val ≤ 56 :=
      Nat.mul_le_mul (show index.val ≤ 7 by omega) (show next.val ≤ 8 by omega)
    obtain ⟨product, multiplied, productValue⟩ := spec_imp_exists
      (Usize.mul_spec (x := index) (y := next) (by scalar_tac))
    let converted := UScalar.cast .U64 product
    have convertedVal : converted.val = product.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U64 product (by scalar_tac)
    refine ⟨converted, ?_, ?_⟩
    · rw [added, bind_tc_ok, multiplied, bind_tc_ok]
      rfl
    · rw [convertedVal]
      scalar_tac

theorem top_call (i : Fin 8) : kernel.top_weights (address i) = ok (slopeWord i, thirdWord i) := by
  fin_cases i
  · rfl
  · rfl
  · obtain ⟨value, called, exactValue⟩ := top_tail 2#usize (by decide) (by decide) (by decide)
    have same : value = 6#u64 := by scalar_tac
    have indexEq : address ⟨2, by decide⟩ = 2#usize := UScalar.eq_imp _ _ rfl
    erw [indexEq]
    simpa [slopeWord, thirdWord, same] using called
  · obtain ⟨value, called, exactValue⟩ := top_tail 3#usize (by decide) (by decide) (by decide)
    have same : value = 12#u64 := by scalar_tac
    have indexEq : address ⟨3, by decide⟩ = 3#usize := UScalar.eq_imp _ _ rfl
    erw [indexEq]
    simpa [slopeWord, thirdWord, same] using called
  · obtain ⟨value, called, exactValue⟩ := top_tail 4#usize (by decide) (by decide) (by decide)
    have same : value = 20#u64 := by scalar_tac
    have indexEq : address ⟨4, by decide⟩ = 4#usize := UScalar.eq_imp _ _ rfl
    erw [indexEq]
    simpa [slopeWord, thirdWord, same] using called
  · obtain ⟨value, called, exactValue⟩ := top_tail 5#usize (by decide) (by decide) (by decide)
    have same : value = 30#u64 := by scalar_tac
    have indexEq : address ⟨5, by decide⟩ = 5#usize := UScalar.eq_imp _ _ rfl
    erw [indexEq]
    simpa [slopeWord, thirdWord, same] using called
  · obtain ⟨value, called, exactValue⟩ := top_tail 6#usize (by decide) (by decide) (by decide)
    have same : value = 42#u64 := by scalar_tac
    have indexEq : address ⟨6, by decide⟩ = 6#usize := UScalar.eq_imp _ _ rfl
    erw [indexEq]
    simpa [slopeWord, thirdWord, same] using called
  · obtain ⟨value, called, exactValue⟩ := top_tail 7#usize (by decide) (by decide) (by decide)
    have same : value = 56#u64 := by scalar_tac
    have indexEq : address ⟨7, by decide⟩ = 7#usize := UScalar.eq_imp _ _ rfl
    erw [indexEq]
    simpa [slopeWord, thirdWord, same] using called

theorem slope_word (i : Fin 8) : ((slopeWord i).val : ℝ) = OriginalWords.slopeWeight i := by
  fin_cases i <;> norm_num [slopeWord, OriginalWords.slopeWeight]

theorem third_word (i : Fin 8) : ((thirdWord i).val : ℝ) = OriginalWords.thirdWeight i := by
  fin_cases i <;> norm_num [thirdWord, OriginalWords.thirdWeight]

private theorem one_sub : (1#usize - 1#usize) = ok 0#usize := by
  obtain ⟨out, called, value⟩ := spec_imp_exists (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  have same : out = 0#usize := by scalar_tac
  simpa only [same] using called

private theorem two_sub : (2#usize - 1#usize) = ok 1#usize := by
  obtain ⟨out, called, value⟩ := spec_imp_exists (Usize.sub_spec (x := 2#usize) (y := 1#usize) (by scalar_tac))
  have same : out = 1#usize := by scalar_tac
  simpa only [same] using called

theorem right_call (side : SurfaceNormalSide) : kernel.right side = ok (CapturedWords.right side) := by
  cases side <;> rfl

theorem endpoint_call (row : RowWords) (index : Usize) (inside : index.val < 8) (right : Bool)
    (stages : row.temporal.stages.val = 1 ∨ row.temporal.stages.val = 2) :
    kernel.endpoint_word row index right =
      ok (entry (OriginalWords.endpointCoefficients row right) ⟨index.val, inside⟩) := by
  cases right with
  | false =>
    simpa only [kernel.endpoint_word, Bool.false_eq_true, ↓reduceIte, OriginalWords.endpointCoefficients]
      using entry_call row.source_poloidal index inside
  | true =>
    rcases stages with one | two
    · have eq : row.temporal.stages = 1#usize := by scalar_tac
      simp only [kernel.endpoint_word, ↓reduceIte, eq, one_sub, bind_tc_ok]
      erw [entry_call row.stage_poloidal 0#usize (by decide), bind_tc_ok,
        entry_call (entry row.stage_poloidal 0) index inside]
      simp [OriginalWords.endpointCoefficients, endpointWords, sectorStage, eq, entry]
    · have eq : row.temporal.stages = 2#usize := by scalar_tac
      simp only [kernel.endpoint_word, ↓reduceIte, eq, two_sub, bind_tc_ok]
      erw [entry_call row.stage_poloidal 1#usize (by decide), bind_tc_ok,
        entry_call (entry row.stage_poloidal 1) index inside]
      simp [OriginalWords.endpointCoefficients, endpointWords, sectorStage, eq, entry]

theorem selected_normal (words : SurfaceNormalWords) (phase : Fin 2) (phaseMatch : words.phase.val = phase.val) :
    kernel.selected_word words 7#usize =
      ok (OriginalWords.endpointNormalWord words.row phase (CapturedWords.right words.side)) := by
  have phaseBound : words.phase.val < (2#usize : Usize).val := by change words.phase.val < 2; omega
  have phaseRead (values : Array U64 2#usize) : Array.index_usize values words.phase = ok (entry values phase) := by
    have same : (⟨words.phase.val, phaseBound⟩ : Fin (2#usize).val) = phase := Fin.ext phaseMatch
    simpa only [same] using entry_call values words.phase phaseBound
  cases side : words.side <;>
    simp [kernel.selected_word, kernel.right, side, CapturedWords.right,
      OriginalWords.endpointNormalWord, core.convert.num.FromUsizeBool.from, lift,
      entry_call, phaseRead, entry]

theorem selected_height (words : SurfaceNormalWords)
    (stages : words.row.temporal.stages.val = 1 ∨ words.row.temporal.stages.val = 2) :
    kernel.selected_word words 8#usize =
      ok (OriginalWords.endpointHeightWord words.row (CapturedWords.right words.side)) := by
  cases side : words.side with
  | StartRight => simp [kernel.selected_word, kernel.right, side, CapturedWords.right, OriginalWords.endpointHeightWord]
  | EndLeft =>
    rcases stages with one | two
    · have eq : words.row.temporal.stages = 1#usize := by scalar_tac
      simp [kernel.selected_word, kernel.right, side, CapturedWords.right,
        OriginalWords.endpointHeightWord, eq, one_sub, entry_call]
    · have eq : words.row.temporal.stages = 2#usize := by scalar_tac
      simp [kernel.selected_word, kernel.right, side, CapturedWords.right,
        OriginalWords.endpointHeightWord, eq, two_sub, entry_call, entry]

theorem widened (word : U64) (bits : U32) (bound : bits.val < 256)
    (small : Integer 4#usize) (wide : Signed)
    (decoded : free_surface.response.residual.scaled_small word bits = ok (.Ok small))
    (called : Integer.widen 160#usize small = ok (.Ok wide)) :
    (intDenote wide : ℝ) = WordMeaning.scale bits * wordValue word.val := by
  have same := signed_widen_successful 160#usize small wide called
  have casted : (intDenote wide : ℝ) = (intDenote small : ℝ) := by exact_mod_cast same
  exact casted.trans (WordMeaning.small_real_mul word bits bound small decoded)


end
end Navier.FreeSurfaceResponseSurfaceNormalSource.Reconstruction
