import Navier.FreeSurface.ObservationArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Representation guarantees of the actual shutter and rectangle constructors. -/

open Aeneas Aeneas.Std Result WP ControlFlow NavierFreeSurfaceObservationSource
open scoped BigOperators

namespace Navier.FreeSurface.ObservationShutter

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev CellMass := free_surface.observation.CellMass
abbrev Shutter := free_surface.observation.Shutter
def originalWord (mass : CellMass) : Std.U32 := mass.original
def coveredWord (mass : CellMass) : Std.U32 := mass.covered

private instance : Inhabited CellMass := ⟨⟨0#u32, 0#u32⟩⟩

def cell (cells : Slice CellMass) (i : ℕ) : CellMass := cells.val[i]!

def massSum (cells : Slice CellMass) (n : ℕ) (field : CellMass → Std.U32) : ℕ :=
  ∑ i ∈ Finset.range n, (field (cell cells i)).val

theorem massSum_zero (cells : Slice CellMass) (field : CellMass → Std.U32) :
    massSum cells 0 field = 0 := by simp [massSum]

theorem massSum_succ (cells : Slice CellMass) (n : ℕ) (field : CellMass → Std.U32) :
    massSum cells (n + 1) field = massSum cells n field + (field (cell cells n)).val := by
  simp only [massSum, Finset.sum_range_succ]

theorem massSum_le (cells : Slice CellMass) (n : ℕ) (field : CellMass → Std.U32) :
    massSum cells n field ≤ n * (2 ^ 32 - 1) := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (2 ^ 32 - 1) :=
      Finset.sum_le_sum (fun i _ => by have := (field (cell cells i)).bv.isLt; scalar_tac)
    _ = _ := by simp

structure Meaning (cells : Slice CellMass) (shutter : Shutter) : Prop where
  length_eq : shutter.length = Slice.len cells
  positive_length : 0 < shutter.length.val
  length_bound : shutter.length.val ≤ 513
  original : shutter.original.val = massSum cells cells.length originalWord
  covered : shutter.covered.val = massSum cells cells.length coveredWord
  positive_mass : 0 < shutter.original.val
  coverage : shutter.covered.val ≤ shutter.original.val
  cells_eq : ∀ i < cells.length, shutter.cells.val[i]! = cell cells i
  cell_coverage : ∀ i < cells.length, (cell cells i).covered.val ≤ (cell cells i).original.val

private structure LoopInvariant (cells : Slice CellMass)
    (state : Array CellMass 513#usize × Std.U64 × Std.U64 × Std.Usize) : Prop where
  bound : state.2.2.2.val ≤ cells.length
  original : state.2.1.val = massSum cells state.2.2.2.val originalWord
  covered : state.2.2.1.val = massSum cells state.2.2.2.val coveredWord
  cells_eq : ∀ i < state.2.2.2.val, state.1.val[i]! = cell cells i
  coverage : ∀ i < state.2.2.2.val, (cell cells i).covered.val ≤ (cell cells i).original.val

private theorem loop_spec (cells : Slice CellMass)
    (size : 0 < cells.length ∧ cells.length ≤ 513)
    (stored : Array CellMass 513#usize) (original covered : Std.U64) (index : Std.Usize)
    (invariant : LoopInvariant cells (stored, original, covered, index)) :
    free_surface.observation.Shutter.new_loop cells stored original covered index
      ⦃ reply => match reply with | .Ok shutter => Meaning cells shutter | .Err _ => True ⦄ := by
  unfold free_surface.observation.Shutter.new_loop
  apply loop.spec_decr_nat
    (measure := fun s : Array CellMass 513#usize × Std.U64 × Std.U64 × Std.Usize => cells.length - s.2.2.2.val)
    (inv := LoopInvariant cells)
    (post := fun reply => match reply with | .Ok shutter => Meaning cells shutter | .Err _ => True)
    (body := fun (s : Array CellMass 513#usize × Std.U64 × Std.U64 × Std.Usize) =>
      free_surface.observation.Shutter.new_loop.body cells s.1 s.2.1 s.2.2.1 s.2.2.2)
    (x := (stored, original, covered, index))
  · rintro ⟨a, o, c, i⟩ inv
    by_cases inside : i < Slice.len cells
    · have within : i.val < cells.length := by scalar_tac
      have slot : i.val < a.length := by have := a.property; scalar_tac
      have read : Slice.index_usize cells i = ok (cell cells i.val) := by
        obtain ⟨value, called, eq⟩ := spec_imp_exists (Slice.index_usize_spec cells i within)
        simpa only [cell, eq, getElem!_pos cells.val i.val within] using called
      by_cases excess : (cell cells i.val).covered > (cell cells i.val).original
      · simp only [free_surface.observation.Shutter.new_loop.body, if_pos inside, read,
          bind_tc_ok, if_pos excess, spec_ok]
      · have originalBound := massSum_le cells i.val originalWord
        have coveredBound := massSum_le cells i.val coveredWord
        have originalCell := (cell cells i.val).original.bv.isLt
        have coveredCell := (cell cells i.val).covered.bv.isLt
        have originalCast := core.convert.num.FromU64U32.from_val_eq (cell cells i.val).original
        have coveredCast := core.convert.num.FromU64U32.from_val_eq (cell cells i.val).covered
        obtain ⟨o1, addOriginal, originalValue⟩ := spec_imp_exists
          (Std.U64.add_spec (x := o) (y := core.convert.num.FromU64U32.from (cell cells i.val).original)
            (by have := inv.original; scalar_tac))
        obtain ⟨c1, addCovered, coveredValue⟩ := spec_imp_exists
          (Std.U64.add_spec (x := c) (y := core.convert.num.FromU64U32.from (cell cells i.val).covered)
            (by have := inv.covered; scalar_tac))
        obtain ⟨a1, updated, arrayEq⟩ := spec_imp_exists (Array.update_spec a i (cell cells i.val) slot)
        obtain ⟨i1, increment, indexValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        simp only [free_surface.observation.Shutter.new_loop.body, if_pos inside, read,
          bind_tc_ok, if_neg excess, lift, addOriginal, addCovered, updated, increment, spec_ok]
        constructor
        · refine ⟨by scalar_tac, ?_, ?_, ?_, ?_⟩
          · rw [originalValue, originalCast]
            rw [show i1.val = i.val + 1 by scalar_tac, massSum_succ]
            exact congrArg (fun n => n + (cell cells i.val).original.val) inv.original
          · rw [coveredValue, coveredCast]
            rw [show i1.val = i.val + 1 by scalar_tac, massSum_succ]
            exact congrArg (fun n => n + (cell cells i.val).covered.val) inv.covered
          · intro j earlier
            rw [arrayEq]
            by_cases same : j = i.val
            · subst j
              change (a.val.set i.val (cell cells i.val))[i.val]! = cell cells i.val
              exact List.set_getElem!_eq _ _ _ _ ⟨slot, rfl⟩
            · have prior : j < i.val := by scalar_tac
              change (a.val.set i.val (cell cells i.val))[j]! = cell cells j
              rw [List.set_getElem!_ne a.val i.val j (cell cells i.val) (by omega)]
              exact inv.cells_eq j prior
          · intro j earlier
            by_cases same : j = i.val
            · subst j
              scalar_tac
            · exact inv.coverage j (by scalar_tac)
        · scalar_tac
    · have finished : i.val = cells.length := by have := inv.bound; scalar_tac
      by_cases zero : o = 0#u64
      · simp only [free_surface.observation.Shutter.new_loop.body, if_neg inside, if_pos zero, spec_ok]
      · simp only [free_surface.observation.Shutter.new_loop.body, if_neg inside, if_neg zero, spec_ok]
        refine ⟨rfl, size.1, size.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [finished] using inv.original
        · simpa only [finished] using inv.covered
        · scalar_tac
        · rw [inv.original, inv.covered]
          unfold massSum
          exact Finset.sum_le_sum (fun j hj => inv.coverage j (Finset.mem_range.mp hj))
        · simpa only [finished] using inv.cells_eq
        · simpa only [finished] using inv.coverage
  · exact invariant

/-- Finite representation invariants follow from successful emitted construction. -/
theorem new_success (cells : Slice CellMass) (shutter : Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter)) : Meaning cells shutter := by
  simp only [free_surface.observation.Shutter.new, core.slice.Slice.is_empty, bind_tc_ok] at actual
  split at actual
  · cases actual
  · split at actual
    · cases actual
    · have size : 0 < cells.length ∧ cells.length ≤ 513 := by
        simp only [free_surface.observation.CELLS, free_surface.WINDOW_CELLS] at *
        unfold NavierFreeSurfaceSource.free_surface.WINDOW_CELLS at *
        scalar_tac
      have init : LoopInvariant cells
          (Array.repeat 513#usize (⟨0#u32, 0#u32⟩ : CellMass), 0#u64, 0#u64, 0#usize) := by
        refine ⟨by scalar_tac, ?_, ?_, ?_, ?_⟩
        · exact (massSum_zero cells originalWord).symm
        · exact (massSum_zero cells coveredWord).symm
        · intro i impossible; change i < 0 at impossible; omega
        · intro i impossible; change i < 0 at impossible; omega
      obtain ⟨reply, called, meaning⟩ := spec_imp_exists (loop_spec cells size _ _ _ _ init)
      rw [actual] at called
      cases called
      exact meaning

def coordinate (array : Array Std.I32 2#usize) (i : Fin 2) : Std.I32 :=
  array.val[i.val]'(by rw [array.property]; exact i.isLt)

theorem coordinate_read (array : Array Std.I32 2#usize) (i : Std.Usize) (bound : i.val < 2) :
    Array.index_usize array i = ok (coordinate array ⟨i.val, bound⟩) := by
  obtain ⟨entry, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec array i (by simpa using bound))
  simpa only [coordinate, same] using called

theorem rectangle_success (lower upper : Array Std.I32 2#usize)
    (rectangle : free_surface.observation.Rectangle)
    (actual : free_surface.observation.Rectangle.new lower upper = ok (.Ok rectangle)) :
    rectangle.lower = lower ∧ rectangle.upper = upper ∧
      ∀ i, (coordinate lower i).val < (coordinate upper i).val := by
  have l0 : Array.index_usize lower 0#usize = ok (coordinate lower 0) := coordinate_read lower 0#usize (by decide)
  have u0 : Array.index_usize upper 0#usize = ok (coordinate upper 0) := coordinate_read upper 0#usize (by decide)
  have l1 : Array.index_usize lower 1#usize = ok (coordinate lower 1) := coordinate_read lower 1#usize (by decide)
  have u1 : Array.index_usize upper 1#usize = ok (coordinate upper 1) := coordinate_read upper 1#usize (by decide)
  simp only [free_surface.observation.Rectangle.new, l0, u0, l1, u1, bind_tc_ok] at actual
  split at actual
  · cases actual
  · split at actual
    · cases actual
    · cases actual
      refine ⟨rfl, rfl, ?_⟩
      intro i
      fin_cases i
      · change (coordinate lower 0).val < (coordinate upper 0).val
        scalar_tac
      · change (coordinate lower 1).val < (coordinate upper 1).val
        scalar_tac

end Navier.FreeSurface.ObservationShutter
