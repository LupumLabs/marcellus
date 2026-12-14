import Max.Arithmetic.LedgerStepCaptureWordsBase

/-!
# Index, read and loop helpers for the remesh step capture

Facts about `Usize` counters, in-bounds slice and array reads, row-major table indices and
single `loop` steps that the capture proofs share.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource

set_option autoImplicit false

/-- `Usize` holds every 32-bit value. -/
theorem usize_wide : 4294967295 ≤ Usize.max := by scalar_tac

/-- A `Usize` counter below a bound that `Usize` holds increments without overflow. -/
theorem usize_succ (i : Usize) (bound : ℕ) (h : i.val < bound)
    (fit : bound ≤ Usize.max := by scalar_tac) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have small : i.val + (1#usize : Usize).val ≤ Usize.max := by simp; omega
  exact spec_imp_exists (Usize.add_spec small)

/-- A loop whose body continues runs on from the next state. -/
theorem loop_cont {S T : Type} {body : S → Result (ControlFlow S T)} {s next : S}
    (h : body s = ok (cont next)) : loop body s = loop body next := by
  rw [loop.eq_1]
  simp only [h]

/-- A loop whose body exits returns the exit value. -/
theorem loop_done {S T : Type} {body : S → Result (ControlFlow S T)} {s : S} {out : T}
    (h : body s = ok (done out)) : loop body s = ok out := by
  rw [loop.eq_1]
  simp only [h]

/-- An in-bounds slice read. -/
theorem slice_read {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    s.index_usize i = ok s.val[i.val] := by
  obtain ⟨_, run, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact run

/-- An in-bounds array read. -/
theorem array_read {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i = ok (a.val[i.val]'(by rw [a.property]; exact h)) := by
  obtain ⟨_, run, rfl⟩ := spec_imp_exists
    (Std.Array.index_usize_spec a i (by rw [Std.Array.length, a.property]; exact h))
  exact run

private theorem entry_lt {n row column : ℕ} (hr : row < n) (hc : column < n) :
    row * n + column < n * n := by
  have : row * n + n ≤ n * n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n hr
  omega

/-- The row-major index `row * n + column` of a square table of side at most eight. -/
theorem entry_index (n row column : Usize) (small : n.val ≤ 8) (hr : row.val < n.val)
    (hc : column.val < n.val) :
    ∃ m k : Usize, row * n = ok m ∧ m + column = ok k ∧
      k.val = row.val * n.val + column.val ∧ k.val < n.val * n.val := by
  have square : row.val * n.val ≤ 64 := Nat.mul_le_mul (by omega : row.val ≤ 8) small
  obtain ⟨m, mul, mv⟩ := spec_imp_exists
    (UScalar.mul_spec (x := row) (y := n) (by have := usize_wide; scalar_tac))
  obtain ⟨k, add, kv⟩ := spec_imp_exists
    (UScalar.add_spec (x := m) (y := column) (by have := usize_wide; scalar_tac))
  refine ⟨m, k, mul, add, by rw [kv, mv], ?_⟩
  rw [kv, mv]
  exact entry_lt hr hc

/-- A decoded entry inside the slice is the read entry. -/
theorem decodeTable_at (l : Slice I128) (d : U64) {k : ℕ} (h : k < l.length) :
    (decodeTable l d).at k = (l.val[k]'h).val := by
  simp [Max.LedgerStepReplay.Table.at, decodeTable, List.getD_eq_getElem?_getD, h]

end Max.LedgerStepCapture
