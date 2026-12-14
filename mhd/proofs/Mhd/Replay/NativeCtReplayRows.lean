import Mhd.NativeCt.NativeCt
import Mhd.Replay.NativeCtReplayLayout

/-! Exact word interpretation of the native raster stencils. -/

namespace Mhd.NativeCtReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.NativeCt.native_ct_replay.kernel
open Mhd.HallReplayRows (Row component)
open Mhd.HallReplayLayout (axisWrap)
open Mhd.NativeCt (Triple Field axisScale)
open scoped BigOperators

def decode16 (r : Row I16) : Triple :=
  ((component r 0).val, (component r 1).val, (component r 2).val)

def decode64 (r : Row I64) : Triple :=
  ((component r 0).val, (component r 1).val, (component r 2).val)

def decode8 (r : Row U8) : Triple :=
  ((component r 0).val, (component r 1).val, (component r 2).val)

def scaleTriple (w u : Triple) : Triple := (w.1 * u.1, w.2.1 * u.2.1, w.2.2 * u.2.2)

def rowDot (u v : Triple) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def widenRow (r : Row I16) : Row I64 :=
  wordRow (IScalar.cast .I64 (component r 0)) (IScalar.cast .I64 (component r 1))
    (IScalar.cast .I64 (component r 2))

theorem widen_run (r : Row I16) : widen r = ok (widenRow r) := by
  simp only [widen, read_x, read_y, read_z, bind_tc_ok, lift, widenRow, wordRow]

@[simp] theorem widen_decode (r : Row I16) : decode64 (widenRow r) = decode16 r := by
  simp only [decode64, widenRow, wordRow_x, wordRow_y, wordRow_z, widen16, decode16]

theorem widen_bound (r : Row I16) : WordBound (2 ^ 15) (widenRow r) := by
  apply wordRow_bound <;> rw [widen16] <;> exact HallReplayArithmetic.input_bound _

theorem scale_spec (row weight : Row I64) {a b : ℤ} (hr : WordBound a row) (hw : WordBound b weight)
    (fits : b * a ≤ 2 ^ 62 := by norm_num) :
    ∃ out, scale row weight = ok out ∧
      decode64 out = scaleTriple (decode64 weight) (decode64 row) ∧ WordBound (b * a) out := by
  obtain ⟨x, xr, xv, xb⟩ := mul_word _ _ (hw 0) (hr 0) fits
  obtain ⟨y, yr, yv, yb⟩ := mul_word _ _ (hw 1) (hr 1) fits
  obtain ⟨z, zr, zv, zb⟩ := mul_word _ _ (hw 2) (hr 2) fits
  exact ⟨wordRow x y z,
    by simp only [scale, read_x, read_y, read_z, xr, yr, zr, bind_tc_ok, wordRow],
    by simp only [decode64, wordRow_x, wordRow_y, wordRow_z, scaleTriple, xv, yv, zv],
    wordRow_bound xb yb zb⟩

theorem negate_spec (r : Row I64) {b : ℤ} (rb : WordBound b r) (fits : b ≤ 2 ^ 62 := by norm_num) :
    ∃ out, negate r = ok out ∧ decode64 out = -decode64 r ∧ WordBound b out := by
  obtain ⟨x, xr, xv, xb⟩ := neg_word _ (rb 0) fits
  obtain ⟨y, yr, yv, yb⟩ := neg_word _ (rb 1) fits
  obtain ⟨z, zr, zv, zb⟩ := neg_word _ (rb 2) fits
  exact ⟨wordRow x y z,
    by simp only [negate, read_x, read_y, read_z, xr, yr, zr, bind_tc_ok, wordRow],
    by simp only [decode64, wordRow_x, wordRow_y, wordRow_z, xv, yv, zv, Prod.neg_mk],
    wordRow_bound xb yb zb⟩

theorem dot_spec (left right : Row I64) {a b : ℤ} (hl : WordBound a left) (hr : WordBound b right)
    (fits : 3 * (a * b) ≤ 2 ^ 126 := by norm_num) :
    ∃ out, dot left right = ok out ∧
      out.val = rowDot (decode64 left) (decode64 right) ∧ |out.val| ≤ 3 * (a * b) := by
  have nonneg : 0 ≤ a * b :=
    mul_nonneg ((abs_nonneg _).trans (hl 0)) ((abs_nonneg _).trans (hr 0))
  obtain ⟨x, xr, xv, xb⟩ := mul_wide _ _ (hl 0) (hr 0) (by omega)
  obtain ⟨y, yr, yv, yb⟩ := mul_wide _ _ (hl 1) (hr 1) (by omega)
  obtain ⟨z, zr, zv, zb⟩ := mul_wide _ _ (hl 2) (hr 2) (by omega)
  obtain ⟨xy, xyr, xyv, xyb⟩ := add_wide _ _ xb yb (by omega)
  obtain ⟨out, run, value, bound⟩ := add_wide _ _ xyb zb (by omega)
  exact ⟨out, by simp only [dot, read_x, read_y, read_z, lift, xr, yr, zr, xyr, run, bind_tc_ok],
    by simp only [rowDot, decode64, value, xyv, xv, yv, zv], bound.trans (by omega)⟩

/-- Values and index reads for a native row and its three directional neighbors. -/
theorem RowsAt.neighborhood {layout : Layout} {α β : Type} {rows : Slice α} {decode : α → β}
    {bounded : α → Prop} {field : Site layout → β} (h : RowsAt rows decode bounded field)
    {q : Site layout} {i : Usize} (hi : i.val = (index layout q).val)
    (adjacent : Fin 3 → Site layout) (ids : Row Usize)
    (addresses : ∀ j, (component ids j).val = (index layout (adjacent j)).val) :
    ∃ (c : α) (n : Fin 3 → α), rows.index_usize i = ok c ∧
      (∀ j, rows.index_usize (component ids j) = ok (n j)) ∧
      decode c = field q ∧ (∀ j, decode (n j) = field (adjacent j)) ∧
      bounded c ∧ ∀ j, bounded (n j) := by
  obtain ⟨c, cr, cv, cb⟩ := h.read hi
  choose n nr nv nb using fun j ↦ h.read (addresses j)
  exact ⟨c, n, cr, nr, cv, nv, cb, nb⟩

abbrev forward {layout : Layout} (q : Site layout) (j : Fin 3) : Site layout :=
  axisWrap layout.nx.val layout.ny.val layout.nz.val j q

abbrev backward {layout : Layout} (q : Site layout) (j : Fin 3) : Site layout :=
  (axisWrap layout.nx.val layout.ny.val layout.nz.val j).symm q

end Mhd.NativeCtReplay
