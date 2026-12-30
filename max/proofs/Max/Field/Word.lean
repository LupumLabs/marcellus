import Max.Generated.FieldWordSource
import Max.Field.Frame

/-! A checkpoint is a sequence of little-endian words with cumulative CRC seals. -/

namespace Max.Field.Word

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxFieldWordSource.field.io.crc
open MaxFieldWordSource.field.io.checkpoint.word

set_option autoImplicit false

private theorem bits (c : U64) (b : I32) (lo : 0 ≤ b.val) :
    ∃ out, table_loop0_loop0 c b = ok out := by
  unfold table_loop0_loop0
  rw [loop.eq_1]
  by_cases test : b < 8#i32
  · have hb : b.val < 8 := test
    have low : (c &&& 1#u64).val ≤ 1 := Nat.and_le_right
    have fits : (14514072000185962306#u64 : U64).val * (c &&& 1#u64).val ≤ U64.max := by
      rw [U64.max_eq]
      change 14514072000185962306 * _ ≤ _
      omega
    obtain ⟨p, mul, _⟩ := spec_imp_exists (U64.mul_spec fits)
    have right : (c >>> 1#i32 : Result U64) = ok ⟨c.bv >>> 1⟩ := rfl
    have one : (1#i32 : I32).val = 1 := rfl
    obtain ⟨next, add, hv⟩ := spec_imp_exists
      (I32.add_spec (x := b) (y := 1#i32) (by rw [I32.min_eq]; omega) (by rw [I32.max_eq]; omega))
    obtain ⟨out, tail⟩ := bits (⟨c.bv >>> 1⟩ ^^^ p) next (by omega)
    refine ⟨out, ?_⟩
    simp only [table_loop0_loop0.body, if_pos test, right, lift, bind_tc_ok, mul, add]
    exact tail
  · exact ⟨c, by simp [table_loop0_loop0.body, test]⟩
termination_by 8 - b.val.toNat
decreasing_by omega

private theorem table_rows (t : Array U64 256#usize) (i : Usize) :
    ∃ out, table_loop0 t i = ok out := by
  unfold table_loop0
  rw [loop.eq_1]
  by_cases test : i < t.to_slice.len
  · have hi : i.val < 256 := by simpa using test
    obtain ⟨c, run⟩ := bits (UScalar.cast .U64 i) 0#i32 (by decide)
    obtain ⟨a, set, _⟩ := spec_imp_exists (Array.update_spec t i c (by simpa using hi))
    obtain ⟨next, add, hv⟩ := spec_imp_exists
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change next.val = i.val + 1 at hv
    obtain ⟨out, tail⟩ := table_rows a next
    refine ⟨out, ?_⟩
    simp only [table_loop0.body, lift, bind_tc_ok, if_pos test, run, set, add]
    exact tail
  · exact ⟨t, by simp only [table_loop0.body, lift, bind_tc_ok, if_neg test]⟩
termination_by 256 - i.val
decreasing_by omega

private theorem table_total : ∃ t, TABLE = ok t := by
  unfold TABLE table
  exact table_rows _ _

theorem little_endian (w : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes w) = w := by
  rw [UScalar.eq_equiv]
  change (BitVec.fromLEBytes (List.map U8.bv (w.bv.toLEBytes.map UScalar.mk))).toNat = w.bv.toNat
  have idmap : U8.bv ∘ (UScalar.mk (ty := .U8)) = id := rfl
  rw [List.map_map, idmap, List.map_id, BitVec.fromLEBytes_toLEBytes (w := 64) (by decide)]
  rfl

private theorem add_bytes (s : Slice U8) (i : Nat) (c : U64) :
    ∃ out, Crc64.add_loop ⟨s, i⟩ c = ok out := by
  unfold Crc64.add_loop
  rw [loop.eq_1]
  by_cases test : i < s.len
  · obtain ⟨t, run⟩ := table_total
    let byte := UScalar.cast .U8 c ^^^ s[i]
    let j := core.convert.num.FromUsizeU8.from byte
    have hj : j.val < t.length := by
      have hb : byte.val < 256 := byte.hmax
      simpa [j] using hb
    obtain ⟨w, hit, _⟩ := spec_imp_exists (Array.index_usize_spec t j hj)
    have shift : (c >>> 8#i32 : Result U64) = ok ⟨c.bv >>> 8⟩ := rfl
    obtain ⟨out, tail⟩ := add_bytes s (i + 1) (w ^^^ ⟨c.bv >>> 8⟩)
    refine ⟨out, ?_⟩
    have step : Crc64.add_loop.body ⟨s,i⟩ c =
        ok (cont (⟨s,i+1⟩, w ^^^ ⟨c.bv >>> 8⟩)) := by
      simp only [Crc64.add_loop.body, core.slice.iter.IteratorSliceIter.next,
        dif_pos test, bind_tc_ok, run, lift, shift]
      change (do
        let x ← t.index_usize j
        ok (cont (⟨s,i+1⟩, x ^^^ (⟨c.bv >>> 8⟩ : U64))) :
          Result (ControlFlow (core.slice.iter.Iter U8 × U64) U64)) = _
      rw [hit, bind_tc_ok]
    simp only [step]
    exact tail
  · refine ⟨c, ?_⟩
    simp only [Crc64.add_loop.body, core.slice.iter.IteratorSliceIter.next,
      dif_neg test, bind_tc_ok]
    rfl
termination_by s.len.val - i
decreasing_by omega

abbrev Bytes := Array U8 8#usize

theorem word_roundtrip (c w : U64) :
    ∃ next, encode c w = ok (core.num.U64.to_le_bytes w, next) ∧
      decode c (core.num.U64.to_le_bytes w) = ok (w, next) := by
  obtain ⟨next, run⟩ := add_bytes (core.num.U64.to_le_bytes w).to_slice 0 c
  have add : Crc64.add c (core.num.U64.to_le_bytes w).to_slice = ok next := run
  exact ⟨next, by simp only [encode, lift, bind_tc_ok, add],
    by simp only [decode, lift, bind_tc_ok, add, little_endian]⟩

theorem seal_exact (c : U64) (bytes : Bytes) :
    accepts c bytes = ok true ↔ core.num.U64.from_le_bytes bytes = ~~~c := by
  simp [accepts, Crc64.sum, lift]

theorem seal_roundtrip (c : U64) :
    ∃ bytes, «seal» c = ok bytes ∧ accepts c bytes = ok true := by
  exact ⟨core.num.U64.to_le_bytes (~~~c), rfl, (seal_exact _ _).mpr (little_endian _)⟩

/-- The stream model assumes successful I/O of complete eight-byte words. -/
def writeBlock : List U64 → U64 → Result (List Bytes × U64)
  | [], c => do
    let check ← «seal» c
    ok ([check], c)
  | w :: ws, c => do
    let (b, next) ← encode c w
    let (rest, last) ← writeBlock ws next
    ok (b :: rest, last)

/-- The count excludes the seal. A short block or mismatched seal is refused. -/
def readBlock : Nat → U64 → List Bytes → Result (Option (List U64 × U64 × List Bytes))
  | _, _, [] => ok none
  | 0, c, b :: rest => do
    let good ← accepts c b
    ok (if good then some ([], c, rest) else none)
  | n + 1, c, b :: rest => do
    let (w, next) ← decode c b
    let out ← readBlock n next rest
    ok (out.map fun (ws, last, tail) => (w :: ws, last, tail))

theorem block_roundtrip (ws : List U64) (c : U64) :
    ∃ wire last, writeBlock ws c = ok (wire, last) ∧
      wire.length = ws.length + 1 ∧
      ∀ suffix, readBlock ws.length c (wire ++ suffix) = ok (some (ws, last, suffix)) := by
  induction ws generalizing c with
  | nil =>
    obtain ⟨b, emit, check⟩ := seal_roundtrip c
    exact ⟨[b], c, by simp only [writeBlock, emit, bind_tc_ok], rfl,
      fun suffix => by simp [readBlock, check]⟩
  | cons w ws ih =>
    obtain ⟨next, enc, dec⟩ := word_roundtrip c w
    obtain ⟨rest, last, wr, size, rd⟩ := ih next
    refine ⟨core.num.U64.to_le_bytes w :: rest, last, ?_, by simp [size], fun suffix => ?_⟩
    · simp [writeBlock, enc, wr]
    · simp [readBlock, dec, rd]

/-- Each seal covers every earlier data word, even across an empty section. -/
theorem frame_roundtrip (header media fields : List U64) (c : U64)
    (d materials : Usize) (edges faces : Array Usize 3#usize)
    (hh : header.length = 9 + 3*d.val) (hm : media.length = 3*materials.val)
    (hf : fields.length = Frame.count edges + Frame.count faces) :
    ∃ h m f a b z, writeBlock header c = ok (h, a) ∧ writeBlock media a = ok (m, b) ∧
      writeBlock fields b = ok (f, z) ∧
      (∀ found, MaxFieldFrameSource.field.io.checkpoint.frame.length_mismatch
        d materials edges faces found = ok none ↔ 8 * (h ++ m ++ f).length = found.val) ∧
      readBlock header.length c (h ++ m ++ f) = ok (some (header, a, m ++ f)) ∧
      readBlock media.length a (m ++ f) = ok (some (media, b, f)) ∧
      readBlock fields.length b f = ok (some (fields, z, [])) := by
  obtain ⟨h, a, wh, lh, rh⟩ := block_roundtrip header c
  obtain ⟨m, b, wm, lm, rm⟩ := block_roundtrip media a
  obtain ⟨f, z, wf, lf, rf⟩ := block_roundtrip fields b
  refine ⟨h, m, f, a, b, z, wh, wm, wf, ?_, by rw [List.append_assoc, rh], rm f, ?_⟩
  · intro found
    rw [Frame.admits_iff]
    simp only [List.length_append, Frame.bytes]
    omega
  · simpa using rf []

end Max.Field.Word
