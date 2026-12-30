import Max.Field.Word

/-! Canonical streams for the declared lengths of the three checkpoint sections. -/

namespace Max.Field.Word

open Aeneas Aeneas.Std Result
open MaxFieldWordSource.field.io.checkpoint.word

set_option autoImplicit false

private theorem bytes_inverse (l : List Byte) (h : 8 * l.length = 64) :
    ((BitVec.fromLEBytes l).cast h).toLEBytes = l := by
  apply List.ext_getElem
  · rw [BitVec.toLEBytes_length]
    omega
  · intro i hi hj
    apply (Byte.eq_iff ..).mpr
    intro j hbit
    rw [List.Inhabited_getElem_eq_getElem! _ _ hi, List.Inhabited_getElem_eq_getElem! _ _ hj,
      BitVec.toLEBytes_getElem!_testBit _ _ _ hbit, BitVec.getElem!_cast,
      BitVec.fromLEBytes_getElem!]
    rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

theorem bytes_roundtrip (b : Bytes) :
    core.num.U64.to_le_bytes (core.num.U64.from_le_bytes b) = b := by
  apply Subtype.ext
  change (((BitVec.fromLEBytes (b.val.map U8.bv)).cast (by simp) : BitVec 64).toLEBytes.map
    (UScalar.mk (ty := .U8))) = b.val
  have idmap : UScalar.mk (ty := .U8) ∘ U8.bv = id := rfl
  rw [bytes_inverse, List.map_map, idmap, List.map_id]

private theorem decode_encode (c : U64) (b : Bytes) :
    ∃ w next, decode c b = ok (w, next) ∧ encode c w = ok (b, next) := by
  obtain ⟨next, enc, dec⟩ := word_roundtrip c (core.num.U64.from_le_bytes b)
  rw [bytes_roundtrip] at enc dec
  exact ⟨_, next, dec, enc⟩

theorem accepts_iff (c : U64) (b : Bytes) :
    accepts c b = ok true ↔ «seal» c = ok b := by
  rw [seal_exact]
  change _ ↔ ok (core.num.U64.to_le_bytes (~~~ c)) = ok b
  rw [Result.ok.injEq]
  constructor
  · intro h
    rw [← h, bytes_roundtrip]
  · rintro rfl
    exact little_endian _

theorem read_total (n : Nat) (c : U64) (wire : List Bytes) :
    ∃ out, readBlock n c wire = ok out := by
  induction n generalizing c wire with
  | zero =>
    cases wire with
    | nil => exact ⟨none, rfl⟩
    | cons => exact ⟨_, rfl⟩
  | succ n ih =>
    cases wire with
    | nil => exact ⟨none, rfl⟩
    | cons b bs =>
      obtain ⟨w, next, dec, _⟩ := decode_encode c b
      obtain ⟨out, read⟩ := ih next bs
      simp [readBlock, dec, read]

theorem block_prefix {n : Nat} {c last : U64} {wire suffix : List Bytes} {ws : List U64}
    (hit : readBlock n c wire = ok (some (ws, last, suffix))) :
    ws.length = n ∧ ∃ pre, writeBlock ws c = ok (pre, last) ∧ wire = pre ++ suffix := by
  induction n generalizing c wire ws with
  | zero =>
    cases wire with
    | nil => simp [readBlock] at hit
    | cons b bs =>
      by_cases test : core.num.U64.from_le_bytes b = ~~~c
      · have accepted := (seal_exact c b).mpr test
        have emit := (accepts_iff c b).mp accepted
        simp [readBlock, accepted] at hit
        obtain ⟨rfl, rfl, rfl⟩ := hit
        exact ⟨rfl, [b], by simp [writeBlock, emit], rfl⟩
      · simp [readBlock, accepts, MaxFieldWordSource.field.io.crc.Crc64.sum, lift, test] at hit
  | succ n ih =>
    cases wire with
    | nil => simp [readBlock] at hit
    | cons b bs =>
      obtain ⟨w, next, dec, enc⟩ := decode_encode c b
      obtain ⟨out, rd⟩ := read_total n next bs
      cases out with
      | none => simp [readBlock, dec, rd] at hit
      | some tuple =>
        obtain ⟨rest, state, tail⟩ := tuple
        simp [readBlock, dec, rd] at hit
        obtain ⟨rfl, rfl, rfl⟩ := hit
        obtain ⟨size, pre, wr, rfl⟩ := ih rd
        exact ⟨by simp [size], b :: pre, by simp [writeBlock, enc, wr], rfl⟩

/-- Consume exactly the declared words and the three cumulative seals. -/
def readFrame (nh nm nf : Nat) (c : U64) (wire : List Bytes) :
    Result (Option (List U64 × List U64 × List U64)) := do
  let h ← readBlock nh c wire
  match h with
  | none => ok none
  | some (header, a, rest) => do
    let m ← readBlock nm a rest
    match m with
    | none => ok none
    | some (media, b, last) => do
      let f ← readBlock nf b last
      match f with
      | some (fields, _, []) => ok (some (header, media, fields))
      | _ => ok none

theorem readFrame_total (nh nm nf : Nat) (c : U64) (wire : List Bytes) :
    ∃ out, readFrame nh nm nf c wire = ok out := by
  obtain ⟨_|⟨header, a, rest⟩, rh⟩ := read_total nh c wire
  · simp [readFrame, rh]
  obtain ⟨_|⟨media, b, last⟩, rm⟩ := read_total nm a rest
  · simp [readFrame, rh, rm]
  obtain ⟨_|⟨fields, z, _|⟨extra, tail⟩⟩, rf⟩ := read_total nf b last <;>
    simp [readFrame, rh, rm, rf]

private theorem emitted {ws : List U64} {c last : U64} {wire : List Bytes}
    (wr : writeBlock ws c = ok (wire, last)) :
    wire.length = ws.length + 1 ∧
      ∀ suffix, readBlock ws.length c (wire ++ suffix) = ok (some (ws, last, suffix)) := by
  obtain ⟨_, _, emit, size, read⟩ := block_roundtrip ws c
  simp [wr] at emit
  obtain ⟨rfl, rfl⟩ := emit
  exact ⟨size, read⟩

/-- Acceptance is equivalent to the exact output of the three writers,
including the byte order of every word and the value of every seal. -/
theorem frame_accepted_iff (nh nm nf : Nat) (c : U64) (wire : List Bytes)
    (header media fields : List U64) :
    readFrame nh nm nf c wire = ok (some (header, media, fields)) ↔
      header.length = nh ∧ media.length = nm ∧ fields.length = nf ∧
      ∃ h m f a b z, writeBlock header c = ok (h, a) ∧ writeBlock media a = ok (m, b) ∧
        writeBlock fields b = ok (f, z) ∧ wire = h ++ m ++ f := by
  constructor
  · intro hit
    obtain ⟨_|⟨h, a, rest⟩, rh⟩ := read_total nh c wire
    · simp [readFrame, rh] at hit
    obtain ⟨_|⟨m, b, last⟩, rm⟩ := read_total nm a rest
    · simp [readFrame, rh, rm] at hit
    obtain ⟨_|⟨f, z, _|⟨extra, tail⟩⟩, rf⟩ := read_total nf b last <;>
      simp [readFrame, rh, rm, rf] at hit
    obtain ⟨rfl, rfl, rfl⟩ := hit
    obtain ⟨lh, hp, wh, rfl⟩ := block_prefix rh
    obtain ⟨lm, mp, wm, rfl⟩ := block_prefix rm
    obtain ⟨lf, fp, wf, rfl⟩ := block_prefix rf
    exact ⟨lh, lm, lf, hp, mp, fp, a, b, z, wh, wm, wf, by simp⟩
  · rintro ⟨rfl, rfl, rfl, h, m, f, a, b, z, wh, wm, wf, rfl⟩
    have endBlock := (emitted wf).2 []
    rw [List.append_nil] at endBlock
    simp [readFrame, (emitted wh).2, (emitted wm).2, endBlock]

/-- Includes truncation at a whole-word boundary and trailing complete words. -/
theorem reject_length (nh nm nf : Nat) (c : U64) (wire : List Bytes)
    (wrong : wire.length ≠ nh + nm + nf + 3) :
    readFrame nh nm nf c wire = ok none := by
  obtain ⟨_|⟨header, media, fields⟩, read⟩ := readFrame_total nh nm nf c wire
  · exact read
  obtain ⟨rfl, rfl, rfl, h, m, f, a, b, z, wh, wm, wf, rfl⟩ :=
    (frame_accepted_iff ..).mp read
  simp only [List.length_append, (emitted wh).1, (emitted wm).1, (emitted wf).1] at wrong
  omega

/-- The early file size check cannot reject a well-framed stream.
The counts come from the admitted grid and component mask. -/
theorem mismatch_refused (d media : Usize) (edges faces : Array Usize 3#usize)
    (found c : U64) (wire : List Bytes) (size : 8 * wire.length = found.val)
    (mismatch : MaxFieldFrameSource.field.io.checkpoint.frame.length_mismatch
      d media edges faces found ≠ ok none) :
    readFrame (9 + 3*d.val) (3*media.val) (Frame.count edges + Frame.count faces)
      c wire = ok none := by
  apply reject_length
  intro equal
  apply mismatch
  rw [Frame.admits_iff, Frame.bytes]
  omega

end Max.Field.Word

/-- info: 'Max.Field.Word.frame_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Word.frame_roundtrip

/-- info: 'Max.Field.Word.frame_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Word.frame_accepted_iff

/-- info: 'Max.Field.Word.mismatch_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Word.mismatch_refused
