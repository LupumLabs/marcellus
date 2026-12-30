import Navier.CrcCapture.Table

/-! Agreement with bit-at-a-time CRC-64/XZ over arbitrary chunks. -/

namespace Navier.CrcCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierCrcCapture crc

set_option autoImplicit false

def byte (state : BitVec 64) (input : U8) : BitVec 64 :=
  bit^[8] (state ^^^ input.bv.setWidth 64)

def checksum (xs : List U8) : BitVec 64 :=
  ~~~(xs.foldl byte (~~~0))

/-- Equal low bits give identical feedback until all those bits have shifted out. -/
private theorem high (n : ℕ) (x y : BitVec 64)
    (low : ∀ i < n, (x ^^^ y).getLsbD i = false) :
    bit^[n] x ^^^ bit^[n] y = (x ^^^ y) >>> n := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have same : x.getLsbD 0 = y.getLsbD 0 := by
      simpa using low 0 (by omega)
    have next : bit x ^^^ bit y = (x ^^^ y) >>> 1 := by
      rw [bit, bit, same, BitVec.ushiftRight_xor_distrib]
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_xor]
      generalize (x >>> 1).getLsbD i = a
      generalize (y >>> 1).getLsbD i = b
      generalize (if y.getLsbD 0 then (0xc96c5795d7870f42 : BitVec 64) else 0).getLsbD i = c
      cases a <;> cases b <;> cases c <;> rfl
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih _ _ (by
      intro i lt
      rw [next, BitVec.getLsbD_ushiftRight]
      exact low _ (by omega)), next]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, ← Nat.shiftRight_add, Nat.add_comm 1]

private theorem lookup_eq (x : U64) (b : U8) :
    bit^[8] (BitVec.ofNat 64 (UScalar.cast .U8 x ^^^ b).val) ^^^ (x.bv >>> 8) =
      byte x.bv b := by
  let w : BitVec 64 := (x.bv.setWidth 8 ^^^ b.bv).setWidth 64
  let z := x.bv ^^^ b.bv.setWidth 64
  have widen : BitVec.ofNat 64 (UScalar.cast .U8 x ^^^ b).val = w :=
    BitVec.ofNat_toNat 64 (x.bv.setWidth 8 ^^^ b.bv)
  have low : ∀ i < 8, (w ^^^ z).getLsbD i = false := by
    intro i hi
    have bound : i < 64 := by omega
    simp [w, z, hi, bound]
  have rest : (w ^^^ z) >>> 8 = x.bv >>> 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [w, z, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  rw [widen, ← rest, ← high 8 w z low, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rfl

private def update (x : U64) (b : U8) : Result U64 := do
  let a ← crc.TABLE
  let t ← Array.index_usize a (core.convert.num.FromUsizeU8.from (UScalar.cast .U8 x ^^^ b))
  let r ← x >>> 8#i32
  ok (t ^^^ r)

private theorem read_entry (x : U64) (b : U8) :
    update x b ⦃ y => y.bv = byte x.bv b ⦄ := by
  unfold update
  let k := UScalar.cast .U8 x ^^^ b
  let i := core.convert.num.FromUsizeU8.from k
  have eq : i.val = k.val := core.convert.num.FromUsizeU8.from_val_eq k
  have small : i.val < 256 := by rw [eq]; scalar_tac
  obtain ⟨a, table, correct⟩ := spec_imp_exists table_spec
  obtain ⟨t, index, ht⟩ := spec_imp_exists
    (Array.index_usize_spec a i (by simpa using small))
  obtain ⟨r, shift, _, hr⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec x 8#i32 (by decide) (by decide))
  simp only [table, bind_tc_ok, show core.convert.num.FromUsizeU8.from
    (UScalar.cast .U8 x ^^^ b) = i from rfl, index, shift, spec_ok]
  change t.bv ^^^ r.bv = _
  change r.bv = x.bv >>> 8 at hr
  rw [ht, correct i.val small, eq, hr]
  exact lookup_eq x b

/-- The captured slice iterator consumes exactly one byte at a time, in order. -/
theorem add_spec (state : U64) (xs : Slice U8) :
    Crc64.add state xs ⦃ y => y.bv = xs.val.foldl byte state.bv ⦄ := by
  simp only [Crc64.add, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, Crc64.add_loop]
  apply loop.spec_decr_nat
    (measure := fun s : core.slice.iter.Iter U8 × U64 => xs.val.length - s.1.i)
    (inv := fun s => s.1.slice = xs ∧ s.1.i ≤ xs.val.length ∧
      s.2.bv = (xs.val.take s.1.i).foldl byte state.bv)
  · rintro ⟨⟨slice, i⟩, x⟩ ⟨same, bound, before⟩
    dsimp only at same bound before ⊢
    simp only [same]
    by_cases active : i < xs.val.length
    · have live : i < xs.len.val := active
      obtain ⟨y, call, hy⟩ := spec_imp_exists (read_entry x xs.val[i])
      have body : Crc64.add_loop.body ⟨xs, i⟩ x = ok (cont (⟨xs, i + 1⟩, y)) := by
        have bind := congrArg (fun u : Result U64 =>
          u >>= fun v => ok (cont (α := core.slice.iter.Iter U8 × U64)
            (β := U64) (⟨xs, i + 1⟩, v))) call
        simp! only [Crc64.add_loop.body, core.slice.iter.IteratorSliceIter.next, dif_pos live,
          update, bind_assoc, bind_tc_ok, lift] at bind ⊢
        exact bind
      simp only [body, spec_ok]
      refine ⟨⟨trivial, active, ?_⟩, by omega⟩
      rw [List.take_succ_eq_append_getElem active, List.foldl_append, hy, before]
      rfl
    · have done : ¬i < xs.len.val := active
      simp! only [Crc64.add_loop.body, core.slice.iter.IteratorSliceIter.next,
        dif_neg done, bind_tc_ok, spec_ok]
      rwa [List.take_of_length_le (by omega)] at before
  · exact ⟨rfl, Nat.zero_le _, rfl⟩

theorem accepts_spec (xs ys : Slice U8) (word : U64) :
    (do let first ← Crc64.add Crc64.EMPTY xs
        let last ← Crc64.add first ys
        Crc64.accepts last word) ⦃ verdict =>
      verdict = true ↔ checksum (xs.val ++ ys.val) = word.bv ⦄ := by
  obtain ⟨x, left, hx⟩ := spec_imp_exists (add_spec Crc64.EMPTY xs)
  obtain ⟨y, right, hy⟩ := spec_imp_exists (add_spec x ys)
  have seed : Crc64.EMPTY.bv = ~~~(0 : BitVec 64) := by unfold Crc64.EMPTY; rfl
  rw [seed] at hx
  simp only [left, right, Crc64.accepts, Crc64.sum, bind_tc_ok, spec_ok, decide_eq_true_eq,
    checksum, List.foldl_append, ← hx, ← hy]
  constructor
  · intro eq
    exact congrArg UScalar.bv eq
  · intro eq
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat eq)

end Navier.CrcCapture
