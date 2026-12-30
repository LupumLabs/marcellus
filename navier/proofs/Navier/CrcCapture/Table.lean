import Navier.CrcCapture.Funs

/-! The CRC-64/XZ table implements eight reflected ECMA-182 bit steps. -/

namespace Navier.CrcCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierCrcCapture crc

set_option autoImplicit false

def bit (x : BitVec 64) : BitVec 64 :=
  (x >>> 1) ^^^ (if x.getLsbD 0 then 0xc96c5795d7870f42 else 0)

private theorem feedback (x : U64) :
    14514072000185962306#u64 * (x &&& 1#u64) ⦃ y =>
      y.bv = if x.bv.getLsbD 0 then 0xc96c5795d7870f42 else 0 ⦄ := by
  have mask : (x &&& 1#u64) = if x.bv.getLsbD 0 then 1#u64 else 0#u64 := by
    apply UScalar.eq_of_val_eq
    change (x.bv &&& 1#64).toNat = _
    rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
    cases x.bv.getLsbD 0 <;> rfl
  rw [mask]
  by_cases b : x.bv.getLsbD 0
  · simp only [if_pos b]; rfl
  · simp only [if_neg b]; rfl

private theorem entry_spec (x : U64) :
    table_loop0_loop0 x 0#i32 ⦃ y => y.bv = bit^[8] x.bv ⦄ := by
  unfold table_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun state : U64 × I32 => 8 - state.2.val.toNat)
    (inv := fun state => 0 ≤ state.2.val ∧ state.2.val ≤ 8 ∧
      bit^[8 - state.2.val.toNat] state.1.bv = bit^[8] x.bv)
  · rintro ⟨v, i⟩ ⟨nonneg, bound, eq⟩
    dsimp only at nonneg bound eq ⊢
    by_cases active : i < 8#i32
    · obtain ⟨s, shift, _, hs⟩ := spec_imp_exists
        (U64.ShiftRight_IScalar_spec v 1#i32 (by decide) (by decide))
      obtain ⟨p, mul, hp⟩ := spec_imp_exists (feedback v)
      obtain ⟨j, add, hj⟩ := spec_imp_exists
        (I32.add_spec (x := i) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      simp only [table_loop0_loop0.body, if_pos active, shift, lift, bind_tc_ok, mul, add, spec_ok]
      change i.val < 8 at active
      change j.val = i.val + 1 at hj
      change s.bv = v.bv >>> 1 at hs
      have dec : 8 - i.val.toNat = (8 - j.val.toNat).succ := by omega
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [dec, Function.iterate_succ_apply] at eq
      change bit^[8 - j.val.toNat] (s.bv ^^^ p.bv) = _
      rw [hs, hp]
      exact eq
    · have finish : i.val.toNat = 8 := by
        change ¬i.val < 8 at active
        omega
      simpa only [table_loop0_loop0.body, if_neg active, spec_ok, finish,
        Nat.sub_self, Function.iterate_zero_apply] using eq
  · dsimp only
    exact ⟨by decide, by decide, rfl⟩

abbrev Table := Std.Array U64 256#usize

def CorrectBelow (a : Table) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < n → ∀ hi : i < a.val.length, a.val[i].bv = bit^[8] (BitVec.ofNat 64 i)

/-- The generated table is total and correct for every possible byte. -/
theorem table_spec : crc.TABLE ⦃ a => CorrectBelow a 256 ⦄ := by
  unfold crc.TABLE crc.table table_loop0
  apply loop.spec_decr_nat
    (measure := fun state : Table × Usize => 256 - state.2.val)
    (inv := fun state => state.2.val ≤ 256 ∧ CorrectBelow state.1 state.2.val)
  · rintro ⟨a, i⟩ ⟨bound, correct⟩
    dsimp only at bound correct ⊢
    have len : (Array.to_slice a).len.val = 256 := by simp
    simp only [table_loop0.body, lift, bind_tc_ok]
    split_ifs with active
    · have inside : i.val < 256 := lt_of_lt_of_eq active len
      obtain ⟨v, call, hv⟩ := spec_imp_exists (entry_spec (UScalar.cast .U64 i))
      obtain ⟨next, update, rfl⟩ := spec_imp_exists
        (Array.update_spec a i v (by simpa using inside))
      obtain ⟨j, add, hj⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at hj
      simp only [call, update, add, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk h
      change ((a.val.set i.val v)[k]'h).bv = bit^[8] (BitVec.ofNat 64 k)
      rw [List.getElem_set]
      split_ifs with same
      · subst k
        rw [hv]
        exact congrArg (bit^[8]) (BitVec.ofNat_toNat 64 i.bv).symm
      · exact correct k (by omega) _
    · have stop : 256 ≤ i.val := len ▸ (show (Array.to_slice a).len.val ≤ i.val from
        le_of_not_gt active)
      rw [le_antisymm bound stop] at correct
      exact correct
  · exact ⟨by decide, fun _ h => False.elim ((Nat.not_lt_zero _) h)⟩

end Navier.CrcCapture
