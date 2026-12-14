import Max.Arithmetic.BinaryDotRefinement

/-! Refinement of the full inverse verifier, including both padding checks. -/

namespace Max.Arithmetic.BinaryDot

open Aeneas Aeneas.Std Result ControlFlow WP MaxArithClosureSource CertVerdict

set_option autoImplicit false

def word (a : Slice U128) (i : ℕ) := a.val[i]?.getD 0#u128

private theorem index (a : Slice U128) (i : Usize) (h : i.val < a.length) :
    a.index_usize i = ok (word a i.val) := by
  simp [word, Slice.index_usize, List.getElem?_eq_getElem h]

private lemma eq_val {ty : UScalarTy} (x y : UScalar ty) : x = y ↔ x.val = y.val :=
  ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩

private lemma suffix {P : ℕ → Prop} {i j n : ℕ} (hj : j = i + 1) (hi : i < n) :
    (∀ k, i ≤ k → k < n → P k) ↔ P i ∧ ∀ k, j ≤ k → k < n → P k := by
  constructor
  · exact fun h => ⟨h i le_rfl hi, fun k hk => h k (by omega)⟩
  · rintro ⟨h, t⟩ k hk hn
    rcases hk.eq_or_lt with rfl | lt
    · exact h
    exact t k (by omega) hn

def cell (x : U128) (c : Slice U128) (i j : ℕ) :=
  dyadic.binary_dot x (word c j) = ok (decide (i = j))

private lemma row_loop (x : U128) (c : Slice U128) (i : Usize) (v : Bool) (j : Usize) :
    ∃ b, dyadic.inverse_row_loop x c i v j = ok b ∧
      (b = true ↔ v = true ∧ ∀ k, j.val ≤ k → k < c.length → cell x c i.val k) := by
  by_cases h : j.val < c.length
  · obtain ⟨u, hu, _⟩ := spec x (word c j.val)
    obtain ⟨t, ht, tv⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
      ((Nat.succ_le_of_lt h).trans c.length_ineq))
    change t.val = j.val + 1 at tv
    obtain ⟨b, hb, iff⟩ := row_loop x c i (v && (u == decide (i = j))) t
    refine ⟨b, ?_, ?_⟩
    · change loop _ (v, j) = _
      rw [loop.eq_1]
      simp only [dyadic.inverse_row_loop.body, UScalar.lt_equiv, Slice.len_val, h, if_true,
        index c j h, hu, bind_tc_ok, ht]
      rw [show decide ((u = true) = (i = j)) = (u == decide (i = j)) by
        by_cases he : i = j <;> cases u <;> simp [he]]
      exact hb
    · rw [iff, suffix tv h]
      simp only [Bool.and_eq_true, beq_iff_eq, cell, hu, Result.ok.injEq, eq_val i j, and_assoc]
  · refine ⟨v, ?_, ⟨fun hv => ⟨hv, fun k hk hn => by omega⟩, And.left⟩⟩
    change loop _ (v, j) = _
    rw [loop.eq_1]
    simp only [dyadic.inverse_row_loop.body, UScalar.lt_equiv, Slice.len_val, h, if_false]
termination_by c.length - j.val
decreasing_by omega

private lemma fits (x : U128) (n : Usize) (hn : n.val ≤ 128) :
    ∃ b, dyadic.fits_width x n = ok b ∧
      (b = true ↔ n.val = 128 ∨ x.val >>> n.val = 0) := by
  have h : n = 128#usize ↔ n.val = 128 := eq_val _ _
  simp only [dyadic.fits_width, h]
  rcases hn.eq_or_lt with e | lt
  · exact ⟨true, if_pos e, iff_of_true rfl (.inl e)⟩
  obtain ⟨u, hu, uv, _⟩ := spec_imp_exists (U128.ShiftRight_spec x n lt)
  rw [if_neg lt.ne, hu, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [decide_eq_true_eq, eq_val, uv, lt.ne, false_or]
  rfl

def Valid (r c : Slice U128) (i : ℕ) : Prop :=
  (r.length = 128 ∨ (word r i ||| word c i).val >>> r.length = 0) ∧
    ∀ k, k < c.length → cell (word r i) c i k

private lemma outer (r c : Slice U128) (v : Bool) (i : Usize)
    (h : r.length = c.length) (hn : r.length ≤ 128) :
    ∃ b, dyadic.verify_binary_inverse_loop r c r.len v i = ok b ∧
      (b = true ↔ v = true ∧ ∀ k, i.val ≤ k → k < r.length → Valid r c k) := by
  by_cases hi : i.val < r.length
  · obtain ⟨p, hp, pp⟩ := fits (word r i.val ||| word c i.val) r.len hn
    obtain ⟨b, hb, bp⟩ := row_loop (word r i.val) c i true 0#usize
    obtain ⟨t, ht, tv⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
      ((Nat.succ_le_of_lt hi).trans r.length_ineq))
    change t.val = i.val + 1 at tv
    obtain ⟨w, hw, iff⟩ := outer r c (v && p && b) t h hn
    refine ⟨w, ?_, ?_⟩
    · change loop _ (v, i) = _
      rw [loop.eq_1]
      simp only [dyadic.verify_binary_inverse_loop.body, UScalar.lt_equiv, Slice.len_val,
        hi, if_true, index r i hi, index c i (hi.trans_eq h), lift, bind_tc_ok, hp,
        dyadic.inverse_row, hb, ht]
      exact hw
    · rw [iff, suffix tv hi]
      simp only [Bool.and_eq_true, pp, bp, Slice.len_val, true_and, Valid, and_assoc,
        show (0#usize).val = 0 by rfl, Nat.zero_le, forall_const]
  · refine ⟨v, ?_, ⟨fun hv => ⟨hv, fun k hk hn' => by omega⟩, And.left⟩⟩
    change loop _ (v, i) = _
    rw [loop.eq_1]
    simp only [dyadic.verify_binary_inverse_loop.body, UScalar.lt_equiv, Slice.len_val, hi, if_false]
termination_by r.length - i.val
decreasing_by omega

/-- Exact verdict on all inputs. Padding checks cannot be satisfied by moving
a pivot into an unused coordinate. -/
theorem verify_spec (r c : Slice U128) :
    ∃ v, dyadic.verify_binary_inverse r c = ok v ∧
      (v = Accept () ↔ 0 < r.length ∧ r.length = c.length ∧ r.length ≤ 128 ∧
        ∀ i, i < r.length → Valid r c i) ∧
      (v = Overflow ↔ r.length = c.length ∧ 128 < r.length) := by
  have hz : r.len = 0#usize ↔ r.length = 0 := eq_val _ _
  have he : r.len ≠ c.len ↔ r.length ≠ c.length := not_congr (eq_val _ _)
  have hl : r.len > 128#usize ↔ r.length > 128 := UScalar.lt_equiv _ _
  simp only [dyadic.verify_binary_inverse, hz, bne_iff_ne, he, hl]
  by_cases h : r.length = 0
  · simp [h]
  rw [if_neg h]
  by_cases hh : r.length = c.length
  case neg => simp [hh]
  rw [if_neg (not_not.mpr hh)]
  by_cases hn : r.length > 128
  · rw [if_pos hn]
    exact ⟨Overflow, rfl, ⟨by simp, fun a => (hn.not_ge a.2.2.1).elim⟩,
      iff_of_true rfl ⟨hh, hn⟩⟩
  rw [if_neg hn]
  obtain ⟨b, hb, iff⟩ := outer r c true 0#usize hh (le_of_not_gt hn)
  rw [hb, bind_tc_ok]
  simp only [show (0#usize).val = 0 by rfl, Nat.zero_le, forall_const, true_and] at iff
  simp only [and_iff_right (Nat.pos_of_ne_zero h), and_iff_right hh, and_iff_right (le_of_not_gt hn)]
  rw [← iff]
  cases b <;> simp [show ¬128 < r.val.length from hn]

variable {n : ℕ}

/-- The caller binds just the low n bits to its integer lift. The captured
verifier itself checks width and zero padding. -/
def Accepted (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ r c : Slice U128, r.length = n ∧
    (∀ i j, bit (word r i.val) j.val = (A i j : ZMod 2)) ∧
    dyadic.verify_binary_inverse r c = ok (Accept ())

theorem Accepted.odd {A : Matrix (Fin n) (Fin n) ℤ} (h : Accepted A) : Odd A.det := by
  obtain ⟨r, c, rfl, rep, acc⟩ := h
  obtain ⟨v, hv, iff, _⟩ := verify_spec r c
  rw [acc] at hv
  cases hv
  obtain ⟨_, len, le, all⟩ := iff.mp rfl
  apply InverseCheck.odd
  refine ⟨fun i => word r i.val, fun i => word c i.val, fun i => ⟨le, rep i, ?_⟩, ?_⟩
  · intro k hk h128
    rcases (all _ i.isLt).1 with eq | pad
    · omega
    have ht := congrArg (fun a : ℕ => a.testBit (k - r.length)) pad
    simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le hk, UScalar.val_or, Nat.testBit_or,
      Nat.zero_testBit, Bool.or_eq_false_iff] at ht
    simp [bit, ht.1]
  · intro i j
    have e := (all _ i.isLt).2 j.val (j.isLt.trans_eq len)
    simpa only [cell, Fin.ext_iff] using e

#print axioms verify_spec
#print axioms Accepted.odd

end Max.Arithmetic.BinaryDot
