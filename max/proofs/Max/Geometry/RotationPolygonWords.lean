import Max.Geometry.RotationPolygonWordsAdd

/-! Exact checked multiplication of a 28-limb temporary by a 10-limb certificate word. -/

namespace Max.RotationPolygonWords

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxRotationPolygonSource.rotation_polygon.words
open Digits

set_option autoImplicit false

private theorem product_digit (x d shifted : U32) (carry : U64) (hc : carry.val < radix) :
    ∃ p t s : U64, UScalar.cast .U64 x * UScalar.cast .U64 d = ok p ∧
      p + UScalar.cast .U64 shifted = ok t ∧ t + carry = ok s ∧
      s.val = x.val * d.val + shifted.val + carry.val := by
  have hx := U32.lt_succ_max x
  have hd := U32.lt_succ_max d
  have hs := U32.lt_succ_max shifted
  change carry.val < 4294967296 at hc
  have productBound := Nat.mul_le_mul (show x.val ≤ 4294967295 by omega)
    (show d.val ≤ 4294967295 by omega)
  have pf : (UScalar.cast .U64 x).val * (UScalar.cast .U64 d).val ≤ U64.max := by
    rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq, U64.max_eq]
    omega
  obtain ⟨p, pr, pv⟩ := spec_imp_exists (U64.mul_spec pf)
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at pv
  have tf : p.val + (UScalar.cast .U64 shifted).val ≤ U64.max := by
    rw [U32.cast_U64_val_eq, U64.max_eq]
    omega
  obtain ⟨t, tr, tv⟩ := spec_imp_exists (U64.add_spec tf)
  rw [U32.cast_U64_val_eq] at tv
  have sf : t.val + carry.val ≤ U64.max := by rw [U64.max_eq]; omega
  obtain ⟨s, sr, sv⟩ := spec_imp_exists (U64.add_spec sf)
  exact ⟨p, t, s, pr, tr, sr, by rw [sv, tv, pv]⟩

-- At position i, the carry and the last accumulator digit both have weight radix^i.
private theorem append_loop (x acc : Wide) (d : U32) (a : Std.Array U32 28#usize)
    (carry : U64) (shifted : U32) (i : Usize) (bound : i.val ≤ 28) (small : carry.val < radix)
    (past : low a i.val + radix ^ i.val * (carry.val + shifted.val) =
      low x.limbs i.val * d.val + radix * low acc.limbs i.val) :
    ∃ out c hi, Wide.append_product_loop x acc d a carry shifted i = ok (out, c, hi) ∧
      digitsValue out.val + capacity * (c.val + hi.val) =
        wideValue x * d.val + radix * wideValue acc := by
  by_cases more : i.val < 28
  · let left := digit x.limbs i.val
    let high := digit acc.limbs i.val
    obtain ⟨p, t, s, pr, tr, sr, sv⟩ := product_digit left d shifted carry small
    obtain ⟨r, q, remRun, divRun, split, qSmall⟩ := split_sum s
    let v := UScalar.cast .U32 r
    obtain ⟨j, inc, jv⟩ := increment i more
    have body : Wide.append_product_loop.body x acc d a carry shifted i =
        ok (cont (a.set i v, q, high, j)) := by
      simp only [Wide.append_product_loop.body, if_pos (show i < 28#usize from more),
        index x.limbs i more, index acc.limbs i more, lift, bind_tc_ok,
        ← show left = digit x.limbs i.val from rfl, ← show high = digit acc.limbs i.val from rfl,
        pr, tr, sr, remRun, ← show v = UScalar.cast .U32 r from rfl, update a i v more,
        divRun, inc]
    have limb : v.val + radix * q.val = left.val * d.val + shifted.val + carry.val := split.trans sv
    have nextPast : low (a.set i v) j.val + radix ^ j.val * (q.val + high.val) =
        low x.limbs j.val * d.val + radix * low acc.limbs j.val := by
      rw [jv, low_set_succ a i v more, low_succ x.limbs _ more, low_succ acc.limbs _ more, pow_succ]
      change _ = (low x.limbs i.val + radix ^ i.val * left.val) * d.val +
        radix * (low acc.limbs i.val + radix ^ i.val * high.val)
      linear_combination past + radix ^ i.val * limb
    obtain ⟨out, c, hi, run, value⟩ :=
      append_loop x acc d (a.set i v) q high j (by omega) qSmall nextPast
    refine ⟨out, c, hi, ?_, value⟩
    change loop _ (a, carry, shifted, i) = _
    rw [loop.eq_1]
    simp only [body]
    exact run
  · have finish : i.val = (28#usize : Usize).val := by change i.val = 28; omega
    refine ⟨a, carry, shifted, ?_, ?_⟩
    · change loop _ (a, carry, shifted, i) = _
      rw [loop.eq_1]
      simp [Wide.append_product_loop.body, UScalar.lt_equiv, more]
    · rw [finish, low_full, low_full, low_full] at past
      simpa [wideValue, capacity] using past
termination_by 28 - i.val
decreasing_by omega

/-- One Horner step accepts exactly when the product digit and shifted accumulator fit together. -/
theorem append_product_spec (x acc : Wide) (d : U32) :
    Checked (x.append_product acc d) (wideValue x * d.val + radix * wideValue acc) := by
  obtain ⟨a, c, hi, run, conserved⟩ := append_loop x acc d (Std.Array.repeat 28#usize 0#u32)
    0#u64 0#u32 0#usize (by decide) (by decide) (by simp)
  by_cases carryZero : c = 0#u64
  · by_cases highZero : hi = 0#u32
    · exact Or.inl ⟨⟨a⟩, by simp [Wide.append_product, run, carryZero, highZero],
        by simpa [carryZero, highZero, wideValue] using conserved⟩
    · refine Or.inr ⟨by simp [Wide.append_product, run, carryZero, highZero],
        remaining_overflow conserved ?_⟩
      have nonzero : hi.val ≠ 0 := fun h => highZero (UScalar.eq_of_val_eq h)
      omega
  · refine Or.inr ⟨by simp [Wide.append_product, run, carryZero], remaining_overflow conserved ?_⟩
    have nonzero : c.val ≠ 0 := fun h => carryZero (UScalar.eq_of_val_eq h)
    omega

-- i low digits remain to be appended to the product prefix held in acc.
private theorem mul_loop (x : Wide) (f : PolygonWord) (acc : Wide) (i : Usize) (bound : i.val ≤ 10) :
    Checked (Wide.mul_loop x f acc i)
      (wideValue acc * radix ^ i.val + wideValue x * low f.limbs i.val) := by
  by_cases more : 0 < i.val
  · have positive : (1#usize : Usize).val ≤ i.val := more
    obtain ⟨j, sub, jv, _⟩ := spec_imp_exists (Usize.sub_spec positive)
    change j.val = i.val - 1 at jv
    have next : j.val + 1 = i.val := by omega
    have inBounds : j.val < 10 := by omega
    let d := digit f.limbs j.val
    let part := wideValue x * d.val + radix * wideValue acc
    have expand : wideValue acc * radix ^ i.val + wideValue x * low f.limbs i.val =
        part * radix ^ j.val + wideValue x * low f.limbs j.val := by
      rw [← next, pow_succ, low_succ f.limbs _ inBounds]
      dsimp only [part, d]
      ring
    have body (o : Option Wide) (append : x.append_product acc d = ok o) :
        Wide.mul_loop.body x f acc i =
          ok (match o with | some y => cont (y, j) | none => done none) := by
      cases o <;>
        simp only [Wide.mul_loop.body, if_pos (show 0#usize < i from more), sub, bind_tc_ok,
          index f.limbs j inBounds, ← show d = digit f.limbs j.val from rfl, append]
    rcases append_product_spec x acc d with ⟨y, appended, value⟩ | ⟨appended, overflow⟩
    · change Checked (loop _ (acc, i)) _
      rw [loop.eq_1]
      simp only [body _ appended]
      rw [expand, ← show wideValue y = part from value]
      exact mul_loop x f y j inBounds.le
    · refine Or.inr ⟨?_, ?_⟩
      · change loop _ (acc, i) = _
        rw [loop.eq_1]
        simp [body _ appended]
      · rw [expand]
        have le := Nat.le_mul_of_pos_right part (Nat.pow_pos (n := j.val) (by decide : 0 < radix))
        exact overflow.trans (le.trans (Nat.le_add_right _ _))
  · have zero : i.val = 0 := by omega
    refine Or.inl ⟨acc, ?_, by simp [zero]⟩
    change loop _ (acc, i) = _
    rw [loop.eq_1]
    simp [Wide.mul_loop.body, UScalar.lt_equiv, more]
termination_by i.val
decreasing_by omega

/-- Multiplication succeeds for every representable product and detects every larger product. -/
theorem mul_spec (x : Wide) (f : PolygonWord) : Checked (x.mul f) (wideValue x * wordValue f) := by
  have run := mul_loop x f Wide.ZERO 10#usize (by decide)
  rw [low_full] at run
  simpa only [zero_value, zero_mul, zero_add, wordValue, Wide.mul] using run

theorem mul_sound (x : Wide) (f : PolygonWord) (out : Wide) (run : x.mul f = ok (some out)) :
    wideValue out = wideValue x * wordValue f := (mul_spec x f).sound run

/-- info: 'Max.RotationPolygonWords.mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_spec

/-- info: 'Max.RotationPolygonWords.at_most_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms at_most_spec

end Max.RotationPolygonWords
