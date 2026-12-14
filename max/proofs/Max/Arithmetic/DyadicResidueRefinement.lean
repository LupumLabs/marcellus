import Max.Generated.MaxArithClosureSource
import Mathlib.Data.Nat.ModEq

/-! Exact semantics of the extracted dyadic checker in the residue ring. -/

namespace Max.Arithmetic.DyadicResidueRefinement

open Aeneas Aeneas.Std Result ControlFlow WP MaxArithClosureSource

set_option autoImplicit false

private lemma word_eq {ty : UScalarTy} (a b : UScalar ty) : a = b ↔ a.val = b.val :=
  ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩

lemma product (a b : U128) :
    (core.num.U128.wrapping_mul a b).val ≡ a.val * b.val [MOD 2 ^ 128] := by
  rw [core.num.U128.wrapping_mul_val_eq, UScalar.size]
  change _ % 2 ^ 128 ≡ _ [MOD 2 ^ 128]
  exact Nat.mod_modEq _ _

private lemma power_loop (b e a : U128) :
    ∃ z, dyadic.residue_power_loop b e a = ok z ∧
      z.val ≡ a.val * b.val ^ e.val [MOD 2 ^ 128] := by
  by_cases he : e.val = 0
  · refine ⟨a, ?_, by rw [he, pow_zero, mul_one]⟩
    change loop _ (b, e, a) = _
    rw [loop.eq_1]
    simp [dyadic.residue_power_loop.body, word_eq, he]
  have ht : (e != 0#u128) = true := by simp [bne_iff_ne, he]
  obtain ⟨q, hq, hv⟩ := spec_imp_exists (U128.div_spec e (y := 2#u128) (by decide))
  change q.val = e.val / 2 at hv
  have hlt : q.val < e.val := by omega
  let a' := if (e &&& 1#u128) != 0#u128 then core.num.U128.wrapping_mul a b else a
  obtain ⟨z, hz, hm⟩ := power_loop (core.num.U128.wrapping_mul b b) q a'
  refine ⟨z, ?_, ?_⟩
  · change loop _ (b, e, a) = _
    rw [loop.eq_1]
    have hi : (if (e &&& 1#u128) != 0#u128 then ok (core.num.U128.wrapping_mul a b)
        else ok a) = ok a' := by unfold a'; split <;> rfl
    simp only [dyadic.residue_power_loop.body, ht, if_true, lift, bind_tc_ok, hi, hq]
    exact hz
  · have ha : a'.val ≡ a.val * b.val ^ (e.val % 2) [MOD 2 ^ 128] := by
      have hp : ((e &&& 1#u128) != 0#u128) = true ↔ e.val % 2 ≠ 0 := by
        simp [bne_iff_ne, word_eq, Nat.and_one_is_mod]
      unfold a'
      split
      · next h =>
          have := hp.mp h
          rw [show e.val % 2 = 1 by omega, pow_one]
          exact product a b
      · next h =>
          rw [show e.val % 2 = 0 from by by_contra hn; exact h (hp.mpr hn), pow_zero, mul_one]
    apply hm.trans
    convert ha.mul ((product b b).pow q.val) using 1
    rw [← sq, ← pow_mul, mul_assoc, ← pow_add, hv, Nat.mod_add_div]
termination_by e.val

private lemma power (b e : U128) :
    ∃ z, dyadic.residue_power b e = ok z ∧ z.val ≡ b.val ^ e.val [MOD 2 ^ 128] := by
  obtain ⟨z, hz, hm⟩ := power_loop b e 1#u128
  exact ⟨z, hz, by simpa using hm⟩

/-- Every input word is used at full width, including the four exponents. -/
theorem block_entry (g u x z i l : U128) :
    ∃ w, dyadic.dyadic_block_entry g u x z i l = ok w ∧
      w.val ≡ x.val ^ i.val * (g.val ^ x.val * u.val ^ z.val) ^ l.val [MOD 2 ^ 128] := by
  obtain ⟨a, ha, ea⟩ := power g x
  obtain ⟨b, hb, eb⟩ := power u z
  obtain ⟨c, hc, ec⟩ := power x i
  obtain ⟨d, hd, ed⟩ := power (core.num.U128.wrapping_mul a b) l
  have hu := (product a b).trans (ea.mul eb)
  refine ⟨_, ?_, (product c d).trans (ec.mul (ed.trans (hu.pow l.val)))⟩
  simp only [dyadic.dyadic_block_entry, ha, hb, hc, hd, lift, bind_tc_ok]

lemma congruent (a b : U128) (d : U32) (h : 0 < d.val) (hd : d.val ≤ 128) :
    dyadic.congruent a b d = ok (decide (a.val ≡ b.val [MOD 2 ^ d.val])) := by
  obtain ⟨t, ht, hv, _⟩ := spec_imp_exists (U32.sub_spec (x := core.num.U128.BITS) (y := d) hd)
  change t.val = 128 - d.val at hv
  have hlt : t.val < 128 := by omega
  obtain ⟨x, hx, hxv, _⟩ := spec_imp_exists (U128.ShiftLeft_spec a t hlt)
  obtain ⟨y, hy, hyv, _⟩ := spec_imp_exists (U128.ShiftLeft_spec b t hlt)
  simp only [dyadic.congruent, ht, hx, hy, bind_tc_ok, Result.ok.injEq]
  apply decide_eq_decide.mpr
  rw [word_eq, hxv, hyv, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    show U128.size = 2 ^ d.val * 2 ^ t.val by
      rw [← pow_add, show d.val + t.val = 128 by omega]
      simp [U128.size, U128.numBits],
    Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, mul_left_inj' (by positivity : 2 ^ t.val ≠ 0)]
  rfl

/-- The relation uses the full powers of the input words. -/
def ValidAt (p : dyadic.DyadicProjection) (depth : ℕ) : Prop :=
  p.a.val ≡ 1 [MOD 2 ^ p.s.val] ∧ p.b.val ≡ 1 [MOD 2 ^ p.s.val] ∧
    p.a.val ^ p.r.val * p.c.val ≡ p.b.val ^ p.k.val [MOD 2 ^ depth]

instance (p : dyadic.DyadicProjection) (depth : ℕ) : Decidable (ValidAt p depth) := by
  unfold ValidAt
  infer_instance

abbrev Valid (p : dyadic.DyadicProjection) : Prop := ValidAt p (3 * p.s.val - 1)

private lemma projection_spec (p : dyadic.DyadicProjection) (d : U32)
    (hs : 0 < p.s.val) (hmax : p.s.val ≤ 128) (hd : 0 < d.val) (hdmax : d.val ≤ 128) :
    dyadic.projection_holds p d = ok (decide (ValidAt p d.val)) := by
  obtain ⟨l, hl, hlv⟩ := power p.a p.r
  obtain ⟨t, ht, htv⟩ := power p.b p.k
  have hrel : (core.num.U128.wrapping_mul l p.c).val ≡ t.val [MOD 2 ^ d.val] ↔
      p.a.val ^ p.r.val * p.c.val ≡ p.b.val ^ p.k.val [MOD 2 ^ d.val] := by
    have hleft := ((product l p.c).trans (hlv.mul_right p.c.val)).of_dvd (pow_dvd_pow 2 hdmax)
    have hright := htv.of_dvd (pow_dvd_pow 2 hdmax)
    exact ⟨fun h => hleft.symm.trans (h.trans hright),
      fun h => hleft.trans (h.trans hright.symm)⟩
  simp only [dyadic.projection_holds, congruent _ _ _ hs hmax, hl, ht, lift, bind_tc_ok,
    congruent _ _ d hd hdmax, decide_eq_true_eq, ValidAt, show (1#u128).val = 1 from rfl]
  by_cases ha : p.a.val ≡ 1 [MOD 2 ^ p.s.val]
  · by_cases hb : p.b.val ≡ 1 [MOD 2 ^ p.s.val]
    · simp only [ha, hb, if_true, true_and, Result.ok.injEq]
      exact decide_eq_decide.mpr hrel
    · simp [ha, hb]
  · simp [ha]

open CertVerdict

/-- Total six-row specification, including zero depth and precision exhaustion. -/
theorem verify_spec (p : dyadic.DyadicProjection) :
    dyadic.verify_dyadic_projection p = ok (
      if p.s.val = 0 then Reject
      else if p.s.val > 43 then Overflow
      else if Valid p then Accept ⟨p⟩ else Reject) := by
  have hz : p.s = 0#u32 ↔ p.s.val = 0 := word_eq _ _
  have hp : p.s > 43#u32 ↔ p.s.val > 43 := UScalar.lt_equiv _ _
  simp only [dyadic.verify_dyadic_projection, hz, hp]
  by_cases hzero : p.s.val = 0
  · simp only [hzero, if_true]
  rw [if_neg hzero, if_neg hzero]
  by_cases hlarge : p.s.val > 43
  · rw [if_pos hlarge, if_pos hlarge]
  rw [if_neg hlarge, if_neg hlarge]
  obtain ⟨u, hu, huv⟩ := spec_imp_exists (U32.mul_spec (x := 3#u32) (y := p.s)
    (by simp [U32.max, U32.numBits]; omega))
  change u.val = 3 * p.s.val at huv
  obtain ⟨d, hd, hdv, _⟩ := spec_imp_exists (U32.sub_spec (x := u) (y := 1#u32)
    (show 1 ≤ u.val by omega))
  change d.val = u.val - 1 at hdv
  rw [huv] at hdv
  simp only [hu, hd, bind_tc_ok, projection_spec p d (by omega) (by omega) (by omega)
    (by omega), hdv, decide_eq_true_eq, Valid]
  split <;> rfl

def required : dyadic.DyadicRows → ℕ
  | .Nine => 11
  | .Eighteen => 15

theorem threshold_spec (p : dyadic.DyadicProjection) (rows : dyadic.DyadicRows) :
    dyadic.verify_dyadic_threshold p rows = ok (
      if p.s.val < 3 then Reject
      else if p.s.val > 128 then Overflow
      else if ValidAt p (required rows) then Accept ⟨p, rows⟩ else Reject) := by
  have hz : p.s < 3#u32 ↔ p.s.val < 3 := UScalar.lt_equiv _ _
  have hp : p.s > core.num.U128.BITS ↔ p.s.val > 128 := UScalar.lt_equiv _ _
  simp only [dyadic.verify_dyadic_threshold, hz, hp]
  by_cases hzero : p.s.val < 3
  · rw [if_pos hzero, if_pos hzero]
  rw [if_neg hzero, if_neg hzero]
  by_cases hlarge : p.s.val > 128
  · rw [if_pos hlarge, if_pos hlarge]
  rw [if_neg hlarge, if_neg hlarge]
  have sem := projection_spec p (hs := by omega) (hmax := by omega)
  cases rows
  · simp only [bind_tc_ok, sem 11#u32 (by decide) (by decide), decide_eq_true_eq, required,
      show (11#u32).val = 11 from rfl]
    split <;> rfl
  · simp only [bind_tc_ok, sem 15#u32 (by decide) (by decide), decide_eq_true_eq, required,
      show (15#u32).val = 15 from rfl]
    split <;> rfl

end Max.Arithmetic.DyadicResidueRefinement
