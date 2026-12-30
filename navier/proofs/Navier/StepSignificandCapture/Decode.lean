import Navier.StepSignificandCapture.Ceiling

/-! Exact positive normalization down to the least subnormal. -/

namespace Navier.StepSignificandCapture

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture
open Navier.StepReciprocalCapture Navier.SourceProofs.Word

set_option autoImplicit false

private def Lifted (m : ℕ) (e : ℤ) (p : U64 × I32) : Prop :=
  p.1.val < 2 * bit ∧ ∃ k : ℕ, p.1.val = m * 2^k ∧ p.2.val = e - k

private theorem depth (m k : ℕ) (pos : 0 < m) (room : m*2^k < 2*bit) : k ≤ 52 := by
  by_contra! lt
  have bound := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 53 ≤ k by omega)).trans
    (Nat.le_mul_of_pos_left _ pos)
  exact room.not_ge bound

private theorem normalize_loop (m : U64) (e : I32) (pos : 0 < m.val)
    (room : m.val < 2 * bit) (start : -1022 ≤ e.val) :
    significand.normalize_loop m e ⦃ p => bit ≤ p.1.val ∧ Lifted m.val e.val p ⦄ := by
  unfold significand.normalize_loop
  apply loop.spec_decr_nat (measure := fun p : U64 × I32 => bit - p.1.val)
    (inv := Lifted m.val e.val)
  · rintro ⟨u,v⟩ ⟨hi, k, val, exp⟩
    dsimp only at *
    simp only [significand.normalize_loop.body, one, bind_tc_ok]
    by_cases next : u < 4503599627370496#u64
    · have small : u.val < bit := next
      have steps := depth _ _ pos (val ▸ hi)
      have live : 0 < u.val := by rw [val]; positivity
      obtain ⟨w, twice, hw⟩ := spec_imp_exists
        (U64.mul_spec (x := u) (y := 2#u64) (by scalar_tac))
      obtain ⟨f, sub, hf⟩ := spec_imp_exists
        (I32.sub_spec (x := v) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      change w.val = u.val * 2 at hw
      change f.val = v.val - 1 at hf
      simp only [if_pos next, twice, sub, bind_tc_ok, spec_ok, Lifted]
      refine ⟨⟨by omega, k+1, ?_, by omega⟩, by omega⟩
      rw [hw, val, pow_succ, mul_assoc]
    · simp only [if_neg next, spec_ok]
      exact ⟨le_of_not_gt next, hi, k, val, exp⟩
  · exact ⟨room, 0, by simp, by simp⟩

theorem normalize_spec (m : U64) (e : I32) (pos : 0 < m.val)
    (room : m.val < 2 * bit) (start : -1022 ≤ e.val) :
    significand.normalize m e ⦃ p =>
      e.val - 52 ≤ p.2.val ∧ p.2.val ≤ e.val ∧
      ∃ q, Normal p.1 q ∧ (bit ≤ m.val → q = m.val ∧ p.2.val = e.val) ∧
        ∀ t : ℤ, rate q (t+p.2.val) = rate m.val (t+e.val) ⦄ := by
  obtain ⟨⟨u,v⟩, run, lo, hi, k, val, exp⟩ := spec_imp_exists
    (normalize_loop m e pos room start)
  dsimp only at *
  obtain ⟨s, add, hs⟩ := spec_imp_exists
    (U64.add_spec (x := 4602678819172646912#u64) (y := u) (by unfold bit at hi; scalar_tac))
  have steps := depth m.val k pos (val ▸ hi)
  have call : significand.normalize m e = ok (s,v) := by
    simp only [significand.normalize, if_neg (show m ≠ 0#u64 by scalar_tac), run, bind_tc_ok, bias]
    change (do let i ← 4602678819172646912#u64 + u; ok (i, v)) = ok (s, v)
    rw [add, bind_tc_ok]
  simp only [call, spec_ok]
  refine ⟨by omega, by omega, u.val, ⟨lo, hi, hs⟩, ?_, fun t => ?_⟩
  · intro full
    have no : k = 0 := by
      by_contra! nz
      have bound := Nat.mul_le_mul full (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ k by omega))
      rw [pow_one, mul_comm bit, ← val] at bound
      exact hi.not_ge bound
    simp [no, val, exp]
  rw [rate, rate, val, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, mul_assoc,
    ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), show k + (t+v.val-52) = t+e.val-52 by omega]

/-- Exact interpretation of each nonnegative finite binary64 word.
The zero sentinel keeps exponent zero. -/
theorem decode_spec (w : U64) (finite : w.val < infinity) :
    significand.decode w ⦃ p => if w.val = 0 then p = (0#u64, 0#i32)
      else -1074 ≤ p.2.val ∧ p.2.val ≤ 1023 ∧
        ∃ m, Normal p.1 m ∧ rate m p.2.val = seconds w ⦄ := by
  obtain ⟨field, sh, hv, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec w 52#i32 (by decide) (by decide))
  have value : field.val = w.val / bit := by simpa [Nat.shiftRight_eq_div_pow, bit] using hv
  have bound : w.val / bit < 2047 := (Nat.div_lt_iff_lt_mul (by decide : 0 < bit)).mpr finite
  have exp : exponent w = field.val := by
    rw [value]
    exact Nat.mod_eq_of_lt (lt_trans bound (by decide : 2047 < 2^11))
  simp only [significand.decode, sh, bind_tc_ok]
  by_cases subnormal : field = 0#u64
  · have zero : exponent w = 0 := by rw [exp, subnormal]; rfl
    have lt : w.val < bit := (Nat.div_lt_iff_lt_mul (by decide : 0 < bit)).mp
      (by rw [← value, subnormal]; decide : w.val / bit < 1) |>.trans_eq (one_mul _)
    by_cases under : w.val = 0
    · have empty : w = 0#u64 := by scalar_tac
      simp only [if_pos subnormal, if_pos (show (0#u64).val = 0 by rfl), empty, significand.normalize, if_true, spec_ok]
    obtain ⟨p, run, lo, hi, m, norm, _, eq⟩ := spec_imp_exists
      (normalize_spec w (-1022)#i32 (by omega) (by omega) (by decide))
    simp only [if_pos subnormal, run, spec_ok, if_neg under]
    refine ⟨by scalar_tac, by scalar_tac, m, norm, ?_⟩
    rw [seconds, magnitude, if_pos zero, fraction, Nat.mod_eq_of_lt lt]
    simpa [rate] using eq 0
  have positive : 0 < field.val := by scalar_tac
  have nz : w.val ≠ 0 := by rw [value] at positive; intro h; simp [h] at positive
  have cast : (UScalar.hcast .I32 field).val = field.val := by
    have h := UScalar.hcast_inBounds_spec .I32 field (by scalar_tac)
    simpa only [lift, spec_ok] using h
  obtain ⟨e, diff, he⟩ := spec_imp_exists (I32.sub_spec
    (x := UScalar.hcast .I32 field) (y := 1023#i32) (by scalar_tac) (by scalar_tac))
  change e.val = (UScalar.hcast .I32 field).val - 1023 at he
  rw [cast] at he
  have frac := fraction_bound w
  obtain ⟨s, add, hs⟩ := spec_imp_exists (U64.add_spec
    (x := 4607182418800017408#u64) (y := w &&& 4503599627370495#u64)
    (by rw [fraction_value]; scalar_tac))
  rw [fraction_value] at hs
  have norm : Normal s (bit + fraction w) := by constructor <;> unfold bit <;> scalar_tac
  have hidden : 4602678819172646912#u64 + 4503599627370496#u64 = ok 4607182418800017408#u64 :=
    by rfl
  simp only [if_neg subnormal, one, fraction_mask, lift, bias, hidden, add, diff, bind_tc_ok,
    spec_ok, if_neg nz]
  refine ⟨by omega, by omega, _, norm, ?_⟩
  rw [seconds, magnitude, exp, if_neg positive.ne', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    show ((field.val - 1 : ℕ) : ℤ) + (-1074) = e.val - 52 by omega]
  rfl

/-- info: 'Navier.StepSignificandCapture.normalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalize_spec

/-- info: 'Navier.StepSignificandCapture.decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_spec

end Navier.StepSignificandCapture
