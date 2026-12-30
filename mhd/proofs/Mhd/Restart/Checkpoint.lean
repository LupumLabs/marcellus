import Mhd.Generated.Checkpoint

/-! Machine-word admission at the trajectory boundary. -/

namespace Mhd.Checkpoint

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.Checkpoint

set_option autoImplicit false

/-- A complete header, all fields and the checksum must fit, even when
    the proposed product would overflow machine arithmetic. -/
theorem fits_spec (sites stride cap bytes : U64) :
    fits sites stride cap bytes = ok true ↔
      0 < sites.val ∧ sites.val ≤ cap.val ∧ 0 < stride.val ∧
        104 + sites.val * stride.val ≤ bytes.val := by
  unfold fits OVERHEAD
  by_cases hs : 0 < sites.val
  case neg =>
    rw [if_neg (show ¬sites > 0#u64 from hs)]
    simp [hs]
  rw [if_pos (show sites > 0#u64 from hs)]
  by_cases hc : sites.val ≤ cap.val
  case neg =>
    rw [if_neg (show ¬sites ≤ cap from hc)]
    simp [hc]
  rw [if_pos (show sites ≤ cap from hc)]
  by_cases ht : 0 < stride.val
  case neg =>
    rw [if_neg (show ¬stride > 0#u64 from ht)]
    simp [ht]
  rw [if_pos (show stride > 0#u64 from ht)]
  by_cases hb : 104 ≤ bytes.val
  case neg =>
    rw [if_neg (show ¬bytes ≥ 104#u64 from hb)]
    simp only [Result.ok.injEq, Bool.false_eq_true, false_iff]
    exact fun h => hb (le_trans (Nat.le_add_right _ _) h.2.2.2)
  rw [if_pos (show bytes ≥ 104#u64 from hb)]
  obtain ⟨x, hx, vx, _⟩ := spec_imp_exists (U64.sub_spec (x := bytes) (y := 104#u64) hb)
  obtain ⟨q, hq, vq⟩ := spec_imp_exists (U64.div_spec x (y := stride) ht.ne')
  change x.val = bytes.val - 104 at vx
  simp only [hx, bind_tc_ok, hq, Result.ok.injEq, decide_eq_true_eq, UScalar.le_equiv,
    vq, vx, hs, hc, ht, true_and]
  rw [Nat.le_div_iff_mul_le ht]
  omega

private theorem sign_word : SIGN = ok 9223372036854775808#u64 := by
  unfold SIGN
  rfl

private theorem mask (w : U64) :
    (w &&& (~~~ 9223372036854775808#u64)).val = w.val % 2^63 := by
  rw [UScalar.val_and, show (~~~ 9223372036854775808#u64).val = 2^63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem finite_spec (w : U64) :
    finite w = ok true ↔ w.val / 2^52 % 2^11 < 2047 := by
  simp only [finite, sign_word, lift, bind_tc_ok, Result.ok.injEq, decide_eq_true_eq,
    UScalar.lt_equiv, mask, INFINITY]
  change w.val % 2^63 < 9218868437227405312 ↔ _
  omega

theorem gauge_spec (w : U64) :
    gauge w = ok true ↔ w.val = 0 ∨ w.val = 2^63 := by
  unfold gauge
  split
  · rename_i h
    rw [h]
    exact iff_of_true rfl (Or.inl rfl)
  · rename_i h
    simp only [sign_word, bind_tc_ok, Result.ok.injEq, decide_eq_true_eq, UScalar.eq_equiv]
    rw [UScalar.eq_equiv] at h
    have hn : w.val ≠ 0 := h
    simp only [hn, false_or]
    rfl

/-- Nonnegative finite binary64 words, allowing negative zero. -/
def Nonnegative (w : U64) : Prop := w.val < 2047 * 2^52 ∨ w.val = 2^63

theorem within_spec (x y : U64) :
    within x y = ok true ↔ Nonnegative x ∧ Nonnegative y ∧ x.val % 2^63 ≤ y.val % 2^63 := by
  simp only [within, sign_word, lift, bind_tc_ok, UScalar.lt_equiv, UScalar.eq_equiv,
    UScalar.le_equiv, mask, INFINITY, Nonnegative]
  have hi : (9218868437227405312#u64).val = 2047 * 2^52 := rfl
  have hz : (9223372036854775808#u64).val = 2^63 := rfl
  rw [hi, hz]
  split_ifs <;> simp_all

/-- Units of the least positive subnormal, after stripping the sign.
    On finite encodings the hidden bit first appears at exponent one. -/
def units (m : ℕ) : ℕ :=
  let e := m / 2^52
  let f := m % 2^52
  if e = 0 then f else (2^52 + f) * 2^(e - 1)

theorem units_strict : StrictMono units := by
  apply strictMono_nat_of_lt_succ
  intro n
  have transition : (n+1) / 2^52 = n / 2^52 ∨
      ((n+1) / 2^52 = n / 2^52 + 1 ∧ n % 2^52 = 2^52 - 1 ∧ (n+1) % 2^52 = 0) := by
    omega
  unfold units
  dsimp only
  rcases transition with same | ⟨next, last, first⟩
  · rw [same]
    split
    · omega
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · rw [next, last, first, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, add_zero]
    split
    next h => rw [h]; decide
    next h =>
      have hs : 2 ^ (n / 2^52) = (2 : ℕ) ^ (n / 2^52 - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
      rw [hs, ← mul_assoc, mul_right_comm (2^52) _ 2]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem within_units (x y : U64) :
    within x y = ok true ↔
      Nonnegative x ∧ Nonnegative y ∧ units (x.val % 2^63) ≤ units (y.val % 2^63) := by
  rw [within_spec, units_strict.le_iff_le]

theorem limit_spec (limit : U64) :
    within 0#u64 limit = ok true ↔ Nonnegative limit := by
  rw [within_spec]
  have hz : Nonnegative 0#u64 := Or.inl (by decide)
  exact ⟨fun h => h.2.1, fun h => ⟨hz, h, Nat.zero_le _⟩⟩

/-- Only the declared payload is counted. No field can start outside
    the area reserved for the header and all sites. -/
theorem block_fits {sites stride cap bytes : U64}
    (h : fits sites stride cap bytes = ok true) (i : ℕ) (hi : i < sites.val) :
    72 + (i+1) * stride.val + 32 ≤ bytes.val := by
  have hfit := ((fits_spec sites stride cap bytes).mp h).2.2.2
  have hmul := Nat.mul_le_mul_right stride.val (show i+1 ≤ sites.val from hi)
  omega

end Mhd.Checkpoint
