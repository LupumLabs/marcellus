import Navier.StepSignificandCapture.Ceiling

/-! A single upward rounding on normalized products and quotients. -/

namespace Navier.StepSignificandCapture

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture
open Navier.StepReciprocalCapture

set_option autoImplicit false

theorem digits (s : U64) (m : ℕ) (h : Normal s m) :
    ∃ u, s - 4602678819172646912#u64 = ok u ∧
      (core.convert.num.FromU128U64.from u).val = m := by
  obtain ⟨u, sub, hu, _⟩ := spec_imp_exists (U64.sub_spec (x := s)
    (y := 4602678819172646912#u64) (by rw [h.encoded]; exact Nat.le_add_right _ _))
  refine ⟨u, sub, ?_⟩
  rw [core.convert.num.FromU128U64.from_val_eq, hu, h.encoded]
  exact Nat.add_sub_cancel_left _ _

private theorem product_value (m n : ℕ) (e f k : ℤ) :
    rate m e * rate n f =
      (((m * n : ℕ) : ℝ) / 2 ^ (52 + k)) * 2 ^ (e + f + k - 52) := by
  have nz := show (2:ℝ) ≠ 0 by norm_num
  rw [rate, rate, Nat.cast_mul, div_eq_mul_inv, ← zpow_neg, mul_assoc ((m : ℝ) * n),
    ← zpow_add₀ nz, show -(52 + k) + (e + f + k - 52) = (e - 52) + (f - 52) by omega,
    zpow_add₀ nz]
  ring

private theorem quotient_value (m n : ℕ) (e f k : ℤ) :
    rate m e / rate n f =
      (m * 2 ^ (52 - k) / (n : ℝ)) * 2 ^ (e - f + k - 52) := by
  have nz := show (2:ℝ) ≠ 0 by norm_num
  rw [rate, rate, mul_div_mul_comm, ← zpow_sub₀ nz, mul_div_right_comm (m : ℝ) _ (n : ℝ),
    mul_assoc, ← zpow_add₀ nz, show 52 - k + (e - f + k - 52) = e - 52 - (f - 52) by omega]

theorem product_spec (a b : U64) (m n : ℕ) (ha : Normal a m) (hb : Normal b n) :
    significand.product a b ⦃ p => 0 ≤ p.2.val ∧ p.2.val ≤ 2 ∧
      ∀ e f : ℤ, Ceiling (rate m e * rate n f) p.1 (e + f + p.2.val) ⦄ := by
  obtain ⟨x, subx, hx⟩ := digits a m ha
  obtain ⟨y, suby, hy⟩ := digits b n hb
  have lo := Nat.mul_le_mul ha.low hb.low
  have hi : m * n < 2 * bit * (2 * bit) := Nat.mul_lt_mul_of_lt_of_lt ha.high hb.high
  obtain ⟨z, mul, hz⟩ := spec_imp_exists (U128.mul_spec
    (x := core.convert.num.FromU128U64.from x) (y := core.convert.num.FromU128U64.from y)
    (by rw [hx, hy]; exact le_trans hi.le (by unfold bit; scalar_tac)))
  rw [hx, hy] at hz
  have threshold : 1#u128 <<< 105#i32 = ok 40564819207303340847894502572032#u128 := by rfl
  have d₀ : 1#u128 <<< 52#i32 = ok 4503599627370496#u128 := by rfl
  have d₁ : 1#u128 <<< 53#i32 = ok 9007199254740992#u128 := by rfl
  simp only [significand.product, bias, subx, suby, lift, mul, threshold, d₀, d₁, bind_tc_ok]
  unfold bit at lo hi
  split
  · obtain ⟨p, run, pos, small, up⟩ := spec_imp_exists
      (upper_spec z 4503599627370496#u128 0#i32 (by decide) (by decide)
        (by unfold bit; scalar_tac) (by unfold bit; scalar_tac))
    rw [run, spec_ok]
    refine ⟨pos, by scalar_tac, fun e f => ?_⟩
    rw [product_value m n e f 0]
    specialize up (e + f)
    rw [hz] at up
    norm_num at up ⊢
    exact up
  · obtain ⟨p, run, pos, small, up⟩ := spec_imp_exists
      (upper_spec z 9007199254740992#u128 1#i32 (by decide) (by decide)
        (by unfold bit; scalar_tac) (by unfold bit; scalar_tac))
    rw [run, spec_ok]
    refine ⟨by scalar_tac, small, fun e f => ?_⟩
    rw [product_value m n e f 1]
    specialize up (e + f)
    rw [hz] at up
    norm_num at up ⊢
    exact up

private theorem shift (x : U128) (k : I32) (small : x.val < 2 * bit)
    (range : 0 ≤ k.val ∧ k.val ≤ 53) :
    ∃ z, (x <<< k : Result U128) = ok z ∧ z.val = x.val * 2 ^ k.val.toNat := by
  obtain ⟨z, run, val, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec x k range.1 (by omega))
  have fits : x.val * 2 ^ k.val.toNat < U128.size :=
    lt_of_le_of_lt (Nat.mul_le_mul small.le (Nat.pow_le_pow_right (by decide)
      (show k.val.toNat ≤ 53 by omega))) (by unfold bit; scalar_tac)
  refine ⟨z, run, ?_⟩
  rwa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits] at val

private theorem numerator_lt (m n : ℕ) (min : bit ≤ m) (max : n < 2 * bit) (lt : m < n) :
    bit * n ≤ m * 2 ^ 53 ∧ m * 2 ^ 53 < 2 * bit * n := by
  unfold bit at *
  omega

private theorem numerator_ge (m n : ℕ) (max : m < 2 * bit) (min : bit ≤ n) (ge : ¬m < n) :
    bit * n ≤ m * 2 ^ 52 ∧ m * 2 ^ 52 < 2 * bit * n := by
  unfold bit at *
  omega

theorem quotient_spec (a b : U64) (m n : ℕ) (ha : Normal a m) (hb : Normal b n) :
    significand.quotient a b ⦃ p => -1 ≤ p.2.val ∧ p.2.val ≤ 1 ∧
      ∀ e f : ℤ, Ceiling (rate m e / rate n f) p.1 (e - f + p.2.val) ⦄ := by
  obtain ⟨x, subx, hx⟩ := digits a m ha
  obtain ⟨y, suby, hy⟩ := digits b n hb
  let u := core.convert.num.FromU128U64.from x
  let v := core.convert.num.FromU128U64.from y
  change u.val = m at hx
  change v.val = n at hy
  have small : u.val < 2 * bit := hx.symm ▸ ha.high
  have pos : 0 < v.val := hy.symm ▸ lt_of_lt_of_le (by decide) hb.low
  by_cases mn : m < n
  · have lt : u < v := by change u.val < v.val; rwa [hx, hy]
    obtain ⟨z, sh, hz⟩ := shift u 53#i32 small (by decide)
    rw [show (53#i32).val.toNat = 53 by decide] at hz
    have bounds := numerator_lt m n ha.low hb.high mn
    rw [← hx, ← hy, ← hz] at bounds
    obtain ⟨p, run, low, high, up⟩ := spec_imp_exists
      (upper_spec z v (-1)#i32 (by decide) pos
        bounds.1 bounds.2)
    unfold u v at lt
    unfold u at sh
    unfold v at run
    simp only [significand.quotient, bias, subx, suby, lift, if_pos lt, sh, bind_tc_ok, run, spec_ok]
    refine ⟨low, high.trans (by decide), fun e f => ?_⟩
    rw [quotient_value m n e f (-1)]
    specialize up (e - f)
    rw [hz, hx, hy] at up
    norm_num at up ⊢
    exact up
  · have ge : ¬u < v := by change ¬u.val < v.val; rwa [hx, hy]
    obtain ⟨z, sh, hz⟩ := shift u 52#i32 small (by decide)
    rw [show (52#i32).val.toNat = 52 by decide] at hz
    have bounds := numerator_ge m n ha.high hb.low mn
    rw [← hx, ← hy, ← hz] at bounds
    obtain ⟨p, run, low, high, up⟩ := spec_imp_exists
      (upper_spec z v 0#i32 (by decide) pos
        bounds.1 bounds.2)
    unfold u v at ge
    unfold u at sh
    unfold v at run
    simp only [significand.quotient, bias, subx, suby, lift, if_neg ge, sh, bind_tc_ok, run, spec_ok]
    refine ⟨le_trans (by decide : (-1:ℤ) ≤ 0) low, high, fun e f => ?_⟩
    rw [quotient_value m n e f 0]
    specialize up (e - f)
    rw [hz, hx, hy] at up
    norm_num at up ⊢
    exact up
/-- info: 'Navier.StepSignificandCapture.upper_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_spec

/-- info: 'Navier.StepSignificandCapture.product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_spec

/-- info: 'Navier.StepSignificandCapture.quotient_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quotient_spec

end Navier.StepSignificandCapture
