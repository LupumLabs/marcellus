import Navier.ExactRoundCapture.Correct

/-! Moving the binary point above the highest used limb before rounding. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (radix value value_succ value_zero prefix_bound)

namespace Extended

/-- A nonempty used prefix has a nonzero last digit. -/
private theorem live {xs : Words} {n : Usize} (h : Used xs n) (nz : magnitude xs ≠ 0) :
    radix^n.val ≤ magnitude xs * radix := by
  have pos : 0 < n.val := by
    by_contra! hn
    rw [← h.same, Nat.eq_zero_of_le_zero hn, value_zero] at nz
    exact nz rfl
  have top : 0 < xs.val[n.val - 1]!.val := by
    have := h.nonzero pos
    scalar_tac
  have step : radix^(n.val - 1) ≤ magnitude xs := by
    rw [← h.same]
    conv_rhs => rw [← Nat.sub_add_cancel pos, value_succ]
    exact (Nat.le_mul_of_pos_left _ top).trans (Nat.le_add_left _ _)
  nth_rw 1 [← Nat.sub_add_cancel pos]
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ step

structure Scaled (x : ℝ) (neg : Bool) (word : U64) (shift : I64) : Prop where
  power : -4352 ≤ shift.val ∧ shift.val ≤ 12864
  grid : x = 0 ∨ 1 ≤ |x / 2^shift.val| * 2^64
  unit : |x / 2^shift.val| < 1
  rounded : Correct (x / 2^shift.val) neg word

private theorem unit_interval {xs : Words} {n : Usize} (h : Used xs n)
    {offset : I64} (eq : offset.val = -(64 * (n.val : ℤ))) (neg : Bool) :
    let y := signedBy neg (amount xs offset.val 0)
    (y = 0 ∨ 1 ≤ |y| * 2^64) ∧ |y| < 1 := by
  have scale : amount xs offset.val 0 = (magnitude xs : ℝ) / (radix : ℝ)^n.val := by
    rw [amount, add_zero, eq, zpow_neg, show 64 * (n.val : ℤ) = ↑(64 * n.val) by omega,
      zpow_natCast, pow_mul, radix, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  have mag : |signedBy neg (amount xs offset.val 0)| = amount xs offset.val 0 := by
    have nn : 0 ≤ amount xs offset.val 0 := by rw [scale]; positivity
    cases neg <;> simp [signedBy, abs_of_nonneg nn]
  dsimp only
  rw [mag, scale]
  constructor
  · by_cases nz : magnitude xs = 0
    · left
      simp [nz, signedBy]
    right
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    have enough := live h nz
    unfold radix at *
    exact_mod_cast enough
  · rw [div_lt_iff₀ (by positivity), one_mul, ← h.same]
    exact_mod_cast prefix_bound xs.val n.val

theorem extended (xs : Words) (base : I64) (neg : Bool)
    (width : xs.val.length ≤ 135) (lo : -4352 ≤ base.val) (hi : base.val ≤ 4224) :
    rounding.extended xs base neg ⦃ pair =>
      Scaled (signedBy neg (amount xs base.val 0)) neg pair.1 pair.2 ⦄ := by
  obtain ⟨n, use, ok⟩ := spec_imp_exists (used_spec xs)
  have hn := ok.bounded
  have cast : (UScalar.hcast .I64 n).val = n.val := by
    simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 n (by scalar_tac)
  obtain ⟨k, mul, hk⟩ := spec_imp_exists (I64.mul_spec
    (x := 64#i64) (y := UScalar.hcast .I64 n) (by scalar_tac) (by scalar_tac))
  rw [cast] at hk
  change k.val = 64 * (n.val : ℤ) at hk
  have negSpec : -. k ⦃ y => y.val = -k.val ⦄ := by step; assumption
  obtain ⟨offset, sub, ho⟩ := spec_imp_exists negSpec
  obtain ⟨shift, add, hs⟩ := spec_imp_exists (I64.add_spec
    (x := base) (y := k) (by scalar_tac) (by scalar_tac))
  have tail : Tail xs 0 false := ⟨by norm_num, by simp, fun h => (lt_irrefl _ h).elim⟩
  obtain ⟨word, convert, correct⟩ := spec_imp_exists
    (binary64_correct xs offset neg false 0 tail (by unfold Fits; omega))
  have eq : signedBy neg (amount xs base.val 0) / 2^shift.val =
      signedBy neg (amount xs offset.val 0) := by
    rw [show offset.val = base.val - shift.val by omega, amount, amount,
      zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    cases neg <;> simp [signedBy, neg_div, mul_div_assoc]
  obtain ⟨nonzero, unit⟩ := unit_interval ok (show offset.val = _ by rw [ho, hk]) neg
  simp! only [rounding.extended, use, mul, sub, convert, add, lift, bind_tc_ok, spec_ok]
  refine ⟨by omega, ?_, by rwa [eq], by rwa [eq]⟩
  rw [eq]
  exact nonzero.imp_left (fun zero => (div_eq_zero_iff.mp (eq.trans zero)).resolve_right
    (zpow_ne_zero _ (by norm_num)))

end Extended

/-- info: 'Navier.ExactRoundCapture.Extended.extended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Extended.extended

end
end Navier.ExactRoundCapture
