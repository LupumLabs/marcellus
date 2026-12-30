import Navier.WideCapture.Separation

/-! Finite Wide addition at a common power, including distant tails. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Correct spacing spacing_pos value_eq)

private theorem shifted_value {x y : U64} {gap : I64}
    (unit : exponent x = 1023) (range : 0 ≤ gap.val ∧ gap.val ≤ 54)
    (bits : y.val = x.val - gap.val.toNat * 2^52) :
    968 < exponent y ∧ realValue y = realValue x * 2^(-gap.val) := by
  have fields : Fields x y (1023 - gap.val.toNat) (fraction x) := by
    unfold Fields exponent fraction negative at *
    have hi : x.val < 2^64 := x.hBounds
    exact ⟨by rw [decide_eq_decide]; omega, by omega, by omega⟩
  obtain ⟨sign, exp, tail⟩ := fields
  refine ⟨by omega, ?_⟩
  rw [value_eq, value_eq, magnitude, if_neg (by omega), magnitude, if_neg (by omega),
    sign, tail, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast, ← zpow_natCast, spacing]
  have power : (↑(exponent y - 1) : ℤ) + ((0:ℕ) - 1074 : ℤ) =
      (↑(exponent x - 1) : ℤ) + ((0:ℕ) - 1074 : ℤ) + -gap.val := by omega
  unfold signedBy
  split <;> simp only [neg_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), power]

private theorem adjust (x : U64) (gap : I64) (unit : exponent x = 1023)
    (range : 0 ≤ gap.val ∧ gap.val ≤ 54) :
    ∃ field y, IScalar.hcast .U64 gap <<< 52#i32 = ok field ∧ x - field = ok y ∧
      968 < exponent y ∧ realValue y = realValue x * 2^(-gap.val) := by
  have cast : ((IScalar.hcast .U64 gap).val : ℤ) = gap.val := by
    simpa only [lift, spec_ok] using IScalar.hcast_inBounds_spec .U64 gap
      ⟨range.1, by scalar_tac⟩
  obtain ⟨field, shift, val, _⟩ := spec_imp_exists
    (U64.ShiftLeft_IScalar_spec (IScalar.hcast .U64 gap) 52#i32 (by decide) (by decide))
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)] at val
  change field.val = (IScalar.hcast .U64 gap).val * 2^52 at val
  have fits : field.val ≤ x.val := by unfold exponent at unit; omega
  obtain ⟨y, sub, eq, _⟩ := spec_imp_exists (U64.sub_spec fits)
  exact ⟨field, y, shift, sub, shifted_value unit range (by omega)⟩

/-- A nonzero aligned sum lies well above the subnormal region, even
after cancellation. -/
def Resolved (x : ℝ) := x = 0 ∨ spacing 968 ≤ |x|

private theorem on_grid {a b : U64} (ha : 968 < exponent a) (hb : 968 < exponent b) :
    Resolved (realValue a + realValue b) := by
  obtain ⟨m, hm⟩ := lattice 968 ha
  obtain ⟨n, hn⟩ := lattice 968 hb
  rw [hm, hn, ← add_mul, ← Int.cast_add]
  by_cases h : m + n = 0
  · exact Or.inl (by rw [h, Int.cast_zero, zero_mul])
  right
  rw [abs_mul, abs_of_pos (spacing_pos _)]
  exact le_mul_of_one_le_left (spacing_pos _).le (by exact_mod_cast Int.one_le_abs h)

def Aligned (target : ℝ) (t : U64 × U64 × I64) : Prop :=
  ∃ sum : ℝ, target = sum * 2^t.2.2.val ∧ Resolved sum ∧
    ∀ {w : U64} {sgn : Bool}, exponent w < 2047 →
      Correct (realValue t.1 + realValue t.2.1) sgn w → DigitRound sum w

private theorem ordered (x y : U64) (p q : I32) (hx : exponent x = 1023)
    (hy : exponent y = 1023) (order : q.val ≤ p.val) :
    normalize.align (x, p) (y, q)
      ⦃ t => Aligned (realValue x * 2^p.val + realValue y * 2^q.val) t ⦄ := by
  have cp := core.convert.num.FromI64I32.from_val_eq p
  have cq := core.convert.num.FromI64I32.from_val_eq q
  obtain ⟨gap, sub, value⟩ := spec_imp_exists (I64.sub_spec
    (x := core.convert.num.FromI64I32.from p) (y := core.convert.num.FromI64I32.from q)
    (by scalar_tac) (by scalar_tac))
  rw [cp, cq] at value
  have rescale : realValue x * 2^p.val + realValue y * 2^q.val =
      (realValue x + realValue y * 2^(-gap.val)) * 2^p.val := by
    rw [add_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      show -gap.val + p.val = q.val by omega]
  simp! only [normalize.align, if_neg (show ¬p < q by scalar_tac), lift, bind_tc_ok, sub]
  by_cases far : gap > 54#i64
  · rw [if_pos far, spec_ok]
    have tiny : |realValue y * 2^(-gap.val)| < 1 / 2^54 := by
      have upper : (2:ℝ)^(-gap.val) ≤ 2^(-55:ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by scalar_tac)
      have pos := zpow_pos (by norm_num : (0:ℝ) < 2) (-gap.val)
      rw [abs_mul, abs_of_pos pos]
      apply (mul_lt_mul_of_pos_right (unit_digits hy).2 pos).trans_le
      exact (mul_le_mul_of_nonneg_left upper (by norm_num)).trans (by norm_num)
    refine ⟨_, by simpa only [cp] using rescale, Or.inr ?_, ?_⟩
    · have le := abs_sub_abs_le_abs_sub (realValue x) (realValue x + realValue y * 2^(-gap.val))
      rw [sub_add_cancel_left, abs_neg] at le
      rw [show spacing 968 = 1 / 2^106 by norm_num [spacing]]
      linarith [(unit_digits hx).1]
    · intro w sgn finite add
      have zero : realValue 0#u64 = 0 := by
        rw [value_eq, show magnitude 0#u64 = 0 by decide]
        simp [signedBy]
      apply remote hx tiny finite
      simpa only [zero, add_zero] using add
  obtain ⟨field, z, shift, diff, exp, val⟩ := adjust y gap hy ⟨by omega, by scalar_tac⟩
  simp! only [if_neg far, lift, bind_tc_ok, shift, diff, spec_ok]
  refine ⟨realValue x + realValue z, ?_, on_grid (by omega) exp, ?_⟩
  · rw [val, cp, rescale]
  · exact fun finite h => ⟨h.nearest finite, h.error finite⟩

/-- Sorting, exponent arithmetic, bit shifts and the 54-bit cutoff
preserve the nearest-even comparison with every finite alternative. -/
theorem align_spec (x y : U64) (p q : I32) (hx : exponent x = 1023)
    (hy : exponent y = 1023) :
    normalize.align (x, p) (y, q)
      ⦃ t => Aligned (realValue x * 2^p.val + realValue y * 2^q.val) t ⦄ := by
  by_cases h : p < q
  · have swap : normalize.align (x, p) (y, q) = normalize.align (y, q) (x, p) := by
      simp! only [normalize.align, if_pos h, if_neg (not_lt.mpr h.le)]
    rw [swap, add_comm]
    exact ordered y x q p hy hx (by scalar_tac)
  exact ordered x y p q hx hy (by scalar_tac)

/-- info: 'Navier.WideCapture.align_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms align_spec

end
end Navier.WideCapture
