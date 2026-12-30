import Navier.ExactRoundCapture.Funs
import Navier.ExactSumCapture.Placement
import Navier.Semantics.BinaryEncoding

/-! The final guard, sticky and parity decision in the captured Rust.
Use units of the selected binary64 spacing, including for subnormals. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

/-- The prefix retains one guard bit. Any nonzero part below it is sticky. -/
structure Prefix (x : ℝ) (p : ℕ) (sticky : Bool) : Prop where
  lower : (p : ℝ) ≤ 2 * x
  upper : 2 * x < (p : ℝ) + 1
  tail : sticky = true ↔ (p : ℝ) < 2 * x

/-- At exactly half a spacing the chosen index must be even. -/
structure Nearest (x : ℝ) (index : ℕ) : Prop where
  distance : |2 * x - 2 * (index : ℝ)| ≤ 1
  midpoint : |2 * x - 2 * (index : ℝ)| = 1 → index % 2 = 0

def increment (p : ℕ) (sticky : Bool) : Bool :=
  decide (p % 2 = 1) && (sticky || decide (p / 2 % 2 = 1))

def choose (p : ℕ) (sticky : Bool) : ℕ := p / 2 + (increment p sticky).toNat

theorem choice_bounds (p : ℕ) (sticky : Bool) :
    p / 2 ≤ choose p sticky ∧ choose p sticky ≤ p / 2 + 1 := by
  unfold choose
  cases increment p sticky <;> simp

theorem nearest {x : ℝ} {p : ℕ} {sticky : Bool} (h : Prefix x p sticky) :
    Nearest x (choose p sticky) := by
  obtain ⟨low, high, tail⟩ := h
  rcases Nat.mod_two_eq_zero_or_one p with even | odd
  · have eq : (p : ℝ) = 2 * (↑(p / 2) : ℝ) := by exact_mod_cast (show p = 2 * (p / 2) by omega)
    have tight : |2 * x - 2 * (↑(p / 2) : ℝ)| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [show choose p sticky = p / 2 by simp [choose, increment, even]]
    exact ⟨tight.le, fun a => (tight.ne a).elim⟩
  · have eq : (p : ℝ) = 2 * (↑(p / 2) : ℝ) + 1 := by
      exact_mod_cast (show p = 2 * (p / 2) + 1 by omega)
    cases sticky
    · have atTie : (p : ℝ) = 2 * x := low.antisymm (le_of_not_gt (by simp [← tail]))
      rcases Nat.mod_two_eq_zero_or_one (p / 2) with even | next
      · rw [show choose p false = p / 2 by simp [choose, increment, odd, even]]
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun _ => even⟩
      · rw [show choose p false = p / 2 + 1 by simp [choose, increment, odd, next]]
        refine ⟨?_, fun _ => by omega⟩
        push_cast
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have strict := tail.mp rfl
      rw [show choose p true = p / 2 + 1 by simp [choose, increment, odd]]
      have tight : |2 * x - 2 * (↑(p / 2 + 1) : ℝ)| < 1 := by
        push_cast
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      exact ⟨tight.le, fun a => (tight.ne a).elim⟩

private theorem low_bit (x : U64) :
    ((x &&& 1#u64) != 0#u64) = decide (x.val % 2 = 1) := by
  have mask : (x &&& 1#u64).val = x.val % 2 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.val 1
  by_cases odd : x.val % 2 = 1
  · have nonzero : x &&& 1#u64 ≠ 0#u64 := by scalar_tac
    simp [odd, nonzero]
  · have zero : x &&& 1#u64 = 0#u64 := by scalar_tac
    simp [odd, zero]

theorem rounded_spec (p : U64) (sticky : Bool) :
    rounding.rounded p sticky ⦃ n => n.val = choose p.val sticky ⦄ := by
  obtain ⟨k, shift, digit, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec p 1#i32 (by decide) (by decide))
  have hk : k.val = p.val / 2 := by simpa [Nat.shiftRight_eq_div_pow] using digit
  let up := increment p.val sticky
  have branch : (if (p &&& 1#u64) != 0#u64 then
        if sticky then ok true else ok ((k &&& 1#u64) != 0#u64)
      else ok false) = ok up := by
    simp only [low_bit, hk, up, increment]
    by_cases h : p.val % 2 = 1 <;> cases sticky <;> simp [h]
  have cast : (core.convert.num.FromU64Bool.from up).val = up.toNat := by
    cases up <;> rfl
  obtain ⟨n, call, eq⟩ := spec_imp_exists
    (U64.add_spec (x := k) (y := core.convert.num.FromU64Bool.from up)
      (by
        rw [cast]
        have h : up.toNat ≤ 1 := by cases up <;> decide
        scalar_tac))
  simp only [rounding.rounded, shift, lift, bind_tc_ok, branch, call, spec_ok, eq, cast, hk]
  rfl

theorem sign_spec (neg : Bool) : ∃ x, rounding.sign neg = ok x ∧
    x.val = if neg then 2^63 else 0 := by
  cases neg <;> exact ⟨_, rfl, rfl⟩

theorem pack_spec (neg : Bool) (s p : U64) (sticky : Bool)
    (bounded : s.val ≤ 2045) (width : p.val < 2^54) :
    rounding.pack neg s p sticky ⦃ w =>
      w.val = bits .binary64 neg s.val (choose p.val sticky) ⦄ := by
  obtain ⟨sign, signCall, signEq⟩ := sign_spec neg
  have signBound : sign.val ≤ 2^63 := by rw [signEq]; split <;> omega
  obtain ⟨offset, shift, h, _⟩ := spec_imp_exists
    (U64.ShiftLeft_IScalar_spec s 52#i32 (by decide) (by decide))
  have offsetEq : offset.val = s.val * 2^52 := by
    change offset.val = s.val <<< 52 % U64.size at h
    rwa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac : s.val * 2^52 < U64.size)] at h
  obtain ⟨start, add, startEq⟩ := spec_imp_exists
    (U64.add_spec (x := sign) (y := offset) (by scalar_tac))
  obtain ⟨n, roundCall, indexEq⟩ := spec_imp_exists (rounded_spec p sticky)
  have upper := (choice_bounds p.val sticky).2
  obtain ⟨w, call, out⟩ := spec_imp_exists (U64.add_spec (x := start) (y := n) (by scalar_tac))
  simp only [rounding.pack, signCall, shift, add, roundCall, call, bind_tc_ok, spec_ok,
    out, startEq, signEq, offsetEq, indexEq, bits, magnitudeBits, Nat.add_assoc]
  rfl

/-- info: 'Navier.ExactRoundCapture.nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nearest

/-- info: 'Navier.ExactRoundCapture.pack_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pack_spec

end
end Navier.ExactRoundCapture
