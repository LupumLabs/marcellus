import Navier.ExactSumCapture.Magnitude

/-! A worker digit is multiplied at its own exponent. All scales and
partial ledgers below are measured in units of the accumulator. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

abbrev Scale := kulisch.Product 2#usize
abbrev Chunk := kulisch.Product 3#usize

def bounded (s : Scale) : Prop := -2149 ≤ s.exponent.val ∧ s.exponent.val ≤ 1942

def factor (s : Scale) : ℝ := (coefficient s : ℝ) * 2 ^ s.exponent.val

def unitsAt {n : Usize} (p : kulisch.Product n) : ℝ :=
  (coefficient p : ℝ) * 2 ^ (p.exponent.val + 4352)

def contribution : Option Chunk → ℝ
  | none => 0
  | some p => unitsAt p

theorem units_eq {n : Usize} (p : kulisch.Product n) (lo : -4352 ≤ p.exponent.val) :
    unitsAt p = (encoded p : ℝ) := by
  simp only [unitsAt, encoded, position, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]

theorem factor_eq (s : Scale) (small : bounded s) : factor s = (encoded s : ℝ) / 2 ^ 4352 := by
  rw [← units_eq s (by have := small.1; omega), eq_div_iff (by positivity)]
  rw [factor, unitsAt, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← mul_assoc]
  norm_num

theorem factor_pair (a b : U64) (ha : exponent a < 2047) (hb : exponent b < 2047) :
    kulisch.pair a b .Full ⦃ s => bounded s ∧ factor s = realValue a * realValue b ⦄ := by
  obtain ⟨s, run, lo, hi, _⟩ := spec_imp_exists (pair_encoded a b .Full ha hb)
  have value := pair_real a b .Full ha hb
  rw [run, spec_ok] at value ⊢
  refine ⟨⟨lo, hi⟩, ?_⟩
  rw [factor_eq s ⟨lo, hi⟩]
  simpa [discount] using value

private theorem exponent_at (i : Usize) (hi : i.val < 135) :
    ∃ k e,
      UScalar.hcast .I32 i - UScalar.hcast .I32 kulisch.ZERO_WORD = ok k ∧
      k * 64#i32 = ok e ∧ e.val = 64 * (i.val : ℤ) - 4352 := by
  have origin : UScalar.hcast .I32 kulisch.ZERO_WORD = 68#i32 := by
    unfold kulisch.ZERO_WORD
    apply IScalar.eq_of_val_eq
    have spec := UScalar.hcast_inBounds_spec .I32 68#usize (by scalar_tac)
    simp only [lift, spec_ok] at spec
    exact spec.trans (by simp)
  have cast := UScalar.hcast_inBounds_spec .I32 i (by scalar_tac)
  simp only [lift, spec_ok] at cast
  obtain ⟨k, sub, diff⟩ := spec_imp_exists
    (I32.sub_spec (x := UScalar.hcast .I32 i) (y := 68#i32) (by scalar_tac) (by scalar_tac))
  obtain ⟨e, mul, eq⟩ := spec_imp_exists
    (I32.mul_spec (x := k) (y := 64#i32) (by scalar_tac) (by scalar_tac))
  exact ⟨k, e, by rw [origin, sub], mul, by scalar_tac⟩

private theorem weight (i : ℕ) :
    (2 : ℝ) ^ (64 * (i : ℤ)) = (base : ℝ) ^ i := by
  rw [zpow_mul, zpow_natCast]
  norm_num [base, radix]

structure Reflects (s : Scale) (xs : Storage) (w : Window) (i : ℕ) (o : Option Chunk) : Prop where
  power : ∀ p, o = some p → p.exponent.val = s.exponent.val + 64 * (i : ℤ) - 4352
  value : contribution o = factor s * ((digit xs w i * base^i : ℤ) : ℝ)

theorem scaled_digit_spec (s : Scale) (xs : Storage) (w : Window) (i : Usize)
    (hs : bounded s) (valid : Valid xs w) (lo : w.lo.val ≤ i.val) (hi : i.val ≤ w.hi.val) :
    kulisch.scaled_digit s xs w i ⦃ o => Reflects s xs w i.val o ⦄ := by
  have small : i.val < 135 := hi.trans_lt valid.2
  obtain ⟨m, mag, eq⟩ := spec_imp_exists (digit_spec xs w i.val valid.1 (lo.trans hi))
  have test : decide (i = UScalar.cast .Usize w.lo) = first w i.val := by
    simp only [first, decide_eq_decide, eq_comm (a := w.lo.val)]
    constructor
    · intro h
      rw [h, index_cast]
    · intro h
      exact UScalar.eq_of_val_eq (h.trans (index_cast w.lo).symm)
  simp only [kulisch.scaled_digit, Navier.UnitSignCapture.read_limb xs i (by scalar_tac),
    bind_tc_ok, lift, test, ← show neg w = (w.sign_ext != 0#u64) from rfl, mag]
  by_cases zero : m = 0#u64
  · rw [if_pos zero, spec_ok]
    exact ⟨by simp, by simp [contribution, ← eq, zero]⟩
  obtain ⟨k, e, sub, mul, power⟩ := exponent_at i small
  obtain ⟨p, times, pe, coeff⟩ := spec_imp_exists
    (times_spec s m e (neg w) hs ⟨by omega, by omega⟩)
  simp only [if_neg zero, sub, mul, times, bind_tc_ok, spec_ok]
  refine ⟨by intro q same; obtain rfl := Option.some.inj same; omega, ?_⟩
  rw [contribution, unitsAt, coeff, eq, show p.exponent.val + 4352 =
    s.exponent.val + 64 * (i.val : ℤ) by omega, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), weight]
  simp only [Int.cast_mul, Int.cast_pow, factor]
  ac_rfl


def scaled (s : Scale) (xs : Storage) (w : Window) (n : ℕ) : ℝ :=
  factor s * (prefixValue xs w n : ℝ)

def total (s : Scale) (xs : Storage) (w : Window) : ℝ := factor s * (stored xs w : ℝ)

theorem Reflects.step {s : Scale} {xs : Storage} {w : Window} {i : ℕ} {o : Option Chunk}
    (r : Reflects s xs w i o) (lo : w.lo.val ≤ i) :
    scaled s xs w (i+1) = scaled s xs w i + contribution o := by
  rw [scaled, advance xs w i lo, Int.cast_add, mul_add, r.value, scaled]

theorem scaled_start (s : Scale) (xs : Storage) (w : Window) (hw : Canonical xs w) :
    scaled s xs w w.lo.val = 0 := by simp [scaled, start xs w hw]

theorem scaled_finish (s : Scale) (xs : Storage) (w : Window) (live : w.lo.val ≤ w.hi.val) :
    scaled s xs w (w.hi.val+1) = total s xs w := by rw [scaled, finish xs w live, total]

def Room (v : ℝ) : Prop := |v| < (base : ℝ)^135

theorem room_iff (v : ℤ) : Room (v : ℝ) ↔ Fits v := by
  unfold Room Fits base
  rw [← Int.cast_abs]
  exact_mod_cast (show |v| < (radix : ℤ) ^ 135 ↔ v.natAbs < radix^135 by
    rw [← Nat.cast_pow, ← Int.natCast_natAbs, Int.ofNat_lt])

/-- Even with a nonzero destination the scaled prefix lies between
the two endpoint totals. No intermediate prefix can touch the guard. -/
theorem prefix_room (s : Scale) (xs : Storage) (w : Window) (hw : Canonical xs w)
    (live : w.lo.val ≤ w.hi.val) (z : ℝ) (left : Room z) (right : Room (z + total s xs w))
    (i : ℕ) (lo : w.lo.val ≤ i) (hi : i ≤ w.hi.val + 1) :
    Room (z + scaled s xs w i) := by
  let d := direction (neg w)
  let a := prefixValue xs w i
  let b := stored xs w
  have fromStart := ordered xs w hw live w.lo.val i le_rfl lo
  rw [start xs w hw, mul_zero] at fromStart
  have toEnd := ordered xs w hw live i _ lo hi
  rw [finish xs w live] at toEnd
  have lower : (0:ℝ) ≤ d * (a:ℝ) := by exact_mod_cast fromStart
  have upper : (d:ℝ) * (a:ℝ) ≤ d * (b:ℝ) := by exact_mod_cast toEnd
  have recover (v : ℝ) : (factor s * d) * (d * v) = factor s * v := by
    unfold d
    cases neg w <;> simp [direction]
  have between :
      (0 ≤ factor s * a ∧ factor s * a ≤ factor s * b) ∨
      (factor s * b ≤ factor s * a ∧ factor s * a ≤ 0) := by
    rcases le_total 0 (factor s * d) with h|h
    · left
      simpa only [recover] using And.intro (mul_nonneg h lower) (mul_le_mul_of_nonneg_left upper h)
    · right
      simpa only [recover] using And.intro (mul_le_mul_of_nonpos_left upper h)
        (mul_nonpos_of_nonpos_of_nonneg h lower)
  change Room (z + factor s * (b:ℝ)) at right
  change Room (z + factor s * (a:ℝ))
  rw [Room, abs_lt] at left right ⊢
  rcases between with h|h <;> constructor <;> linarith only [h, left, right]

end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.factor_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.factor_pair

/-- info: 'Navier.ExactSumCapture.Worker.scaled_digit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.scaled_digit_spec

/-- info: 'Navier.ExactSumCapture.Worker.Reflects.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Reflects.step

/-- info: 'Navier.ExactSumCapture.Worker.room_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.room_iff

/-- info: 'Navier.ExactSumCapture.Worker.prefix_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.prefix_room

end Navier.ExactSumCapture
