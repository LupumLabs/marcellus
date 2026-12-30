import Mhd.Generated.Dyadic
import Mhd.Restart.Checkpoint
import Mhd.Bridges.HallCtExactBalanceScalar
import Mathlib.Tactic.Positivity

/-! Exact binary64 inputs to the pressure gauge. -/

namespace Mhd.Checkpoint

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.Dyadic Mhd.Generated.Checkpoint
open Mhd.HallCtExactBalanceScalar (binary64Value binary64ExponentField)

set_option autoImplicit false

private def magnitude (w : U64) : ℤ :=
  let f : ℤ := (w.val % 2^52 : ℕ)
  if binary64ExponentField w = 0 then f else f + 2^52

def coefficient (w : U64) : ℤ :=
  if w.val < 2^63 then magnitude w else -magnitude w

def shift (w : U64) : ℕ := binary64ExponentField w - 1

def signedUnits (w : U64) : ℤ := coefficient w * 2^shift w

private theorem magnitude_bounds (w : U64) : 0 ≤ magnitude w ∧ magnitude w < 2^53 := by
  unfold magnitude
  dsimp only
  split <;> omega

private theorem fields (e : U32) (f : I64) (w : U64)
    (he : e.val = binary64ExponentField w) (hf : f.val = (w.val % 2^52 : ℕ)) :
    ∃ m : I64, ∃ s : U32,
      (if e = 0#u32 then ok (f, 0#u32) else do
        let a ← f + 4503599627370496#i64
        let b ← e - 1#u32
        ok (a, b)) = ok (m, s) ∧ m.val = magnitude w ∧ s.val = shift w := by
  have zero : e = 0#u32 ↔ binary64ExponentField w = 0 := by
    rw [UScalar.eq_equiv, he]
    rfl
  by_cases h : binary64ExponentField w = 0
  · refine ⟨f, 0#u32, if_pos (zero.mpr h), ?_, ?_⟩
    · simpa only [magnitude, h, if_true] using hf
    · rw [shift, h]; rfl
  rw [if_neg (mt zero.mp h)]
  obtain ⟨m, hm, vm⟩ := spec_imp_exists (I64.add_spec (x := f) (y := 4503599627370496#i64)
    (by rw [I64.min_eq]; change -9223372036854775808 ≤ f.val + 4503599627370496; omega)
    (by rw [I64.max_eq]; change f.val + 4503599627370496 ≤ 9223372036854775807; omega))
  obtain ⟨s, hs, vs, _⟩ := spec_imp_exists (U32.sub_spec (x := e) (y := 1#u32)
    (by change 1 ≤ e.val; omega))
  refine ⟨m, s, by simp only [hm, hs, bind_tc_ok], ?_, ?_⟩
  · rw [vm, hf]
    simp only [magnitude, if_neg h]
    rfl
  · rw [vs, he]; rfl

/-- The extracted split is total, even before excluding special exponents. -/
theorem split_spec (w : U64) :
    ∃ m : I64, ∃ s : U32, split_bits w = ok (m, s) ∧
      m.val = coefficient w ∧ s.val = shift w := by
  obtain ⟨t, ht, vt, _⟩ :=
    spec_imp_exists (U64.ShiftRight_IScalar_spec w 52#i32 (by decide) (by decide))
  have tv : t.val = w.val / 2^52 := by
    rw [Nat.shiftRight_eq_div_pow, show (52#i32).toNat = 52 from rfl] at vt
    exact vt
  let e := UScalar.cast .U32 (t &&& 2047#u64)
  let f := UScalar.hcast .I64 (w &&& 4503599627370495#u64)
  have ve : e.val = binary64ExponentField w := by
    unfold e
    rw [UScalar.cast_val_eq, UScalar.val_and, show (2047#u64).val = 2^11-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, tv, Nat.mod_eq_of_lt]
    · rfl
    · exact lt_trans (Nat.mod_lt _ (by decide : 0 < 2^11)) (by decide)
  have vf : f.val = (w.val % 2^52 : ℕ) := by
    unfold f
    rw [UScalar.hcast_val_eq, UScalar.val_and,
      show (4503599627370495#u64).val = 2^52-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [show IScalarTy.I64.numBits = 63 + 1 from rfl]
    apply Arith.Int.bmod_pow2_eq_of_inBounds <;> omega
  obtain ⟨m, s, run, vm, vs⟩ := fields e f w ve vf
  dsimp only [e, f] at run
  simp only [split_bits, ht, lift, bind_tc_ok, run]
  have sign : w < 9223372036854775808#u64 ↔ w.val < 2^63 := Iff.rfl
  by_cases pos : w.val < 2^63
  · exact ⟨m, s, if_pos (sign.mpr pos), by rw [coefficient, if_pos pos, vm], vs⟩
  have ne : m ≠ IScalar.min .I64 := by
    intro h
    have hmin : m.val = -9223372036854775808 := by rw [h, IScalar.min_IScalarTy_I64_eq, I64.min_eq]
    have := magnitude_bounds w
    omega
  obtain ⟨n, hn, vn⟩ := spec_imp_exists (HNeg.hNeg.step m ne)
  refine ⟨n, s, ?_, by rw [vn, coefficient, if_neg pos, vm], vs⟩
  change (if w < 9223372036854775808#u64 then ok (m, s) else do
    let a ← -. m
    ok (a, s)) = ok (n, s)
  simp only [if_neg (mt sign.mp pos), hn, bind_tc_ok]

/-- This is the same real decoding used by the CT energy replay. -/
theorem value_in_units (w : U64) :
    binary64Value w = (signedUnits w : ℝ) * (2 : ℝ)^(-1074 : ℤ) := by
  change (coefficient w : ℝ) * (2 : ℝ)^
    (if binary64ExponentField w = 0 then (-1074 : ℤ) else (binary64ExponentField w : ℤ) - 1075) = _
  have exp : (if binary64ExponentField w = 0 then (-1074 : ℤ) else
      (binary64ExponentField w : ℤ) - 1075) = (shift w : ℤ) + (-1074) := by
    unfold shift
    split <;> omega
  rw [exp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, signedUnits,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc]

theorem split_value {w : U64} {m : I64} {s : U32}
    (h : split_bits w = ok (m, s)) :
    m.val * (2 : ℤ)^s.val = signedUnits w ∧
    binary64Value w = (m.val : ℝ) * (2 : ℝ)^((s.val : ℤ) - 1074) := by
  obtain ⟨a, b, run, va, vb⟩ := split_spec w
  rw [h] at run
  cases run
  refine ⟨by rw [va, vb, signedUnits], ?_⟩
  rw [va, vb, value_in_units, signedUnits, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_assoc]

/-- A positive shift implies a hidden bit. Zero shift also covers the first normal binade. -/
theorem split_bounds {w : U64} {m : I64} {s : U32}
    (valid : finite w = ok true) (run : split_bits w = ok (m,s)) :
    |m.val| < 2^53 ∧ s.val ≤ 2045 ∧ (0 < s.val → 2^52 ≤ |m.val|) := by
  obtain ⟨r,t,h,vm,vs⟩ := split_spec w
  rw [run] at h
  cases h
  have expo : binary64ExponentField w < 2047 := (finite_spec w).mp valid
  have bounds := magnitude_bounds w
  have mag : |m.val| = magnitude w := by
    rw [vm, coefficient]
    split <;> simp only [abs_neg, abs_of_nonneg bounds.1]
  rw [mag, vs, shift]
  refine ⟨bounds.2, by omega, ?_⟩
  intro pos
  unfold magnitude
  dsimp only
  split <;> omega

theorem magnitude_units (w : U64) :
    (signedUnits w).natAbs = units (w.val % 2^63) := by
  have e : w.val % 2^63 / 2^52 = binary64ExponentField w :=
    Nat.mod_mul_right_div_self w.val (2^52) (2^11)
  have f : w.val % 2^63 % 2^52 = w.val % 2^52 := Nat.mod_mod_of_dvd _ (by decide)
  have base : (coefficient w).natAbs =
      if binary64ExponentField w = 0 then w.val % 2^52 else 2^52 + w.val % 2^52 := by
    unfold coefficient magnitude
    dsimp only
    split_ifs <;> omega
  rw [signedUnits, Int.natAbs_mul, base, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl]
  simp only [units, e, f, shift]
  split
  next h => simp [h]
  next => rfl

theorem finite_units {w : U64} (h : finite w = ok true) :
    (signedUnits w).natAbs < 2^2098 := by
  have hw := (finite_spec w).mp h
  have hi : w.val % 2^63 < 2047 * 2^52 := by omega
  have hu : units (2047 * 2^52) = 2^2098 := by
    simp only [units, show (2047 * 2^52 : ℕ) / 2^52 = 2047 from rfl,
      show (2047 * 2^52 : ℕ) % 2^52 = 0 from rfl, if_neg (by decide : 2047 ≠ 0), add_zero]
    rw [← pow_add, show 52 + (2047 - 1 : ℕ) = 2098 from rfl]
  rw [magnitude_units, ← hu]
  exact units_strict hi

private theorem wider {a b : ℕ} (h : a < b) : (2 : ℕ)^a < 2^b :=
  Nat.pow_lt_pow_right (by decide) h

/-- Even an arbitrary subset of a u64-sized field fits the signed 36-limb
    accumulator. This covers intermediate sums in any traversal order. -/
theorem sum_fits {n : ℕ} (p : Fin n → U64) (hn : n ≤ 2^64)
    (hp : ∀ i, finite (p i) = ok true) (s : Finset (Fin n)) :
    (∑ i ∈ s, signedUnits (p i)).natAbs < 2^(36 * 64 - 1) := by
  calc
    _ ≤ ∑ i ∈ s, (signedUnits (p i)).natAbs := Int.natAbs_sum_le s _
    _ ≤ s.card • (2^2098 : ℕ) :=
      Finset.sum_le_card_nsmul _ _ _ (fun i _ => (finite_units (hp i)).le)
    _ ≤ 2^64 * 2^2098 := by
      rw [smul_eq_mul]
      have hcard : s.card ≤ n := by simpa only [Fintype.card_fin] using s.card_le_univ
      exact Nat.mul_le_mul_right _ (hcard.trans hn)
    _ < _ := by
      rw [← pow_add]
      exact wider (by decide)

private theorem limit_sign {limit : U64} (h : within 0#u64 limit = ok true) :
    0 ≤ signedUnits limit := by
  rcases (limit_spec limit).mp h with pos | negZero
  · rw [signedUnits, coefficient, if_pos (by omega : limit.val < 2^63)]
    exact mul_nonneg (magnitude_bounds limit).1 (by positivity)
  · have hz := magnitude_units limit
    rw [negZero, Nat.mod_self, show units 0 = 0 from rfl] at hz
    omega

/-- The integer test compares the absolute mean before any rounding. -/
theorem pressure_iff {n : ℕ} (hn : 0 < n) (p : Fin n → U64) (limit : U64)
    (hl : within 0#u64 limit = ok true) :
    (∑ i, signedUnits (p i)).natAbs ≤ (signedUnits limit).natAbs * n ↔
      |(∑ i, binary64Value (p i)) / (n : ℝ)| ≤ binary64Value limit := by
  have hscale : 0 < (2 : ℝ)^(-1074 : ℤ) := zpow_pos (by norm_num) _
  have hc : 0 ≤ (signedUnits limit : ℝ) := by exact_mod_cast limit_sign hl
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have sum :
      (∑ i, binary64Value (p i)) =
        ((∑ i, signedUnits (p i) : ℤ) : ℝ) * (2 : ℝ)^(-1074 : ℤ) := by
    simp only [value_in_units, Int.cast_sum, Finset.sum_mul]
  rw [sum, value_in_units limit, abs_div, abs_mul, abs_of_pos hscale, abs_of_pos hnr,
    div_le_iff₀ hnr, mul_right_comm (signedUnits limit : ℝ), mul_le_mul_iff_left₀ hscale]
  have cast (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, cast, cast, abs_of_nonneg hc]

/-- The split outputs for all pressure cells and the limit suffice.
    The integer sum and product on the left are mathematical operations. -/
theorem pressure_from_words {n : ℕ} (hn : 0 < n) (p : Fin n → U64) (limit : U64)
    (hl : within 0#u64 limit = ok true) (hp : ∀ i, finite (p i) = ok true)
    (m : Fin n → I64) (s : Fin n → U32) (a : I64) (b : U32)
    (runs : ∀ i, split_bits (p i) = ok (m i, s i)) (cap : split_bits limit = ok (a, b)) :
    (∀ i, binary64ExponentField (p i) < 2047) ∧
    ((∑ i, (m i).val * (2 : ℤ)^(s i).val).natAbs ≤ (a.val * (2 : ℤ)^b.val).natAbs * n ↔
      |(∑ i, binary64Value (p i)) / (n : ℝ)| ≤ binary64Value limit) := by
  refine ⟨fun i => (finite_spec (p i)).mp (hp i), ?_⟩
  have h (i) := (split_value (runs i)).1
  simp only [h, (split_value cap).1, pressure_iff hn p limit hl]

end Mhd.Checkpoint
