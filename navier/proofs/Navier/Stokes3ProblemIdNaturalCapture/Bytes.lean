import Navier.Arithmetic.ShiftedLimb
import Navier.Stokes3ProblemIdCapture.Bytes

/-! The little-endian limb bytes in the order emitted by the magnitude writer. -/

namespace Navier.Stokes3ProblemIdNaturalCapture

open Aeneas Aeneas.Std
open Navier.SourceProofs.Inventory (radix value)
open Navier.SourceProofs.Arithmetic (value_digit)
open Navier.Stokes3ProblemIdCapture (fixedBytes minimalBytes)

set_option autoImplicit false
set_option maxHeartbeats 2000000

def selectedByte (limbs : Slice U64) (index : ℕ) : U8 :=
  ⟨((limbs.val[index / 8]!).bv >>> (8 * (index % 8))).setWidth 8⟩

theorem selected_byte_val (limbs : Slice U64) (index : ℕ) :
    (selectedByte limbs index).val = (limbs.val[index / 8]!).val / 256 ^ (index % 8) % 256 := by
  change (((limbs.val[index / 8]!).bv >>> (8 * (index % 8))).setWidth 8).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

private theorem selected_at_value (limbs : Slice U64) (index : ℕ) (inside : index < 8 * limbs.val.length) :
    (selectedByte limbs index).val = value limbs.val limbs.val.length / 256 ^ index % 256 := by
  have limbIndex : index / 8 < limbs.val.length := by omega
  have limbWord := value_digit limbs.val limbs.val.length (index / 8)
  rw [if_pos limbIndex] at limbWord
  have radix_bytes : radix = 256 ^ 8 := by decide
  have parts : (256 : ℕ) ^ index = radix ^ (index / 8) * 256 ^ (index % 8) := by
    rw [radix_bytes, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have divides : (256 : ℕ) ^ (index % 8) * 256 ∣ radix := by
    rw [← pow_succ, radix_bytes]
    exact pow_dvd_pow _ (by omega)
  have low_byte (n : ℕ) : (n % radix) / 256 ^ (index % 8) % 256 = n / 256 ^ (index % 8) % 256 := by
    rw [← Nat.mod_mul_right_div_self (n % radix), ← Nat.mod_mul_right_div_self n, Nat.mod_mod_of_dvd _ divides]
  rw [selected_byte_val, ← limbWord, low_byte, Nat.div_div_eq_div_mul, ← parts]

def descending (limbs : Slice U64) : ℕ → List U8
  | 0 => []
  | count + 1 => selectedByte limbs count :: descending limbs count

@[simp] theorem descending_length (limbs : Slice U64) (count : ℕ) : (descending limbs count).length = count := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [descending, List.length_cons, ih]

theorem descending_drop (limbs : Slice U64) (count skip : ℕ) :
    (descending limbs count).drop skip = descending limbs (count - skip) := by
  induction skip generalizing count with
  | zero => rfl
  | succ skip ih =>
    cases count with
    | zero => simp only [descending, List.drop_nil, Nat.zero_sub]
    | succ count => simpa only [descending, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub] using ih count

private theorem fixedBytes_front (count number : ℕ) :
    fixedBytes (count + 1) number = (number / 256 ^ count % 256) :: fixedBytes count number := by
  induction count generalizing number with
  | zero => simp [fixedBytes]
  | succ count ih =>
    change fixedBytes (count + 1) (number / 256) ++ [number % 256] = _
    rw [ih (number / 256), Nat.div_div_eq_div_mul, ← pow_succ']
    rfl

theorem descending_words (limbs : Slice U64) (count : ℕ) (inside : count ≤ 8 * limbs.val.length) :
    (descending limbs count).map UScalar.val = fixedBytes count (value limbs.val limbs.val.length) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [descending, List.map_cons, selected_at_value limbs count (by omega), ih (by omega), fixedBytes_front]

def trimmed (limbs : Slice U64) : List U8 :=
  (descending limbs (8 * limbs.val.length)).dropWhile (· == 0#u8)

theorem trimmed_words (limbs : Slice U64) :
    (trimmed limbs).map UScalar.val = minimalBytes (8 * limbs.val.length) (value limbs.val limbs.val.length) := by
  unfold trimmed minimalBytes
  rw [← descending_words limbs _ (Nat.le_refl _), List.dropWhile_map]
  have same : ((· == (0 : ℕ)) ∘ (UScalar.val : U8 → ℕ)) = (· == 0#u8) := by
    funext word
    change (word.val == 0) = (word == 0#u8)
    by_cases zero : word = 0#u8
    · subst word
      decide
    · have nonzero : word.val ≠ 0 := fun equal => zero (UScalar.eq_of_val_eq equal)
      simp [zero, nonzero]
  rw [same]

theorem trimmed_length (limbs : Slice U64) : (trimmed limbs).length ≤ 8 * limbs.val.length := by
  simpa only [trimmed, descending_length] using
    (List.dropWhile_sublist (p := (· == 0#u8)) (l := descending limbs (8 * limbs.val.length))).length_le

theorem trimmed_first (limbs : Slice U64) : (trimmed limbs).head? ≠ some 0#u8 := by
  have first := List.head?_dropWhile_not (· == 0#u8) (descending limbs (8 * limbs.val.length))
  intro zero
  unfold trimmed at zero
  rw [zero] at first
  simp at first

theorem trimmed_zero (limbs : Slice U64) (zero : value limbs.val limbs.val.length = 0) : trimmed limbs = [] := by
  have allZero (count : ℕ) : fixedBytes count 0 = List.replicate count 0 := by
    induction count with
    | zero => rfl
    | succ count ih =>
      rw [fixedBytes_front]
      simp only [Nat.zero_div, Nat.zero_mod, ih, List.replicate_succ]
  have represents := trimmed_words limbs
  rw [zero, minimalBytes, allZero, List.dropWhile_replicate] at represents
  simpa using represents

theorem limb_seam_control :
    let limbs : Slice U64 := ⟨[1#u64, 256#u64, 0#u64], by scalar_tac⟩
    (trimmed limbs).map UScalar.val = [1, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  decide

end Navier.Stokes3ProblemIdNaturalCapture

/-- info: 'Navier.Stokes3ProblemIdNaturalCapture.trimmed_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdNaturalCapture.trimmed_words
