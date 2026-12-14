import Navier.Semantics.NearestRounding
import Mathlib.Tactic.Ring

/-! Binary word packing on a selected lattice, in minimum subnormal units. -/

namespace Navier.Semantics.BinaryEncoding

inductive Format where
  | binary32
  | binary64
  deriving DecidableEq

def Format.fractionBits : Format → Nat
  | .binary32 => 23
  | .binary64 => 52

def Format.maxScale : Format → Nat
  | .binary32 => 253
  | .binary64 => 2045

def Format.signBit : Format → Nat
  | .binary32 => 2 ^ 31
  | .binary64 => 2 ^ 63

def negativeBit (format : Format) (word : Nat) : Bool := decide (word / format.signBit ≠ 0)

def Format.hidden (format : Format) : Nat := 2 ^ format.fractionBits

def Format.infinity (format : Format) : Nat := (format.maxScale + 2) * format.hidden

def Valid (format : Format) (scale significand : Nat) : Prop :=
  scale ≤ format.maxScale ∧ significand ≤ 2 * format.hidden ∧
    (scale = 0 ∨ format.hidden ≤ significand)

def magnitudeBits (format : Format) (scale significand : Nat) : Nat :=
  scale * format.hidden + significand

theorem magnitudeBits_parity (format : Format) (scale significand : Nat) :
    magnitudeBits format scale significand % 2 = significand % 2 := by
  cases format <;> simp [magnitudeBits, Nat.add_mod, Nat.mul_mod, Format.hidden, Format.fractionBits]

def bits (format : Format) (negative : Bool) (scale significand : Nat) : Nat :=
  (if negative then format.signBit else 0) + magnitudeBits format scale significand

private def units (format : Format) (magnitude : Nat) : Nat :=
  let exponent := magnitude / format.hidden
  let fraction := magnitude % format.hidden
  if exponent = 0 then fraction else (format.hidden + fraction) * 2 ^ (exponent - 1)

theorem magnitude_bound {format : Format} {scale significand : Nat}
    (valid : Valid format scale significand) :
    magnitudeBits format scale significand ≤ format.infinity := by
  unfold magnitudeBits Format.infinity
  have := Nat.mul_le_mul_right format.hidden valid.1
  nlinarith [valid.2.1]

theorem overflow_iff {format : Format} {scale significand : Nat}
    (valid : Valid format scale significand) :
    magnitudeBits format scale significand = format.infinity ↔
      scale = format.maxScale ∧ significand = 2 * format.hidden := by
  have positive : 0 < format.hidden := Nat.two_pow_pos _
  unfold magnitudeBits Format.infinity
  constructor
  · intro eq
    have := valid.1
    have := valid.2.1
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩
    ring

private theorem encoded_units {format : Format} {scale significand : Nat}
    (valid : Valid format scale significand) :
    units format (magnitudeBits format scale significand) = significand * 2 ^ scale := by
  have positive : 0 < format.hidden := Nat.two_pow_pos _
  by_cases small : significand < format.hidden
  · have zero : scale = 0 := by rcases valid.2.2 with zero | normal; exact zero; omega
    simp [units, magnitudeBits, zero, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
  · have lower : format.hidden ≤ significand := by omega
    by_cases carry : significand = 2 * format.hidden
    · subst significand
      have exp : (scale * format.hidden + 2 * format.hidden) / format.hidden = scale + 2 := by
        rw [← Nat.add_mul, Nat.mul_div_left _ positive]
      have frac : (scale * format.hidden + 2 * format.hidden) % format.hidden = 0 := by
        rw [← Nat.add_mul, Nat.mul_mod_left]
      simp only [units, magnitudeBits, exp, frac, Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero]
      have exponent : scale + 2 - 1 = scale + 1 := by omega
      rw [exponent, pow_succ]
      ring
    · have reduced : significand - format.hidden < format.hidden := by have := valid.2.1; omega
      have split : significand = format.hidden + (significand - format.hidden) := by omega
      have repr : scale * format.hidden + significand =
          (scale + 1) * format.hidden + (significand - format.hidden) := by
        rw [Nat.add_mul, one_mul]; omega
      have exp : (scale * format.hidden + significand) / format.hidden = scale + 1 := by
        rw [repr, Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt reduced]
        omega
      have frac : (scale * format.hidden + significand) % format.hidden = significand - format.hidden := by
        rw [repr, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt reduced]
      simp only [units, magnitudeBits, exp, frac, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [← split]

theorem sign_separate {format : Format} {scale significand : Nat}
    (valid : Valid format scale significand) :
    magnitudeBits format scale significand < format.signBit := by
  have bound := magnitude_bound valid
  have limit : format.infinity < format.signBit := by
    cases format <;> norm_num [Format.infinity, Format.maxScale, Format.hidden,
      Format.fractionBits, Format.signBit]
  omega

theorem bits_magnitude {format : Format} {scale significand : Nat} (negative : Bool)
    (valid : Valid format scale significand) :
    bits format negative scale significand % format.signBit = magnitudeBits format scale significand := by
  have bound := sign_separate valid
  cases negative <;> simp [bits, Nat.mod_eq_of_lt bound]

theorem signed_zero (format : Format) (negative : Bool) :
    bits format negative 0 0 = if negative then format.signBit else 0 := by
  simp [bits, magnitudeBits]

/-- Only finite magnitudes have an integer value in minimum subnormal units. -/
def decode (format : Format) (magnitude : Nat) : Option Nat :=
  if magnitude < format.infinity then some (units format magnitude) else none

private theorem units_strictMono (format : Format) : StrictMono (units format) := by
  intro a b ordered
  have positive : 0 < format.hidden := Nat.two_pow_pos _
  have ar := Nat.mod_lt a positive
  have br := Nat.mod_lt b positive
  have ap := Nat.div_add_mod a format.hidden
  have bp := Nat.div_add_mod b format.hidden
  have exponents : a / format.hidden ≤ b / format.hidden :=
    Nat.div_le_div_right (Nat.le_of_lt ordered)
  by_cases same : a / format.hidden = b / format.hidden
  · have fractions : a % format.hidden < b % format.hidden := by
      rw [same] at ap
      omega
    dsimp only [units]
    rw [same]
    by_cases zero : b / format.hidden = 0
    · simpa only [if_pos zero] using fractions
    · simp only [if_neg zero]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have strict : a / format.hidden < b / format.hidden := by omega
    have bnormal : b / format.hidden ≠ 0 := Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt strict)
    dsimp only [units]
    rw [if_neg bnormal]
    by_cases azero : a / format.hidden = 0
    · rw [if_pos azero]
      exact ar.trans_le ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
        (Nat.mul_le_mul_right _ (by omega)))
    · rw [if_neg azero]
      have exponent : a / format.hidden - 1 + 1 = a / format.hidden :=
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr azero)
      calc
        _ < (2 * format.hidden) * 2 ^ (a / format.hidden - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = format.hidden * 2 ^ (a / format.hidden) := by
          conv_rhs => rw [← exponent, pow_succ]
          ring
        _ ≤ format.hidden * 2 ^ (b / format.hidden - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem decode_strict_mono {format : Format} {a b x y : Nat}
    (left : decode format a = some x) (right : decode format b = some y)
    (ordered : a < b) : x < y := by
  have ax : units format a = x := by
    unfold decode at left
    split at left
    · exact Option.some.inj left
    · cases left
  have by' : units format b = y := by
    unfold decode at right
    split at right
    · exact Option.some.inj right
    · cases right
  rw [← ax, ← by']
  exact units_strictMono format ordered

theorem encode_decode {format : Format} {scale significand : Nat}
    (valid : Valid format scale significand) :
    decode format (magnitudeBits format scale significand) =
      if scale = format.maxScale ∧ significand = 2 * format.hidden then none
      else some (significand * 2 ^ scale) := by
  have bound := magnitude_bound valid
  have overflow := overflow_iff valid
  unfold decode
  rw [encoded_units valid]
  split_ifs <;> simp_all; omega

theorem decode_point {format : Format} {word output : Nat}
    (finite : decode format word = some output) :
    ∃ scale significand, Valid format scale significand ∧
      word = magnitudeBits format scale significand ∧ output = significand * 2 ^ scale := by
  have bounded : word < format.infinity := by
    by_contra outside
    simp [decode, outside] at finite
  have positive : 0 < format.hidden := Nat.two_pow_pos _
  have exponent_bound : word / format.hidden < format.maxScale + 2 :=
    (Nat.div_lt_iff_lt_mul positive).mpr bounded
  have fraction_bound : word % format.hidden < format.hidden := Nat.mod_lt _ positive
  have representation : ∃ scale significand, Valid format scale significand ∧
      word = magnitudeBits format scale significand := by
    by_cases subnormal : word / format.hidden = 0
    · have small : word < format.hidden := by
        have alternatives := Nat.div_eq_zero_iff.mp subnormal
        omega
      exact ⟨0, word, ⟨by omega, by omega, Or.inl rfl⟩, by simp [magnitudeBits]⟩
    · refine ⟨word / format.hidden - 1, format.hidden + word % format.hidden,
        ⟨by omega, by omega, Or.inr (by omega)⟩, ?_⟩
      have parts := Nat.div_add_mod word format.hidden
      have successor : word / format.hidden = (word / format.hidden - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr subnormal)).symm
      unfold magnitudeBits
      nlinarith
  obtain ⟨scale, significand, valid, word_eq⟩ := representation
  refine ⟨scale, significand, valid, word_eq, ?_⟩
  rw [word_eq, encode_decode valid] at finite
  split_ifs at finite
  exact (Option.some.inj finite).symm

theorem lattice_error {format : Format} {scale significand n d output : Nat}
    (valid : Valid format scale significand)
    (finite : decode format (magnitudeBits format scale significand) = some output)
    (rounded : NearestRounding.NearestEven n d significand) :
    2 * Nat.dist (n * 2 ^ scale) (output * d) ≤ d * 2 ^ scale := by
  rw [encode_decode valid] at finite
  split_ifs at finite with overflow
  have value := Option.some.inj finite
  rw [← value, Nat.mul_right_comm significand, Nat.dist_mul_right]
  have := Nat.mul_le_mul_right (2 ^ scale) rounded.1
  nlinarith only [this]

end Navier.Semantics.BinaryEncoding

/-- info: 'Navier.Semantics.BinaryEncoding.magnitude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.magnitude_bound

/-- info: 'Navier.Semantics.BinaryEncoding.overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.overflow_iff

/-- info: 'Navier.Semantics.BinaryEncoding.sign_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.sign_separate

/-- info: 'Navier.Semantics.BinaryEncoding.signed_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.signed_zero

/-- info: 'Navier.Semantics.BinaryEncoding.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.encode_decode

/-- info: 'Navier.Semantics.BinaryEncoding.lattice_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.lattice_error

/-- info: 'Navier.Semantics.BinaryEncoding.bits_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.bits_magnitude

/-- info: 'Navier.Semantics.BinaryEncoding.decode_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.decode_point

/-- info: 'Navier.Semantics.BinaryEncoding.negativeBit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.negativeBit

/-- info: 'Navier.Semantics.BinaryEncoding.decode_strict_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.decode_strict_mono

/-- info: 'Navier.Semantics.BinaryEncoding.magnitudeBits_parity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BinaryEncoding.magnitudeBits_parity
