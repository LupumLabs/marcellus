import Navier.FreeSurfaceResponse.WordValues

/-! Exact normalized binary64 time words, including either signed zero.
Admission supplies a finite dyadic in [0,1]. It never replaces that dyadic by
an intended rational collocation node.
-/

namespace Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord

open Navier.Semantics BinaryEncoding

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def oneBits : ℕ := 0x3ff0000000000000

def Admitted (word : ℕ) : Prop :=
  word % 2 ^ 63 ≤ oneBits ∧ (word / 2 ^ 63 = 0 ∨ word % 2 ^ 63 = 0)

theorem one_decoded : decode .binary64 oneBits = some (2 ^ 1074) := by
  set_option exponentiation.threshold 2048 in decide

theorem finite (word : ℕ) (admitted : Admitted word) :
    word / 2 ^ 52 % 2048 ≠ 2047 := by
  obtain ⟨magnitudeBound, _⟩ := admitted
  norm_num [oneBits] at magnitudeBound ⊢
  omega

theorem signed_zero (word : ℕ) (magnitudeZero : word % 2 ^ 63 = 0) : wordValue word = 0 := by
  have zero : decode .binary64 0 = some 0 := rfl
  rw [wordValue, magnitudeZero, zero]
  simp

theorem decoded_value (word : ℕ) (admitted : Admitted word) :
    ∃ units : ℕ, decode .binary64 (word % 2 ^ 63) = some units ∧ units ≤ 2 ^ 1074 ∧
      wordValue word = (units : ℝ) / 2 ^ 1074 := by
  obtain ⟨magnitudeBound, signAllowed⟩ := admitted
  have oneFinite : oneBits < Format.binary64.infinity := by decide
  have finiteMagnitude : word % 2 ^ 63 < Format.binary64.infinity :=
    magnitudeBound.trans_lt oneFinite
  obtain ⟨units, decoded⟩ : ∃ units, decode .binary64 (word % 2 ^ 63) = some units := by
    simp only [decode, if_pos finiteMagnitude]
    exact ⟨_, rfl⟩
  have unitsBound : units ≤ 2 ^ 1074 := by
    rcases Nat.lt_or_eq_of_le magnitudeBound with strict | same
    · exact Nat.le_of_lt (decode_strict_mono decoded one_decoded strict)
    · rw [same, one_decoded] at decoded
      exact le_of_eq (Option.some.inj decoded).symm
  refine ⟨units, decoded, unitsBound, ?_⟩
  rw [wordValue, decoded]
  rcases signAllowed with signZero | magnitudeZero
  · simp only [if_pos signZero]
  · have unitsZero : units = 0 := by
      rw [magnitudeZero] at decoded
      have zero : decode .binary64 0 = some 0 := rfl
      rw [zero] at decoded
      exact (Option.some.inj decoded).symm
    simp only [unitsZero, Nat.cast_zero, zero_div, neg_zero, ite_self]

theorem range (word : ℕ) (admitted : Admitted word) : 0 ≤ wordValue word ∧ wordValue word ≤ 1 := by
  obtain ⟨units, _, upper, value⟩ := decoded_value word admitted
  rw [value]
  refine ⟨by positivity, ?_⟩
  apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ 1074)).2
  exact_mod_cast upper

/-- No admitted dyadic time is literally the rational Radau node 1/3. In
particular, the binary64 encoding usually written `1.0/3.0` must stay dyadic. -/
theorem not_one_third (word : ℕ) (admitted : Admitted word) : wordValue word ≠ (1 : ℝ) / 3 := by
  obtain ⟨units, _, _, value⟩ := decoded_value word admitted
  intro equal
  rw [value] at equal
  have realEquality : 3 * (units : ℝ) = (2 : ℝ) ^ 1074 := by
    have crossed := (div_eq_div_iff
      (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) (by norm_num : (3 : ℝ) ≠ 0)).mp equal
    simpa only [one_mul, mul_comm] using crossed
  have naturalEquality : 3 * units = 2 ^ 1074 := by
    set_option exponentiation.threshold 2048 in exact_mod_cast realEquality
  have remainder : (2 ^ 1074 : ℕ) % 3 = 1 := by
    set_option exponentiation.threshold 2048 in decide
  have impossible := congrArg (fun value : ℕ => value % 3) naturalEquality
  rw [Nat.mul_mod, remainder] at impossible
  norm_num at impossible

end
end Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord
