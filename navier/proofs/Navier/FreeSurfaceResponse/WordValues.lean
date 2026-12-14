import Navier.FreeSurfaceResponse.Parameters
import Navier.Semantics.BinaryEncoding

/-! Original finite binary64 words denote exact dyadics, including subnormals.
The nonfinite branch is a total default only; every physical interpretation
requires admission and never obtains authority from that default. -/

namespace Navier.FreeSurfaceResponse

open Navier.Semantics BinaryEncoding

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def wordValue (word : ℕ) : ℝ :=
  match decode .binary64 (word % 2^63) with
  | none => 0
  | some units => if word / 2^63 = 0 then (units : ℝ) / 2^1074 else -(units : ℝ) / 2^1074

def PositiveWord (word : ℕ) : Prop :=
  word < 2^63 ∧ word ≠ 0 ∧ word / 2^52 % 2048 ≠ 2047

theorem positiveWord_finite (word : ℕ) (admitted : PositiveWord word) :
    word < Format.binary64.infinity := by
  have exponent : word / 2^52 < 2048 := by
    apply (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2^52)).2
    norm_num at admitted ⊢
    exact admitted.1
  have notMax := admitted.2.2
  rw [Nat.mod_eq_of_lt exponent] at notMax
  have bound : word / 2^52 < 2047 := by omega
  have result := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2^52)).1 bound
  norm_num [Format.infinity, Format.maxScale, Format.hidden, Format.fractionBits] at result ⊢
  exact result

theorem wordValue_positive (word : ℕ) (admitted : PositiveWord word) : 0 < wordValue word := by
  have finite := positiveWord_finite word admitted
  obtain ⟨units, decoded⟩ : ∃ units, decode .binary64 word = some units := by
    simp [decode, finite]
  have zero : decode .binary64 0 = some 0 := rfl
  have positive := decode_strict_mono zero decoded (Nat.pos_of_ne_zero admitted.2.1)
  rw [wordValue, Nat.mod_eq_of_lt admitted.1, decoded]
  simp only [if_pos (Nat.div_eq_of_lt admitted.1)]
  exact div_pos (Nat.cast_pos.mpr positive) (by positivity)

/-- Six exact original words in the native order h,rho,mu,g,gamma,k0. -/
structure ParameterWords where
  bits : Fin 6 → ℕ
  admitted : ∀ i, PositiveWord (bits i)

def ParameterWords.parameters (words : ParameterWords) : Parameters where
  physical :=
    ⟨{depth := wordValue (words.bits 0), density := wordValue (words.bits 1),
      viscosity := wordValue (words.bits 2), gravity := wordValue (words.bits 3),
      surfaceTension := wordValue (words.bits 4)},
     {depth := wordValue_positive _ (words.admitted 0),
      density := wordValue_positive _ (words.admitted 1),
      viscosity := wordValue_positive _ (words.admitted 2),
      gravity := wordValue_positive _ (words.admitted 3),
      surfaceTension := wordValue_positive _ (words.admitted 4)}⟩
  fundamental := wordValue (words.bits 5)
  fundamental_pos := wordValue_positive _ (words.admitted 5)

theorem ParameterWords.original_parameters (words : ParameterWords) :
    (words.parameters.physical.1.depth, words.parameters.physical.1.density,
      words.parameters.physical.1.viscosity, words.parameters.physical.1.gravity,
      words.parameters.physical.1.surfaceTension, words.parameters.fundamental) =
    (wordValue (words.bits 0), wordValue (words.bits 1), wordValue (words.bits 2),
      wordValue (words.bits 3), wordValue (words.bits 4), wordValue (words.bits 5)) := rfl

end
end Navier.FreeSurfaceResponse
