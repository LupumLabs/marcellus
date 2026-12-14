import Navier.Stokes3ViscosityProducerCapture.LimbOrder

/-! Integer magnitude and high-word support are equivalent capacity statements. -/

open Aeneas Aeneas.Std

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false

theorem suffix_of_capacity (words : Words) (start : Nat) (small : wordsValue words < radix ^ start) :
    ZeroSuffix words start := by
  intro j after
  have lowerPrefix := prefix_mono words.val (show j.val + 1 ≤ 160 from j.isLt)
  have split := value_array_succ words j
  have powers : radix ^ start ≤ radix ^ j.val := Nat.pow_le_pow_right (by decide) after
  have zero : (limb words j).val = 0 := by
    change value words.val 160 < radix ^ start at small
    nlinarith
  exact UScalar.eq_of_val_eq zero

theorem capacity_of_suffix (words : Words) (start : Nat) (inside : start ≤ 160)
    (suffix : ZeroSuffix words start) : wordsValue words < radix ^ start := by
  change value words.val 160 < _
  rw [prefix_suffix words start 160 inside le_rfl suffix]
  exact prefix_bound _ _

theorem length_capacity (words : Words) (n : Usize) (meaning : LengthMeaning words n) :
    wordsValue words < radix ^ n.val := capacity_of_suffix words n.val meaning.1 meaning.2.1

theorem active_double_capacity (number length : Nat) (small : number < radix ^ length) :
    2 * number < radix ^ (length + 1) := by
  rw [pow_succ]
  have base : 2 ≤ radix := by decide
  have positive : 0 < radix ^ length := pow_pos (by decide) _
  nlinarith

end Navier.Stokes3ViscosityProducerCapture
