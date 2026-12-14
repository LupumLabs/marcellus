import Navier.Arithmetic.LimbValue

/-! Indexed access to little-endian limb arrays and their natural value. -/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Inventory

namespace Navier.SourceProofs.Arithmetic.Limbs

set_option autoImplicit false

/-- A digit with its source array bound present in the type. -/
def arrayLimb {N : Std.Usize} (words : Array Std.U64 N) (index : Fin N.val) : Std.U64 :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

/-- The words beyond this threshold are still the initial zero words. -/
def ZeroSuffix {N : Std.Usize} (words : Array Std.U64 N) (start : Nat) : Prop :=
  ∀ index : Fin N.val, start ≤ index.val → arrayLimb words index = 0#u64

theorem array_limb_read {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize)
    (inside : index.val < N.val) :
    Array.index_usize words index = ok (arrayLimb words ⟨index.val, inside⟩) := by
  have within : index.val < words.val.length := by simpa using inside
  rw [read_limb words index inside, getElem!_pos words.val index.val within]
  rfl

theorem array_value_succ {N : Std.Usize} (words : Array Std.U64 N) (index : Fin N.val) :
    value words.val (index.val + 1) = value words.val index.val +
      (arrayLimb words index).val * radix ^ index.val := by
  have within : index.val < words.val.length := by rw [words.property]; exact index.isLt
  simp only [value_succ, getElem!_pos words.val index.val within, arrayLimb]

end Navier.SourceProofs.Arithmetic.Limbs
