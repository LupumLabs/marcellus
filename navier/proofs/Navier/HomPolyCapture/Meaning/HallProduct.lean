import Navier.HomPolyCapture.Meaning.HallRadius
import Navier.HomPolyCapture.Meaning.StrictProduct

/-! # Exact acceptance for Hall block products -/

namespace Navier.HomPolyCapture.Meaning.Hall

open Aeneas Aeneas.Std
open Navier.HomPolyCapture.Soundness (mag4Val)

set_option autoImplicit false

/-- Encode the low 64 bits in the first limb and zero the other three. -/
def word (n : ℕ) : Word :=
  Array.make 4#usize [⟨BitVec.ofNat 64 n⟩, 0#u64, 0#u64, 0#u64]

theorem word_val {n : ℕ} (h : n < 2 ^ 64) : mag4Val (word n) = n := by
  change n % 2 ^ 64 + 0 * 2 ^ 64 + 0 * 2 ^ 128 + 0 * 2 ^ 192 = n
  rw [Nat.mod_eq_of_lt h]
  simp

/-- Strict comparison is complete for arbitrary four-limb block operands. -/
theorem Block.accepted_iff (p : Block) :
    p.Accepted ↔ mag4Val p.cross * mag4Val p.cross < mag4Val p.first * mag4Val p.second := by
  exact strict_product_iff p.cross p.cross p.first p.second

end Navier.HomPolyCapture.Meaning.Hall

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.word_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.word_val

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.Block.accepted_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.Block.accepted_iff
