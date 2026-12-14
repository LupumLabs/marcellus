import Max.Heat.EnclosureArithmetic

/-! Boundary cases of the captured endpoint selectors. -/

namespace Max.EnclosureArithmetic

open Aeneas Aeneas.Std Result
open MaxEnclosureArithmeticSource MaxEnclosureArithmeticSource.heat.enclosure

/-- An outward step from either last finite word refuses the interval. -/
theorem directed_refuses_infinite_endpoints :
    directed_bounds 0x7fefffffffffffff#u64 .gt = ok none ∧
    directed_bounds 0xffefffffffffffff#u64 .lt = ok none :=
  ⟨rfl, rfl⟩

/-- The retained zero endpoint preserves its bit pattern while the other
endpoint steps into the subnormals. -/
theorem directed_signed_zero_steps :
    directed_bounds 0x8000000000000000#u64 .gt =
      ok (some ⟨0x8000000000000000#u64, 1#u64⟩) ∧
    directed_bounds 0#u64 .lt = ok (some ⟨0x8000000000000001#u64, 0#u64⟩) :=
  ⟨rfl, rfl⟩

private def proposedRoot (word : U64) : FloatOps :=
  ⟨fun _ _ => 0#u64, fun _ _ => 0#u64, fun _ => word⟩

/-- A root too low or too high cannot pass even after the captured export
steps once in its chosen direction. -/
theorem checked_sqrt_refuses_inaccurate_proposals :
    sqrt_bounds (proposedRoot 0x3ff0000000000000#u64) 0x4000000000000000#u64 = ok none ∧
    sqrt_bounds (proposedRoot 0x4000000000000000#u64) 0x4000000000000000#u64 = ok none := by
  constructor
  all_goals
    unfold sqrt_bounds
    simp only [max.binary64.sqrt, proposedRoot, max.binary64.to_bits,
      max.binary64.is_finite, max.binary64.ge_zero, massert, bind_tc_ok]
    unfold product.brackets_square_root MaxProductOrderSource.heat.enclosure.product.brackets_square_root
    rw [show MaxProductOrderSource.heat.enclosure.product.brackets_square_root.NEGATIVE_ZERO_BITS =
      ok 0x8000000000000000#u64 by
      unfold MaxProductOrderSource.heat.enclosure.product.brackets_square_root.NEGATIVE_ZERO_BITS
      rfl]
    rfl

end Max.EnclosureArithmetic
