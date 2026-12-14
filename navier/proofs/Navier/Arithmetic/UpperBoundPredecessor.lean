import Navier.Arithmetic.UpperBoundEnclosure

/-! The actual generated total predecessor discharges the lower-enclosure
premises for checked addition, multiplication, and division. -/

namespace Navier.SourceProofs.Arithmetic.UpperBoundPredecessor

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Handoff.Rounding
open Navier.SourceProofs.Arithmetic.UpperBoundEnclosure

private theorem saturating_sub_one_val (word : Std.U64) :
    (core.num.U64.saturating_sub word 1#u64).val = word.val - 1 := by
  change (BitVec.ofNat UScalarTy.U64.numBits
    (max 0 (word.val - (1#u64).val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.zero_max, Nat.mod_eq_of_lt]
  · rfl
  · exact lt_of_le_of_lt (Nat.sub_le _ _) word.hBounds

theorem predecessor_call (bound : reference.observation.upper.UpperBound) :
    reference.observation.upper.UpperBound.predecessor bound =
      ok ⟨core.num.U64.saturating_sub bound.bits 1#u64⟩ := rfl

theorem predecessor_bits_of_success
    (bound returned : reference.observation.upper.UpperBound)
    (actual : reference.observation.upper.UpperBound.predecessor bound = ok returned) :
    returned.bits.val = bound.bits.val - 1 := by
  rw [predecessor_call] at actual
  have same :
      (⟨core.num.U64.saturating_sub bound.bits 1#u64⟩ :
        reference.observation.upper.UpperBound) = returned := Result.ok.inj actual
  rw [← same]
  exact saturating_sub_one_val bound.bits

theorem predecessor_spec (bound : reference.observation.upper.UpperBound)
    (finite : FiniteWord bound.bits) :
    reference.observation.upper.UpperBound.predecessor bound ⦃ returned =>
      FiniteWord returned.bits ∧ returned.bits.val = bound.bits.val - 1 ⦄ := by
  have previous := saturating_sub_one_val bound.bits
  simp only [predecessor_call, spec_ok]
  refine ⟨?_, previous⟩
  unfold FiniteWord at finite ⊢
  rw [previous]
  omega

theorem add_predecessor_enclosure
    (left right returned lower : reference.observation.upper.UpperBound)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (actual : reference.observation.upper.UpperBound.add left right = ok (.Ok returned))
    (actual_predecessor :
      reference.observation.upper.UpperBound.predecessor returned = ok lower) :
    FiniteWord lower.bits ∧ value lower.bits ≤ value left.bits + value right.bits := by
  exact UpperBoundEnclosure.add_predecessor_lower left right returned lower.bits
    finite_left finite_right actual
    (predecessor_bits_of_success returned lower actual_predecessor)

theorem multiply_predecessor_enclosure
    (left right returned lower : reference.observation.upper.UpperBound)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (actual : reference.observation.upper.UpperBound.multiply left right = ok (.Ok returned))
    (actual_predecessor :
      reference.observation.upper.UpperBound.predecessor returned = ok lower) :
    FiniteWord lower.bits ∧ value lower.bits ≤ value left.bits * value right.bits := by
  exact UpperBoundEnclosure.multiply_predecessor_lower left right returned lower.bits
    finite_left finite_right actual
    (predecessor_bits_of_success returned lower actual_predecessor)

theorem divide_predecessor_enclosure
    (numerator denominator returned lower : reference.observation.upper.UpperBound)
    (finite_numerator : FiniteWord numerator.bits)
    (finite_denominator : FiniteWord denominator.bits)
    (actual : reference.observation.upper.UpperBound.divide numerator denominator = ok (.Ok returned))
    (actual_predecessor :
      reference.observation.upper.UpperBound.predecessor returned = ok lower) :
    FiniteWord lower.bits ∧ value lower.bits ≤ value numerator.bits / value denominator.bits := by
  exact UpperBoundEnclosure.divide_predecessor_lower numerator denominator returned lower.bits
    finite_numerator finite_denominator actual
    (predecessor_bits_of_success returned lower actual_predecessor)

theorem predecessor_zero :
    reference.observation.upper.UpperBound.predecessor ⟨0#u64⟩ = ok ⟨0#u64⟩ := rfl

theorem predecessor_first_subnormal :
    reference.observation.upper.UpperBound.predecessor ⟨1#u64⟩ = ok ⟨0#u64⟩ := rfl

end Navier.SourceProofs.Arithmetic.UpperBoundPredecessor

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.predecessor_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.predecessor_call

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.predecessor_bits_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.predecessor_bits_of_success

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.predecessor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.predecessor_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.add_predecessor_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.add_predecessor_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.multiply_predecessor_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.multiply_predecessor_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.divide_predecessor_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundPredecessor.divide_predecessor_enclosure
