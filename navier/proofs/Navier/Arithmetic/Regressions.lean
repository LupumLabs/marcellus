import Navier.Arithmetic.Rounding
import Navier.Arithmetic.Product
import Navier.Arithmetic.ShiftedLimb

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.SourceProofs.Arithmetic.Regressions

private def single (word : Std.U64) : reference.Register 1#usize :=
  ⟨⟨[word], by simp⟩⟩

private theorem single_value (word : Std.U64) : denote (single word) = word.val := by
  simp [denote, single, value_succ, value_zero]

theorem maximal_product :
    ∃ returned, reference.Register.mul_word (single 18446744073709551615#u64)
        18446744073709551615#u64 = ok returned ∧
      denote returned.1 = 1 ∧ returned.2.val = radix - 2 := by
  obtain ⟨⟨low, high⟩, actual, equation⟩ := spec_imp_exists
    (mul_word_spec (single 18446744073709551615#u64) 18446744073709551615#u64)
  have bounded := denote_bound low
  dsimp only at equation
  norm_num [single_value, radix] at equation bounded
  refine ⟨(low, high), actual, ?_, ?_⟩ <;> dsimp only <;> norm_num [radix] <;> omega

theorem zero_width_product (register : reference.Register 0#usize) (factor : Std.U64) :
    ∃ returned, reference.Register.mul_word register factor = ok returned ∧
      denote returned.1 = 0 ∧ returned.2 = 0#u64 := by
  obtain ⟨⟨low, high⟩, actual, equation⟩ := spec_imp_exists (mul_word_spec register factor)
  have empty : denote low = 0 := value_zero _
  have source : denote register = 0 := value_zero _
  simp only [source, zero_mul, empty] at equation
  refine ⟨(low, high), actual, empty, ?_⟩
  have high_zero : high.val = 0 := by simpa using equation
  dsimp only
  scalar_tac

theorem spill_beyond_register :
    ∃ returned, reference.Register.shifted_limb (single 18446744073709551615#u64)
        63#usize 1#usize = ok returned ∧ returned.val = 2 ^ 63 - 1 := by
  obtain ⟨returned, actual, value⟩ := spec_imp_exists
    (shifted_limb_spec (single 18446744073709551615#u64) 63#usize 1#usize)
  refine ⟨returned, actual, ?_⟩
  norm_num [single_value, radix] at value ⊢
  exact value

theorem midpoint_rounds_down_to_even :
    ∃ returned, reference.Register.div_round_ties_even (single 2#u64) (single 4#u64) =
        ok returned ∧ denote returned = 0 := by
  obtain ⟨returned, actual, specification⟩ := div_round_ties_even_exact
    (single 2#u64) (single 4#u64) (by norm_num [single_value])
  refine ⟨returned, actual, ?_⟩
  simp only [Navier.Semantics.NearestRounding.NearestEven, single_value, Nat.dist] at specification
  norm_num at specification
  omega

theorem midpoint_rounds_up_to_even :
    ∃ returned, reference.Register.div_round_ties_even (single 6#u64) (single 4#u64) =
        ok returned ∧ denote returned = 2 := by
  obtain ⟨returned, actual, specification⟩ := div_round_ties_even_exact
    (single 6#u64) (single 4#u64) (by norm_num [single_value])
  refine ⟨returned, actual, ?_⟩
  simp only [Navier.Semantics.NearestRounding.NearestEven, single_value, Nat.dist] at specification
  norm_num at specification
  omega

end Navier.SourceProofs.Arithmetic.Regressions

/-- info: 'Navier.SourceProofs.Arithmetic.Regressions.maximal_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.Regressions.maximal_product
/-- info: 'Navier.SourceProofs.Arithmetic.Regressions.zero_width_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.Regressions.zero_width_product
/-- info: 'Navier.SourceProofs.Arithmetic.Regressions.spill_beyond_register' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.Regressions.spill_beyond_register

/-- info: 'Navier.SourceProofs.Arithmetic.Regressions.midpoint_rounds_down_to_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Regressions.midpoint_rounds_down_to_even

/-- info: 'Navier.SourceProofs.Arithmetic.Regressions.midpoint_rounds_up_to_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Regressions.midpoint_rounds_up_to_even
