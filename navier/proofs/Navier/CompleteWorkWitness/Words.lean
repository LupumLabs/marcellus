import Navier.CompleteWork.Scalar
import Navier.CompleteWorkWitness.TestPolynomial

/-! Full-domain meaning of the actual widened signed Q48 input conversion.
Unlike the old structural I64 multiplier, i64::MIN is admitted here. -/
namespace Navier.CompleteWorkWitness.Words
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem word_bounds (value : Std.I64) :
    -(2^63:ℤ)≤value.val ∧ value.val<2^63 := by
  have lower:=value.hmin
  have upper:=value.hmax
  norm_num at lower upper
  omega

theorem word_natAbs_bound (value : Std.I64) : value.val.natAbs≤2^63 := by
  have bound : |value.val|≤(2^63:ℤ) := abs_le.mpr ⟨(word_bounds value).1,by linarith [(word_bounds value).2]⟩
  rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
  exact_mod_cast bound

theorem widen_value (value : Std.I64) : (IScalar.cast .I128 value).val=value.val := by
  have limits : IScalar.min .I128≤value.val ∧ value.val≤IScalar.max .I128 := by
    have := word_bounds value
    scalar_tac
  have spec:=IScalar.cast_inBounds_spec .I128 value limits
  simpa only [lift,spec_ok] using spec

theorem hcast_nonnegative {ty : IScalarTy} (value : IScalar ty)
    (lower : 0≤value.val) (upper : value.val<2^64) :
    ((IScalar.hcast .U64 value).val:ℤ)=value.val := by
  rw [IScalar.hcast_val_eq]
  change (((value.val%18446744073709551616).toNat):ℤ)=value.val
  have upper' : value.val<18446744073709551616 := by norm_num at upper; exact upper
  rw [Int.emod_eq_of_lt lower upper',Int.toNat_of_nonneg lower]

theorem signed_word_exact (value : Std.I64) :
    free_surface.complete_work.paired_witness.signed_word value=ok (encodeSigned value.val) := by
  have small : value.val.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    exact lt_of_le_of_lt (word_natAbs_bound value) (by
      norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  by_cases negative : value<0#i64
  · have negative_value : value.val<0 := by
      simpa only [IScalar.lt_equiv,show (0#i64:Std.I64).val=0 from rfl] using negative
    have not_minimum : IScalar.cast .I128 value≠IScalar.min .I128 := by
      rw [widen_value]
      have lower:=(word_bounds value).1
      scalar_tac
    obtain ⟨negated,called,meaning⟩:=spec_imp_exists (IScalar.neg_step (IScalar.cast .I128 value) not_minimum)
    rw [widen_value] at meaning
    have mag_value : ((IScalar.hcast .U64 negated).val:ℤ)=-value.val := by
      rw [hcast_nonnegative negated (by omega) (by have := word_bounds value; omega),meaning]
    have mag_small := Encoded.word_small (IScalar.hcast .U64 negated)
    unfold free_surface.complete_work.paired_witness.signed_word
    change (-. IScalar.cast .I128 value)=ok negated at called
    rw [if_pos negative]
    simp only [lift,bind_tc_ok]
    rw [called,bind_tc_ok,bind_tc_ok,
      Representation.natural_encoded,bind_tc_ok,
      Encoded.from_parts_encoded _ _ mag_small]
    simp only [negative,decide_true]
    rw [mag_value,neg_neg]
    rfl
  · have nonnegative : 0≤value.val := by
      have h : ¬value.val<0 := by
        simpa only [IScalar.lt_equiv,show (0#i64:Std.I64).val=0 from rfl] using negative
      omega
    have mag_value:=hcast_nonnegative value nonnegative (by have := word_bounds value; omega)
    have mag_small := Encoded.word_small (IScalar.hcast .U64 value)
    unfold free_surface.complete_work.paired_witness.signed_word
    rw [if_neg negative,bind_tc_ok,Representation.natural_encoded,bind_tc_ok,
      Encoded.from_parts_encoded _ _ mag_small]
    simp only [negative,decide_false,if_neg (by decide : ¬false=true)]
    rw [mag_value]

theorem signed_word_minimum :
    free_surface.complete_work.paired_witness.signed_word ((-9223372036854775808)#i64)=
      ok (encodeSigned (-9223372036854775808)) := by
  exact signed_word_exact _

theorem signed_word_zero : free_surface.complete_work.paired_witness.signed_word 0#i64=ok (encodeSigned 0) := by
  exact signed_word_exact _

theorem q48_denominator_exact : free_surface.complete_work.paired_witness.Q48_DENOMINATOR=
    ok (281474976710656#u64) := by
  unfold free_surface.complete_work.paired_witness.Q48_DENOMINATOR
  rfl

end
end Navier.CompleteWorkWitness.Words
