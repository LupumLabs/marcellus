import Navier.PoloidalCompleteWork.Arithmetic
import Navier.PoloidalCompleteWork.Control
import Navier.CompleteWork.Kernel

/-! Actual local checked arithmetic leaves. Capacity refusals remain permitted;
only successful values acquire their exact arithmetic meaning. -/
namespace Navier.PoloidalCompleteWork.Kernel
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem from_parts_spec (negative : Bool) (magnitude : Natural) :
    free_surface.complete_work.arithmetic.Signed.from_parts negative magnitude ⦃ out =>
      Canonical out ∧ signedValue out=
        if negative then -(natValue magnitude:ℤ) else (natValue magnitude:ℤ) ⦄ := by
  rw [Arithmetic.signed_from_parts_eq]
  exact Navier.CompleteWork.Kernel.from_parts_spec negative magnitude

theorem register_clone (a : Natural) : reference.Register.Insts.CoreCloneClone.clone a=ok a := by
  rw [Arithmetic.register_clone_eq]
  exact Navier.SourceProofs.Arithmetic.clone_spec a

theorem signed_clone (a : Signed) :
    free_surface.complete_work.arithmetic.Signed.Insts.CoreCloneClone.clone a=ok a := by
  rw [Arithmetic.signed_clone_eq]
  exact Navier.FreeSurface.ResidualArithmetic.signed_clone_spec a

theorem negate_spec (a : Signed) :
    free_surface.complete_work.arithmetic.Signed.negate a ⦃ out =>
      Canonical out ∧ signedValue out= -signedValue a ⦄ := by
  rw [Arithmetic.signed_negate_eq]
  exact Navier.FreeSurface.ResidualArithmetic.negate_spec a

theorem is_zero_spec (a : Natural) :
    reference.Register.is_zero a ⦃ out => out=true ↔ natValue a=0 ⦄ := by
  rw [Arithmetic.register_is_zero_eq]
  exact Navier.FreeSurface.ResidualArithmetic.is_zero_spec a

theorem signed_magnitude (a : Signed) :
    free_surface.complete_work.arithmetic.Signed.impl.magnitude a=ok a.magnitude := by
  rw [Arithmetic.signed_magnitude_eq]
  exact Navier.FreeSurface.ResidualArithmetic.magnitude_spec a

theorem signed_is_negative (a : Signed) :
    free_surface.complete_work.arithmetic.Signed.is_negative a=ok a.negative := by
  rw [Arithmetic.signed_is_negative_eq]
  exact Navier.FreeSurface.ResidualArithmetic.is_negative_spec a

theorem natural_spec (word : Std.U64) :
    free_surface.complete_work.poloidal.natural word ⦃ out => natValue out=word.val ⦄ := by
  rw [free_surface.complete_work.poloidal.natural,Arithmetic.natural_eq]
  exact Navier.FreeSurface.ResidualArithmetic.natural_spec word

theorem product_spec (a b : Natural) (stage : free_surface.complete_work.poloidal.PoloidalStage) :
    free_surface.complete_work.poloidal.product a b stage ⦃ reply =>
      ReplyMeaning (fun out => natValue out=natValue a*natValue b) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.multiply_spec a b)
  unfold free_surface.complete_work.poloidal.product
  rw [Arithmetic.multiply_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.poloidal.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.NaturalReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.poloidal.checked,ReplyMeaning,spec_ok]

theorem times_spec (a : Natural) (word : Std.U64) (stage : free_surface.complete_work.poloidal.PoloidalStage) :
    free_surface.complete_work.poloidal.times a word stage ⦃ reply =>
      ReplyMeaning (fun out => natValue out=natValue a*word.val) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.mul_word_spec a word)
  unfold free_surface.complete_work.poloidal.times
  rw [Arithmetic.mul_word_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.poloidal.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.NaturalReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.poloidal.checked,ReplyMeaning,spec_ok]

theorem add_spec (a b : Signed) (stage : free_surface.complete_work.poloidal.PoloidalStage) :
    free_surface.complete_work.poloidal.add a b stage ⦃ reply =>
      ReplyMeaning (fun out => Canonical out ∧ signedValue out=signedValue a+signedValue b) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_add_spec a b)
  unfold free_surface.complete_work.poloidal.add
  rw [Arithmetic.signed_add_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.poloidal.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.SignedReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.poloidal.checked,ReplyMeaning,spec_ok]

theorem multiply_spec (a b : Signed) (stage : free_surface.complete_work.poloidal.PoloidalStage) :
    free_surface.complete_work.poloidal.multiply a b stage ⦃ reply =>
      ReplyMeaning (fun out => Canonical out ∧ signedValue out=signedValue a*signedValue b) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_multiply_spec a b)
  unfold free_surface.complete_work.poloidal.multiply
  rw [Arithmetic.signed_multiply_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.poloidal.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.SignedReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.poloidal.checked,ReplyMeaning,spec_ok]

theorem positive_spec (a : Natural) (stage : free_surface.complete_work.poloidal.PoloidalStage) :
    free_surface.complete_work.poloidal.positive a stage ⦃ reply =>
      ReplyMeaning (fun out => out=a ∧ 0<natValue out) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.nonzero_new_spec a)
  unfold free_surface.complete_work.poloidal.positive
  rw [Arithmetic.nonzero_register_new_eq,called,bind_tc_ok]
  change reply=(if natValue a=0 then none else some a) at meaning
  by_cases zero : natValue a=0
  · simp only [zero,↓reduceIte] at meaning
    subst reply
    simp only [ReplyMeaning,spec_ok]
  · simp only [zero,↓reduceIte] at meaning
    subst reply
    simp only [ReplyMeaning,spec_ok]
    exact ⟨trivial,Nat.pos_of_ne_zero zero⟩

theorem checked_scale_spec (a : Signed) (b : Natural) (stage : Stage) :
    (do
      let reply ← free_surface.complete_work.arithmetic.Signed.scale a b
      free_surface.complete_work.poloidal.checked reply stage) ⦃ reply =>
      ReplyMeaning (fun out => Canonical out ∧ signedValue out=signedValue a*(natValue b:ℤ)) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_scale_spec a b)
  rw [Arithmetic.signed_scale_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.poloidal.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.SignedReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.poloidal.checked,ReplyMeaning,spec_ok]

theorem checked_scale_word_spec (a : Signed) (b : Std.U64) (stage : Stage) :
    (do
      let reply ← free_surface.complete_work.arithmetic.Signed.scale_word a b
      free_surface.complete_work.poloidal.checked reply stage) ⦃ reply =>
      ReplyMeaning (fun out => Canonical out ∧ signedValue out=signedValue a*(b.val:ℤ)) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_scale_word_spec a b)
  rw [Arithmetic.signed_scale_word_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.poloidal.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.SignedReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.poloidal.checked,ReplyMeaning,spec_ok]

private theorem hcast_nonnegative (word : Std.I64) (nonnegative : 0≤word.val) :
    ((IScalar.hcast .U64 word).val:ℤ)=word.val := by
  rw [IScalar.hcast_val_eq]
  have upper : word.val<18446744073709551616 := by
    have bound := word.hmax
    norm_num at bound
    omega
  change (((word.val%18446744073709551616).toNat):ℤ)=word.val
  rw [Int.emod_eq_of_lt nonnegative upper,Int.toNat_of_nonneg nonnegative]

theorem scale_spec (a : Signed) (coefficient : Std.I64)
    (not_minimum : coefficient≠IScalar.min .I64) (stage : Stage) :
    free_surface.complete_work.poloidal.scale a coefficient stage ⦃ reply =>
      ReplyMeaning (fun out => Canonical out ∧ signedValue out=signedValue a*coefficient.val) reply ⦄ := by
  by_cases negative : coefficient<0#i64
  · have negative_value : coefficient.val<0 := by scalar_tac
    obtain ⟨magnitude,negated,magnitude_value⟩ := spec_imp_exists
      (IScalar.neg_step coefficient not_minimum)
    have cast_value : ((IScalar.hcast .U64 magnitude).val:ℤ)= -coefficient.val := by
      rw [hcast_nonnegative magnitude (by omega),magnitude_value]
    change (-. coefficient)=ok magnitude at negated
    obtain ⟨reply,called,meaning⟩ := spec_imp_exists
      (Navier.FreeSurface.ResidualArithmetic.signed_scale_word_spec a (IScalar.hcast .U64 magnitude))
    unfold free_surface.complete_work.poloidal.scale
    rw [if_pos negative,negated,bind_tc_ok,bind_tc_ok,Arithmetic.signed_scale_word_eq,called,bind_tc_ok]
    cases reply with
    | Ok out =>
      change Canonical out ∧ signedValue out=signedValue a*((IScalar.hcast .U64 magnitude).val:ℤ) at meaning
      obtain ⟨last,last_call,last_value⟩ := spec_imp_exists (negate_spec out)
      simp only [free_surface.complete_work.poloidal.checked,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,if_pos negative]
      rw [last_call,bind_tc_ok]
      simp only [spec_ok,ReplyMeaning]
      refine ⟨last_value.1,?_⟩
      rw [last_value.2,meaning.2,cast_value]
      ring
    | Err error =>
      simp only [free_surface.complete_work.poloidal.checked,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from,spec_ok,ReplyMeaning]
  · have nonnegative : 0≤coefficient.val := by scalar_tac
    obtain ⟨reply,called,meaning⟩ := spec_imp_exists
      (Navier.FreeSurface.ResidualArithmetic.signed_scale_word_spec a (IScalar.hcast .U64 coefficient))
    unfold free_surface.complete_work.poloidal.scale
    rw [if_neg negative,bind_tc_ok,Arithmetic.signed_scale_word_eq,called,bind_tc_ok]
    cases reply with
    | Ok out =>
      change Canonical out ∧ signedValue out=signedValue a*((IScalar.hcast .U64 coefficient).val:ℤ) at meaning
      simpa only [free_surface.complete_work.poloidal.checked,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,if_neg negative,spec_ok,ReplyMeaning,
        hcast_nonnegative coefficient nonnegative] using meaning
    | Err error =>
      simp only [free_surface.complete_work.poloidal.checked,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from,spec_ok,ReplyMeaning]

end Navier.PoloidalCompleteWork.Kernel
