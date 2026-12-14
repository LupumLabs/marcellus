import Navier.CompleteWork.Arithmetic

/-! Success denotations for the actual emitted complete-work kernel.
Arithmetic refusals remain permitted outcomes and have no PDE interpretation. -/
namespace Navier.CompleteWork.Kernel

open Aeneas Aeneas.Std Result WP
open NavierCompleteWorkSource
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Natural := Navier.FreeSurface.ResidualArithmetic.Natural
abbrev Signed := Navier.FreeSurface.ResidualArithmetic.Signed
abbrev natValue := Navier.FreeSurface.ResidualArithmetic.natValue
abbrev signedValue := Navier.FreeSurface.ResidualArithmetic.signedValue
abbrev Canonical := Navier.FreeSurface.ResidualArithmetic.Canonical

def ReplyMeaning {α : Type} (P : α → Prop)
    (reply : core.result.Result α free_surface.complete_work.Refusal) : Prop :=
  match reply with
  | .Ok out => P out
  | .Err _ => True

theorem natural_spec (word : Std.U64) :
    free_surface.complete_work.natural word ⦃ out => natValue out=word.val ⦄ := by
  rw [free_surface.complete_work.natural,Arithmetic.natural_eq]
  exact Navier.FreeSurface.ResidualArithmetic.natural_spec word

theorem from_parts_spec (negative : Bool) (magnitude : Natural) :
    free_surface.complete_work.arithmetic.Signed.from_parts negative magnitude ⦃ out =>
      Canonical out ∧ signedValue out=
        if negative then -(natValue magnitude:Int) else (natValue magnitude:Int) ⦄ := by
  obtain ⟨zero,called,correct⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.is_zero_spec magnitude)
  by_cases neg : negative=true
  · simp only [free_surface.complete_work.arithmetic.Signed.from_parts,neg,
      ↓reduceIte,Arithmetic.register_is_zero_eq,called,bind_tc_ok,spec_ok]
    by_cases isZero : zero=true
    · have magZero : natValue magnitude=0 := correct.mp isZero
      simp [Canonical,signedValue,Navier.FreeSurface.ResidualArithmetic.Canonical,
        Navier.FreeSurface.ResidualArithmetic.signedValue,isZero,magZero]
    · have isFalse : zero=false := by cases zero <;> simp_all
      have magNe : natValue magnitude≠0 := fun h => isZero (correct.mpr h)
      simp [Canonical,signedValue,Navier.FreeSurface.ResidualArithmetic.Canonical,
        Navier.FreeSurface.ResidualArithmetic.signedValue,isFalse,magNe]
  · have isFalse : negative=false := by cases negative <;> simp_all
    simpa [free_surface.complete_work.arithmetic.Signed.from_parts,isFalse,
      Arithmetic.signed_positive_eq] using
        Navier.FreeSurface.ResidualArithmetic.positive_spec magnitude

theorem product_spec (a b : Natural) (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.product a b stage ⦃ reply =>
      ReplyMeaning (fun out => natValue out=natValue a*natValue b) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.multiply_spec a b)
  unfold free_surface.complete_work.product
  rw [Arithmetic.multiply_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.NaturalReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.checked,ReplyMeaning,spec_ok]

theorem times_spec (a : Natural) (word : Std.U64) (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.times a word stage ⦃ reply =>
      ReplyMeaning (fun out => natValue out=natValue a*word.val) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.mul_word_spec a word)
  unfold free_surface.complete_work.times
  rw [Arithmetic.mul_word_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.NaturalReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.checked,ReplyMeaning,spec_ok]

theorem add_spec (a b : Signed) (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.add a b stage ⦃ reply =>
      ReplyMeaning (fun out => Canonical out ∧ signedValue out=signedValue a+signedValue b) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_add_spec a b)
  unfold free_surface.complete_work.add
  rw [Arithmetic.signed_add_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.SignedReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.checked,ReplyMeaning,spec_ok]

theorem multiply_spec (a b : Signed) (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.multiply a b stage ⦃ reply =>
      ReplyMeaning (fun out => Canonical out ∧ signedValue out=signedValue a*signedValue b) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_multiply_spec a b)
  unfold free_surface.complete_work.multiply
  rw [Arithmetic.signed_multiply_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    simpa only [free_surface.complete_work.checked,ReplyMeaning,
      Navier.FreeSurface.ResidualArithmetic.SignedReply,spec_ok] using meaning
  | Err error => simp only [free_surface.complete_work.checked,ReplyMeaning,spec_ok]

theorem positive_spec (a : Natural) (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.positive a stage ⦃ reply =>
      ReplyMeaning (fun out => out=a ∧ 0<natValue out) reply ⦄ := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.nonzero_new_spec a)
  unfold free_surface.complete_work.positive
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

end Navier.CompleteWork.Kernel
