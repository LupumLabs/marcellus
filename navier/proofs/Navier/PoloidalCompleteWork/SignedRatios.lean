import Navier.PoloidalCompleteWork.TensorArrays

/-! The actual signed-ratio wrapper retains the signed word, validates a
positive denominator, and gives decoded zero denominator one. -/
namespace Navier.PoloidalCompleteWork.SignedRatios
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem signed_zero_iff (a : Signed) : signedValue a=0 ↔ natValue a.magnitude=0 := by
  change (if a.negative then -(natValue a.magnitude:ℤ) else (natValue a.magnitude:ℤ))=0 ↔ _
  cases a.negative <;> simp

def denominatorValue (numerator : Signed) (denominator : Natural) : ℕ :=
  if natValue numerator.magnitude=0 then 1 else natValue denominator

theorem denominator_spec (numerator : Signed) (denominator : Natural) :
    (do
      let zero ← reference.Register.is_zero numerator.magnitude
      if zero then free_surface.complete_work.poloidal.natural 1#u64
      else reference.Register.Insts.CoreCloneClone.clone denominator) ⦃ out =>
      natValue out=denominatorValue numerator denominator ⦄ := by
  obtain ⟨zero,called,meaning⟩ := spec_imp_exists (Kernel.is_zero_spec numerator.magnitude)
  rw [called,bind_tc_ok]
  cases zero with
  | true =>
    have is_zero := meaning.mp rfl
    simpa [denominatorValue,is_zero] using Kernel.natural_spec 1#u64
  | false =>
    have nonzero : natValue numerator.magnitude≠0 := fun h => Bool.false_ne_true (meaning.mpr h)
    simp only [Bool.false_eq_true,if_false,Kernel.register_clone,spec_ok,denominatorValue,if_neg nonzero]

structure RatioMeaning (numerator : Signed) (denominator : Natural)
    (out : free_surface.complete_work.SignedRational) : Prop where
  numerator_same : out.numerator=numerator
  canonical : Canonical out.numerator
  denominator_positive : 0 < natValue out.denominator
  denominator_exact : natValue out.denominator=denominatorValue numerator denominator
  zero_denominator : signedValue out.numerator=0 → natValue out.denominator=1
  value : returnedSignedValue out=(signedValue numerator:ℝ)/(natValue denominator:ℝ)

theorem signed_ratio_spec (numerator : Signed) (denominator : Natural) (stage : Stage)
    (canonical : Canonical numerator) :
    free_surface.complete_work.poloidal.signed_ratio numerator denominator stage ⦃ reply =>
      ReplyMeaning (RatioMeaning numerator denominator) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.signed_ratio
  rw [Kernel.signed_magnitude,bind_tc_ok,←bind_assoc_eq]
  obtain ⟨chosen,chosen_call,chosen_value⟩ := spec_imp_exists (denominator_spec numerator denominator)
  rw [chosen_call,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (Kernel.positive_spec chosen stage) (by intro error; rfl) ?_
  intro checked checked_meaning
  simp only [spec_ok,ReplyMeaning]
  refine ⟨rfl,canonical,checked_meaning.2,?_,?_,?_⟩
  · simpa only [checked_meaning.1] using chosen_value
  · intro zero
    rw [checked_meaning.1,chosen_value,denominatorValue,if_pos ((signed_zero_iff numerator).mp zero)]
  · change (signedValue numerator:ℝ)/(natValue checked:ℝ)=_
    rw [checked_meaning.1,chosen_value]
    by_cases zero : natValue numerator.magnitude=0
    · rw [(signed_zero_iff numerator).mpr zero]
      simp
    · simp only [denominatorValue,if_neg zero]

end
end Navier.PoloidalCompleteWork.SignedRatios
