import Navier.CompleteWork.Representation

/-! Exact canonical-register call equations for the remaining producing helpers.
Capacity refusals remain arithmetic outcomes. No external evaluator supplies a
register equality, and these equations have no physical-admission meaning. -/
namespace Navier.CompleteWork.Encoded

open Aeneas Aeneas.Std Result WP
open NavierCompleteWorkSource
open Kernel Representation
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem word_small (word : Std.U64) :
    word.val<Navier.FreeSurface.ResidualArithmetic.capacity := by
  obtain ⟨out,_,meaning⟩ := spec_imp_exists (Kernel.natural_spec word)
  simpa only [meaning] using Navier.FreeSurface.ResidualArithmetic.natValue_bound out

theorem from_parts_encoded (negative : Bool) (n : ℕ)
    (small : n<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.arithmetic.Signed.from_parts negative (encodeNat n)=
      ok (encodeSigned (if negative then -(n:ℤ) else (n:ℤ))) := by
  obtain ⟨out,called,meaning⟩ := spec_imp_exists
    (Kernel.from_parts_spec negative (encodeNat n))
  rw [encodeNat_value n small] at meaning
  have encoded : out=encodeSigned (if negative then -(n:ℤ) else (n:ℤ)) := by
    rw [←meaning.2]
    exact eq_encodeSigned out meaning.1
  simpa only [encoded] using called

theorem negate_encoded (a : ℤ)
    (small : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.arithmetic.Signed.negate (encodeSigned a)=
      ok (encodeSigned (-a)) := by
  obtain ⟨out,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.negate_spec (encodeSigned a))
  change Canonical out ∧ signedValue out = -signedValue (encodeSigned a) at meaning
  rw [encodeSigned_value a small] at meaning
  have encoded : out=encodeSigned (-a) := by
    rw [←meaning.2]
    exact eq_encodeSigned out meaning.1
  rw [Arithmetic.signed_negate_eq]
  simpa only [encoded] using called

theorem scale_word_checked_encoded (a : ℤ)
    (small : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (word : Std.U64) (stage : free_surface.complete_work.Stage) :
    (do
      let reply ← free_surface.complete_work.arithmetic.Signed.scale_word (encodeSigned a) word
      free_surface.complete_work.checked reply stage)=
      ok (signedResult (a*(word.val:ℤ)) stage) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_scale_word_spec (encodeSigned a) word)
  rw [Arithmetic.signed_scale_word_eq,called,bind_tc_ok]
  cases reply with
  | Ok out =>
    change Canonical out ∧ signedValue out=signedValue (encodeSigned a)*(word.val:ℤ) at meaning
    rw [encodeSigned_value a small] at meaning
    have fits : (a*(word.val:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←meaning.2,Navier.FreeSurface.ResidualArithmetic.signedValue_abs]
      exact Navier.FreeSurface.ResidualArithmetic.natValue_bound out.magnitude
    have encoded : out=encodeSigned (a*(word.val:ℤ)) := by
      rw [←meaning.2]
      exact eq_encodeSigned out meaning.1
    simp only [free_surface.complete_work.checked,signedResult,if_pos fits,encoded]
  | Err error =>
    change Navier.FreeSurface.ResidualArithmetic.capacity≤
      (signedValue (encodeSigned a)*(word.val:ℤ)).natAbs at meaning
    rw [encodeSigned_value a small] at meaning
    simp only [free_surface.complete_work.checked,signedResult,
      if_neg (by omega : ¬(a*(word.val:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)]

theorem positive_encoded (n : ℕ)
    (small : n<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.positive (encodeNat n) stage=
      ok (if n=0 then .Err (.ArithmeticInvariant stage) else .Ok (encodeNat n)) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.nonzero_new_spec (encodeNat n))
  change reply=(if natValue (encodeNat n)=0 then none else some (encodeNat n)) at meaning
  rw [encodeNat_value n small] at meaning
  by_cases zero : n=0
  · simp only [zero,↓reduceIte] at meaning
    subst reply
    simp only [free_surface.complete_work.positive,Arithmetic.nonzero_register_new_eq,
      called,bind_tc_ok,if_pos zero]
  · simp only [if_neg zero] at meaning
    subst reply
    simp only [free_surface.complete_work.positive,Arithmetic.nonzero_register_new_eq,
      called,bind_tc_ok,if_neg zero]

set_option backward.isDefEq.respectTransparency false in
theorem signed_ratio_encoded (a : ℤ) (d : ℕ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hd : d<Navier.FreeSurface.ResidualArithmetic.capacity) (positive : 0<d)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.signed_ratio (encodeSigned a) (encodeNat d) stage=
      ok (.Ok (free_surface.complete_work.SignedRational.mk (encodeSigned a)
        (if a=0 then encodeNat 1 else encodeNat d))) := by
  obtain ⟨zero,zero_call,zero_value⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.is_zero_spec (encodeSigned a).magnitude)
  have correct : zero=true ↔ a=0 := by
    change zero=true ↔ natValue (encodeNat a.natAbs)=0 at zero_value
    rw [encodeNat_value a.natAbs ha] at zero_value
    simpa only [Int.natAbs_eq_zero] using zero_value
  unfold free_surface.complete_work.signed_ratio
  rw [Arithmetic.signed_magnitude_eq,Navier.FreeSurface.ResidualArithmetic.magnitude_spec,
    bind_tc_ok,Arithmetic.register_is_zero_eq,zero_call,bind_tc_ok]
  by_cases a_zero : a=0
  · have z : zero=true := correct.mpr a_zero
    rw [z,if_pos rfl,natural_encoded,bind_tc_ok]
    simp only [show (1#u64 : Std.U64).val=1 from rfl]
    rw [positive_encoded 1 (word_small 1#u64) stage,bind_tc_ok]
    simp only [if_neg (by decide : ¬(1:ℕ)=0),
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,if_pos a_zero]
  · have z : zero=false := by cases zero <;> simp_all
    rw [z,if_neg (by decide : ¬false=true),Arithmetic.register_clone_eq,
      Navier.SourceProofs.Arithmetic.clone_spec,bind_tc_ok,
      positive_encoded d hd stage,if_neg (Nat.ne_of_gt positive),bind_tc_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,if_neg a_zero]

end
end Navier.CompleteWork.Encoded
