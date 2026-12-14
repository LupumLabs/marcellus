import Navier.CompleteWork.Encoded

/-! Exact source equations for signed register and machine-integer scaling.
The minimum I64 is excluded only because its checked negation is not defined;
all coefficients in the immutable triad source are strictly inside that bound.
Every register-capacity refusal remains visible in the result. -/
namespace Navier.CompleteWork.Scalar

open Aeneas Aeneas.Std Result WP
open NavierCompleteWorkSource
open Kernel Representation
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

theorem clone_encoded (a : ℤ) :
    free_surface.complete_work.arithmetic.Signed.Insts.CoreCloneClone.clone (encodeSigned a)=
      ok (encodeSigned a) := by
  rw [Arithmetic.signed_clone_eq]
  exact Navier.FreeSurface.ResidualArithmetic.signed_clone_spec _

theorem signed_scale_encoded (a : ℤ) (b : ℕ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.arithmetic.Signed.scale (encodeSigned a) (encodeNat b)=
      ok (if (a*(b:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
        then .Ok (encodeSigned (a*(b:ℤ))) else .Err ()) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_scale_spec (encodeSigned a) (encodeNat b))
  rw [Arithmetic.signed_scale_eq,called]
  cases reply with
  | Ok out =>
    change Canonical out ∧ signedValue out=signedValue (encodeSigned a)*(natValue (encodeNat b):ℤ) at meaning
    rw [encodeSigned_value a ha,encodeNat_value b hb] at meaning
    have fits : (a*(b:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←meaning.2,Navier.FreeSurface.ResidualArithmetic.signedValue_abs]
      exact Navier.FreeSurface.ResidualArithmetic.natValue_bound out.magnitude
    have encoded : out=encodeSigned (a*(b:ℤ)) := by
      rw [←meaning.2]
      exact eq_encodeSigned out meaning.1
    simp only [if_pos fits,encoded]
  | Err error =>
    cases error
    change Navier.FreeSurface.ResidualArithmetic.capacity≤
      (signedValue (encodeSigned a)*(natValue (encodeNat b):ℤ)).natAbs at meaning
    rw [encodeSigned_value a ha,encodeNat_value b hb] at meaning
    simp only [if_neg (by omega : ¬(a*(b:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)]

theorem signed_scale_checked_encoded (a : ℤ) (b : ℕ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    (do
      let reply ← free_surface.complete_work.arithmetic.Signed.scale (encodeSigned a) (encodeNat b)
      free_surface.complete_work.checked reply stage)=
      ok (signedResult (a*(b:ℤ)) stage) := by
  rw [signed_scale_encoded a b ha hb,bind_tc_ok]
  by_cases fits : (a*(b:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity <;>
    simp only [fits,↓reduceIte,free_surface.complete_work.checked,signedResult]

theorem signed_scale_word_encoded (a : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) (word : Std.U64) :
    free_surface.complete_work.arithmetic.Signed.scale_word (encodeSigned a) word=
      ok (if (a*(word.val:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
        then .Ok (encodeSigned (a*(word.val:ℤ))) else .Err ()) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurface.ResidualArithmetic.signed_scale_word_spec (encodeSigned a) word)
  rw [Arithmetic.signed_scale_word_eq,called]
  cases reply with
  | Ok out =>
    change Canonical out ∧ signedValue out=signedValue (encodeSigned a)*(word.val:ℤ) at meaning
    rw [encodeSigned_value a ha] at meaning
    have fits : (a*(word.val:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
      rw [←meaning.2,Navier.FreeSurface.ResidualArithmetic.signedValue_abs]
      exact Navier.FreeSurface.ResidualArithmetic.natValue_bound out.magnitude
    have encoded : out=encodeSigned (a*(word.val:ℤ)) := by
      rw [←meaning.2]
      exact eq_encodeSigned out meaning.1
    simp only [if_pos fits,encoded]
  | Err error =>
    cases error
    change Navier.FreeSurface.ResidualArithmetic.capacity≤
      (signedValue (encodeSigned a)*(word.val:ℤ)).natAbs at meaning
    rw [encodeSigned_value a ha] at meaning
    simp only [if_neg (by omega : ¬(a*(word.val:ℤ)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)]

private theorem hcast_nonnegative (word : Std.I64) (nonnegative : 0≤word.val) :
    ((IScalar.hcast .U64 word).val:ℤ)=word.val := by
  rw [IScalar.hcast_val_eq]
  have upper : word.val<18446744073709551616 := by
    have bound := word.hmax
    norm_num at bound
    omega
  change (((word.val%18446744073709551616).toNat):ℤ)=word.val
  rw [Int.emod_eq_of_lt nonnegative upper,Int.toNat_of_nonneg nonnegative]

theorem scale_encoded (a : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (coefficient : Std.I64) (not_minimum : coefficient≠IScalar.min .I64)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.scale (encodeSigned a) coefficient stage=
      ok (signedResult (a*coefficient.val) stage) := by
  by_cases negative : coefficient<0#i64
  · have negative_value : coefficient.val<0 := by
      simpa only [IScalar.lt_equiv,show (0#i64 : Std.I64).val=0 from rfl] using negative
    obtain ⟨magnitude,negated,magnitude_value⟩ := spec_imp_exists
      (IScalar.neg_step coefficient not_minimum)
    have cast_value : ((IScalar.hcast .U64 magnitude).val:ℤ)=-coefficient.val := by
      rw [hcast_nonnegative magnitude (by omega),magnitude_value]
    have product : a*((IScalar.hcast .U64 magnitude).val:ℤ)=-(a*coefficient.val) := by
      rw [cast_value]
      ring
    change (-. coefficient)=ok magnitude at negated
    unfold free_surface.complete_work.scale
    rw [if_pos negative,negated,bind_tc_ok,bind_tc_ok,
      signed_scale_word_encoded a ha (IScalar.hcast .U64 magnitude),bind_tc_ok,product]
    by_cases fits : (a*coefficient.val).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
    · simp only [Int.natAbs_neg,if_pos fits,free_surface.complete_work.checked,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,if_pos negative]
      rw [Encoded.negate_encoded (-(a*coefficient.val)) (by simpa only [Int.natAbs_neg] using fits),bind_tc_ok]
      simp only [neg_neg,signedResult,if_pos fits]
    · simp only [Int.natAbs_neg,free_surface.complete_work.checked,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from,signedResult,if_neg fits]
  · have nonnegative : 0≤coefficient.val := by
      have : ¬coefficient.val<0 := by
        simpa only [IScalar.lt_equiv,show (0#i64 : Std.I64).val=0 from rfl] using negative
      omega
    unfold free_surface.complete_work.scale
    rw [if_neg negative,bind_tc_ok,
      signed_scale_word_encoded a ha (IScalar.hcast .U64 coefficient),bind_tc_ok,
      hcast_nonnegative coefficient nonnegative]
    by_cases fits : (a*coefficient.val).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity <;>
      simp only [fits,↓reduceIte,free_surface.complete_work.checked,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,if_neg negative,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from,signedResult]

end
end Navier.CompleteWork.Scalar
