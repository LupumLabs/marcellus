import Navier.FreeSurfaceResponseEvolutionSource.DurationPacking

/-! Exact original-word meaning of a successful positive duration ratio. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square Navier.SourceProofs.Accumulation

namespace Navier.FreeSurfaceResponseEvolutionSource.DurationRatio

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual
open Navier.FreeSurfaceResponseResidualSource
open DurationDigits DurationPacking

def Meaning (word : U64)
    (returned : core.result.Result ((reference.Register 17#usize) × (reference.Register 17#usize)) arithmetic.Capacity) : Prop :=
  match returned with
  | .Err _ => True
  | .Ok output => 0 < denote output.1 ∧ 0 < denote output.2 ∧
      (denote output.1 : ℚ) / (denote output.2 : ℚ) =
        Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val

private theorem natural_spec (word : U64) :
    arithmetic.natural 17#usize word ⦃ returned =>
      RegisterOps.Meaning (fun output => denote output = word.val) returned ⦄ := by
  obtain ⟨updated, update, same⟩ := spec_imp_exists
    (Array.update_spec (Array.repeat 17#usize 0#u64) 0#usize word (by decide))
  subst updated
  simp only [arithmetic.natural, show (17#usize : Usize) ≠ 0#usize by decide,
    ↓reduceIte, update, bind_tc_ok, reference.Register.from_limbs, spec_ok, RegisterOps.Meaning]
  change value ((Array.repeat 17#usize 0#u64).set 0#usize word).val 17 = word.val
  simpa only [show (17#usize : Usize).val = 17 from rfl,
    show (0#usize : Usize).val = 0 from rfl, pow_zero, mul_one] using
    one_limb_value (N := 17#usize) 0#usize word (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem duration_ratio_spec (word : U64) :
    evolution.duration_ratio word ⦃ returned => Meaning word returned ⦄ := by
  obtain ⟨decoded, decoded_call, _⟩ := spec_imp_exists (WordAdmission.parts_spec word)
  unfold evolution.duration_ratio
  rw [decoded_call, bind_tc_ok]
  cases decoded with
  | none => simp only [spec_ok, Meaning]
  | some part =>
    have original : WordAdmission.Decoded word part :=
      WordAdmission.parts_successful word part decoded_call
    by_cases negative : part.negative = true
    · simp only [negative, ↓reduceIte, spec_ok, Meaning]
    · simp only [if_neg negative]
      by_cases zero : part.mantissa = 0#u64
      · simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok, Meaning]
      · have positive : 0 < part.mantissa.val := by scalar_tac
        have flag : (part.mantissa != 0#u64) = true := by simp [zero]
        simp only [flag, ↓reduceIte]
        by_cases nonnegative : part.exponent >= 0#i32
        · have lower : 0 ≤ part.exponent.val := by scalar_tac
          have upper := original.upper
          have cast_value : ((IScalar.hcast .Usize part.exponent).val : ℤ) = part.exponent.val := by
            have converted := IScalar.hcast_inBounds_spec .Usize part.exponent (by scalar_tac)
            simpa only [lift, spec_ok] using converted
          obtain ⟨packed, packed_call, packed_meaning⟩ := spec_imp_exists
            (shifted_duration_word_spec part.mantissa (IScalar.hcast .Usize part.exponent))
          simp! only [if_pos nonnegative, lift, bind_tc_ok, packed_call]
          cases packed with
          | Err error => trivial
          | Ok numerator =>
            obtain ⟨one, one_call, one_meaning⟩ := spec_imp_exists (natural_spec 1#u64)
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, one_call]
            cases one with
            | Err error => trivial
            | Ok denominator =>
              change 0 < denote numerator ∧ 0 < denote denominator ∧ _
              change denote numerator = part.mantissa.val * 2 ^ (IScalar.hcast .Usize part.exponent).val at packed_meaning
              change denote denominator = 1 at one_meaning
              refine ⟨?_, by omega, ?_⟩
              · rw [packed_meaning]
                exact Nat.mul_pos positive (by positivity)
              · calc
                  (denote numerator : ℚ) / (denote denominator : ℚ) =
                      (part.mantissa.val : ℚ) * (2 : ℚ) ^ part.exponent.val := by
                    rw [packed_meaning, one_meaning]
                    push_cast
                    rw [div_one, ← zpow_natCast, cast_value]
                  _ = Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val := by
                    simpa only [WordAdmission.partsValue, if_neg negative] using original.exact
        · have upper : part.exponent.val < 0 := by scalar_tac
          have lower := original.lower
          obtain ⟨natural, natural_call, natural_meaning⟩ := spec_imp_exists (natural_spec part.mantissa)
          simp only [if_neg nonnegative, natural_call, bind_tc_ok]
          cases natural with
          | Err error => trivial
          | Ok numerator =>
            obtain ⟨negated, negated_call, negated_value⟩ := spec_imp_exists
              (IScalar.neg_step part.exponent (by scalar_tac))
            change (-. part.exponent) = ok negated at negated_call
            have negated_eq : negated.val = -part.exponent.val := negated_value
            have cast_value : ((IScalar.hcast .Usize negated).val : ℤ) = negated.val := by
              have converted := IScalar.hcast_inBounds_spec .Usize negated (by scalar_tac)
              simpa only [lift, spec_ok] using converted
            obtain ⟨packed, packed_call, packed_meaning⟩ := spec_imp_exists
              (shifted_duration_word_spec 1#u64 (IScalar.hcast .Usize negated))
            simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              negated_call, lift, packed_call]
            cases packed with
            | Err error => trivial
            | Ok denominator =>
              change 0 < denote numerator ∧ 0 < denote denominator ∧ _
              change denote numerator = part.mantissa.val at natural_meaning
              change denote denominator = (1#u64 : U64).val * 2 ^ (IScalar.hcast .Usize negated).val at packed_meaning
              have denominator_value : denote denominator = 2 ^ (IScalar.hcast .Usize negated).val := by
                simpa only [show (1#u64 : U64).val = 1 from rfl, one_mul] using packed_meaning
              refine ⟨by omega, ?_, ?_⟩
              · rw [denominator_value]
                positivity
              · have exponent_eq : part.exponent.val = -((IScalar.hcast .Usize negated).val : ℤ) := by omega
                calc
                  (denote numerator : ℚ) / (denote denominator : ℚ) =
                      (part.mantissa.val : ℚ) * (2 : ℚ) ^ part.exponent.val := by
                    rw [natural_meaning, denominator_value, exponent_eq]
                    push_cast
                    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
                  _ = Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val := by
                    simpa only [WordAdmission.partsValue, if_neg negative] using original.exact

theorem duration_ratio_successful (word : U64) (numerator denominator : reference.Register 17#usize)
    (called : evolution.duration_ratio word = ok (.Ok (numerator, denominator))) :
    0 < denote numerator ∧ 0 < denote denominator ∧
      (denote numerator : ℚ) / (denote denominator : ℚ) =
        Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val := by
  have result := duration_ratio_spec word
  simpa only [called, spec_ok, Meaning] using result

end Navier.FreeSurfaceResponseEvolutionSource.DurationRatio
