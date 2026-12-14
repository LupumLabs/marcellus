import Navier.FreeSurface.Word

/-! Boundary cases of the emitted signed arithmetic. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface.Word Navier.Semantics.NearestRounding

namespace Navier.FreeSurface.WordRegressions

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

theorem decode_positive_limit :
    ∃ returned, reference.free_surface.decode 9223372036854775807#u64 = ok returned ∧
      signedValue returned = 9223372036854775807 ∧ Canonical returned := by
  obtain ⟨returned, called, meaning, canonical, _⟩ := decode_exact 9223372036854775807#u64
  exact ⟨returned, called, by norm_num [wordValue] at meaning ⊢; exact meaning, canonical⟩

theorem decode_negative_limit :
    ∃ returned, reference.free_surface.decode 9223372036854775808#u64 = ok returned ∧
      signedValue returned = -9223372036854775808 ∧ Canonical returned := by
  obtain ⟨returned, called, meaning, canonical, _⟩ := decode_exact 9223372036854775808#u64
  exact ⟨returned, called, by norm_num [wordValue] at meaning ⊢; exact meaning, canonical⟩

theorem decode_all_ones :
    ∃ returned, reference.free_surface.decode 18446744073709551615#u64 = ok returned ∧
      signedValue returned = -1 ∧ Canonical returned := by
  obtain ⟨returned, called, meaning, canonical, _⟩ := decode_exact 18446744073709551615#u64
  exact ⟨returned, called, by norm_num [wordValue] at meaning ⊢; exact meaning, canonical⟩

theorem all_words_roundtrip (word : Std.U64) :
    ∃ decoded, reference.free_surface.decode word = ok decoded ∧
      reference.free_surface.encode decoded = ok (.Ok word) := decode_encode word

theorem negative_zero_encode :
    reference.free_surface.encode ⟨true, 0#u128⟩ = ok (.Ok 0#u64) := by
  obtain ⟨returned, called, meaning⟩ := encode_total ⟨true, 0#u128⟩ (by
    norm_num [Representable, signedValue])
  have zero : returned = 0#u64 := wordValue_injective (by
    simpa [signedValue, wordValue] using meaning)
  simpa only [zero] using called

theorem negative_zero_negate :
    reference.free_surface.negate ⟨true, 0#u128⟩ = ok ⟨false, 0#u128⟩ := rfl

theorem cancellation (magnitude : Std.U128) :
    reference.free_surface.add ⟨true, magnitude⟩ ⟨false, magnitude⟩ =
      ok (.Ok ⟨false, 0#u128⟩) := by
  obtain ⟨returned, called, meaning, canonical⟩ := add_total ⟨true, magnitude⟩ ⟨false, magnitude⟩
    (by simp [signedValue])
  have zero : returned.magnitude.val = 0 := by
    have absolute := congrArg Int.natAbs meaning
    rw [signedValue_abs] at absolute
    simpa [signedValue] using absolute
  have sign := canonical zero
  have mag : returned.magnitude = 0#u128 := by scalar_tac
  have same : returned = ⟨false, 0#u128⟩ := by cases returned; simp_all
  simpa only [same] using called

theorem positive_add_excess :
    reference.free_surface.add
      ⟨false, 170141183460469231731687303715884105728#u128⟩
      ⟨false, 170141183460469231731687303715884105728#u128⟩ = ok (.Err ()) := by
  apply add_refuses
  norm_num [signedValue]

theorem negative_add_excess :
    reference.free_surface.add
      ⟨true, 170141183460469231731687303715884105728#u128⟩
      ⟨true, 170141183460469231731687303715884105728#u128⟩ = ok (.Err ()) := by
  apply add_refuses
  norm_num [signedValue]

theorem multiply_excess :
    reference.free_surface.multiply
      ⟨false, 170141183460469231731687303715884105728#u128⟩ 2#u128 = ok (.Err ()) := by
  apply multiply_refuses
  norm_num

theorem q_intermediate_excess :
    reference.free_surface.q_numerator 2#u64 2#u64
      340282366920938463463374607431768211455#u128
      340282366920938463463374607431768211455#u128 = ok (.Err ()) := by
  obtain ⟨decoded, decoded_call, decoded_value, _, _⟩ := decode_exact 2#u64
  have magnitude : decoded.magnitude.val = 2 := by
    have absolute := congrArg Int.natAbs decoded_value
    rw [signedValue_abs] at absolute
    simpa [wordValue] using absolute
  have excess := multiply_refuses decoded 340282366920938463463374607431768211455#u128
    (by rw [magnitude]; norm_num)
  simp only [reference.free_surface.q_numerator, decoded_call, excess, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem norm_excess :
    reference.free_surface.norm_squared (Array.make 2#usize
      [⟨false, 18446744073709551616#u128⟩, ⟨false, 0#u128⟩]) = ok (.Err ()) := by
  apply norm_squared_refuses
  norm_num [normSquared, component, Array.make]

theorem negative_limit_encodes :
    reference.free_surface.encode ⟨true, 9223372036854775808#u128⟩ =
      ok (.Ok 9223372036854775808#u64) := by
  obtain ⟨returned, called, meaning⟩ := encode_total ⟨true, 9223372036854775808#u128⟩
    (by norm_num [Representable, signedValue])
  have same : returned = 9223372036854775808#u64 := wordValue_injective (by
    norm_num [signedValue, wordValue] at meaning ⊢
    exact meaning)
  simpa only [same] using called

theorem positive_limit_refuses :
    reference.free_surface.encode ⟨false, 9223372036854775808#u128⟩ = ok (.Err ()) := by
  apply encode_refuses
  norm_num [Representable, signedValue]

theorem square_full_width :
    ∃ returned, reference.free_surface.square 340282366920938463463374607431768211455#u128 =
      ok (.Ok returned) ∧ Navier.SourceProofs.Arithmetic.denote returned =
        340282366920938463463374607431768211455 ^ 2 :=
  square_exact 340282366920938463463374607431768211455#u128

private def testPair (first : Std.U128) : Pair :=
  Array.make 2#usize [⟨false, first⟩, ⟨false, 0#u128⟩]

private theorem within_test (first : Std.U128) (small : first.val < 2 ^ 110) :
    ∃ returned, reference.free_surface.within_q (testPair first) 1#u128 = ok (.Ok returned) ∧
      (returned = true ↔ first.val ^ 2 * 2 ^ 24 ≤ (2 ^ 44) ^ 2 * 25) := by
  have bounds := within_q_admitted_bounds (testPair first) 1#u128
    (by simpa [testPair, component, Array.make] using small)
    (by norm_num [testPair, component, Array.make]) (by decide)
  obtain ⟨returned, called, meaning⟩ := within_q_total (testPair first) 1#u128 bounds
  refine ⟨returned, called, ?_⟩
  simpa [normSquared, component, testPair, Array.make] using meaning

theorem coupled_norm_boundary :
    reference.free_surface.within_q (testPair 21474836480#u128) 1#u128 = ok (.Ok true) := by
  obtain ⟨returned, called, meaning⟩ := within_test 21474836480#u128 (by decide)
  have same : returned = true := meaning.mpr (by norm_num)
  simpa only [same] using called

theorem coupled_norm_excess :
    reference.free_surface.within_q (testPair 21474836481#u128) 1#u128 = ok (.Ok false) := by
  obtain ⟨returned, called, meaning⟩ := within_test 21474836481#u128 (by decide)
  have different : returned ≠ true := by intro same; have := meaning.mp same; norm_num at this
  have same : returned = false := Bool.eq_false_iff.mpr different
  simpa only [same] using called

private theorem increment_at (negative : Bool) (input expected : Std.U128)
    (small : input.val < 2 ^ 110)
    (nearest_expected : NearestEven (input.val * 17592186044416) (2 ^ 53) expected.val) :
    ∃ returned, reference.free_surface.increment ⟨negative, input⟩ 17592186044416#u64 1#u128 =
      ok (.Ok returned) ∧ returned.magnitude = expected ∧
      signedValue returned = (if negative then -(expected.val : ℤ) else expected.val) ∧
      Canonical returned := by
  obtain ⟨returned, called, _, nearest, restored, canonical⟩ := increment_total
    ⟨negative, input⟩ 17592186044416#u64 1#u128
    (increment_admitted_bounds _ _ _ small (by decide) (by decide) (by decide))
  have equal_val : returned.magnitude.val = expected.val :=
    unique (by decide) nearest nearest_expected
  have equal : returned.magnitude = expected := by scalar_tac
  exact ⟨returned, called, equal, by simpa only [equal] using restored, canonical⟩

theorem positive_half_to_zero :
    reference.free_surface.increment ⟨false, 256#u128⟩ 17592186044416#u64 1#u128 =
      ok (.Ok ⟨false, 0#u128⟩) := by
  obtain ⟨returned, called, magnitude, _, canonical⟩ := increment_at false 256#u128 0#u128
    (by decide) (by norm_num [NearestEven, Nat.dist])
  have flag := canonical (by simpa only [magnitude] using (show (0#u128).val = 0 from rfl))
  have same : returned = ⟨false, 0#u128⟩ := by cases returned; simp_all
  simpa only [same] using called

theorem negative_half_to_zero :
    reference.free_surface.increment ⟨true, 256#u128⟩ 17592186044416#u64 1#u128 =
      ok (.Ok ⟨false, 0#u128⟩) := by
  obtain ⟨returned, called, magnitude, _, canonical⟩ := increment_at true 256#u128 0#u128
    (by decide) (by norm_num [NearestEven, Nat.dist])
  have flag := canonical (by simpa only [magnitude] using (show (0#u128).val = 0 from rfl))
  have same : returned = ⟨false, 0#u128⟩ := by cases returned; simp_all
  simpa only [same] using called

theorem positive_three_halves :
    ∃ returned, reference.free_surface.increment ⟨false, 768#u128⟩ 17592186044416#u64 1#u128 =
      ok (.Ok returned) ∧ returned.magnitude = 2#u128 ∧ signedValue returned = 2 := by
  obtain ⟨returned, called, magnitude, represented, _⟩ := increment_at false 768#u128 2#u128
    (by decide) (by norm_num [NearestEven, Nat.dist])
  exact ⟨returned, called, magnitude, represented⟩

theorem negative_three_halves :
    ∃ returned, reference.free_surface.increment ⟨true, 768#u128⟩ 17592186044416#u64 1#u128 =
      ok (.Ok returned) ∧ returned.magnitude = 2#u128 ∧ signedValue returned = -2 := by
  obtain ⟨returned, called, magnitude, represented, _⟩ := increment_at true 768#u128 2#u128
    (by decide) (by norm_num [NearestEven, Nat.dist])
  exact ⟨returned, called, magnitude, represented⟩

theorem zero_denominator_refuses :
    reference.free_surface.increment ⟨false, 1#u128⟩ 17592186044416#u64 0#u128 = ok (.Err ()) :=
  increment_zero_denominator _ _

theorem advance_negative_midpoint :
    reference.free_surface.advance 0#u64 ⟨true, 768#u128⟩ 17592186044416#u64 1#u128 =
      ok (.Ok 18446744073709551614#u64) := by
  obtain ⟨returned, called, _⟩ := advance_admitted_total 0#u64 ⟨true, 768#u128⟩
    17592186044416#u64 1#u128 (by norm_num [wordValue]) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨delta, delta_call, updated, _, _, _, _⟩ := advance_of_success _ _ _ _ _ called
  obtain ⟨expected, expected_call, _, expected_value⟩ := negative_three_halves
  have same_delta := core.result.Result.Ok.inj (Result.ok.inj (delta_call.symm.trans expected_call))
  rw [same_delta, expected_value] at updated
  have same_word : returned = 18446744073709551614#u64 := wordValue_injective (by
    norm_num [wordValue] at updated ⊢
    exact updated)
  simpa only [same_word] using called

theorem advance_encoding_excess :
    reference.free_surface.advance 9223372036854775807#u64 ⟨false, 512#u128⟩
      17592186044416#u64 1#u128 = ok (.Err ()) := by
  obtain ⟨reply, called⟩ := advance_returns 9223372036854775807#u64 ⟨false, 512#u128⟩
    17592186044416#u64 1#u128
  cases reply with
  | Err error => cases error; exact called
  | Ok returned =>
    obtain ⟨delta, _, updated, nearest, restored, _, _⟩ := advance_of_success _ _ _ _ _ called
    have unit : delta.magnitude.val = 1 := unique (by decide) nearest
      (by norm_num [NearestEven, Nat.dist])
    have value : signedValue delta = 1 := by simpa [unit] using restored
    have bound := (wordValue_bounds returned).2
    have maximum : wordValue returned = 2 ^ 63 := by
      norm_num [wordValue, value] at updated ⊢
      exact updated
    omega

end Navier.FreeSurface.WordRegressions
