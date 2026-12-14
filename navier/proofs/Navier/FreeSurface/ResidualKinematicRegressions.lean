import Navier.FreeSurface.ResidualKinematicIntegral
import Navier.FreeSurface.ResidualPolynomialRegressions
import Navier.FreeSurface.ResidualArithmeticRegressions

/-! Guard, normalization, signed endpoint and ordered arithmetic controls. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
open Navier.FreeSurface.ResidualKinematic Navier.FreeSurface.ResidualKinematicIntegral
open Navier.FreeSurface.ResidualPolynomialRegressions

namespace Navier.FreeSurface.ResidualKinematicRegressions

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] natValue signedValue

private theorem signed_literal (word : Std.I64) : ∃ x : Signed, Canonical x ∧ signedValue x = word.val := by
  obtain ⟨x, _, canonical, value⟩ := spec_imp_exists (from_word_spec (IScalar.hcast .U64 word))
  exact ⟨x, canonical, value.trans (signed_word_cast word)⟩

private theorem natural_literal (word : Std.U64) : ∃ x : Natural, natValue x = word.val := by
  obtain ⟨x, _, value⟩ := spec_imp_exists (natural_spec word)
  exact ⟨x, value⟩

theorem zero_denominator_zero_numerator_source :
    free_surface.residual.NonnegativeRational.new free_surface.residual.arithmetic.Signed.ZERO
      (reference.Register.ZERO 64#usize) .Kinematic = ok (.Err (.ArithmeticInvariant .Kinematic)) := by
  apply ResidualRational.new_refusal_iff _ _ _ |>.mpr
  exact Or.inr zero_value

theorem negative_zero_refusal_source (den : Natural) :
    signedValue ⟨true, reference.Register.ZERO 64#usize⟩ = 0 ∧
    free_surface.residual.NonnegativeRational.new ⟨true, reference.Register.ZERO 64#usize⟩
      den .Kinematic = ok (.Err (.ArithmeticInvariant .Kinematic)) := by
  refine ⟨signed_value_zero _ zero_value, ?_⟩
  apply ResidualRational.new_refusal_iff _ _ _ |>.mpr
  exact Or.inl rfl

theorem canonical_zero_source : ∃ den out,
    natValue den = 7 ∧
    free_surface.residual.NonnegativeRational.new free_surface.residual.arithmetic.Signed.ZERO den .Kinematic =
      ok (.Ok out) ∧ ResidualRational.ZeroNormalized out ∧ ResidualRational.value out = 0 := by
  obtain ⟨den, exact_den⟩ := natural_literal 7#u64
  change natValue den = 7 at exact_den
  obtain ⟨out, actual⟩ := (ResidualRational.new_success_iff free_surface.residual.arithmetic.Signed.ZERO den .Kinematic).mpr
    ⟨by unfold free_surface.residual.arithmetic.Signed.ZERO; rfl, by omega⟩
  have correct := ResidualRational.new_success _ den .Kinematic out actual
  have normalized := correct.2.2.2.2.1 zero_magnitude
  exact ⟨den, out, exact_den, actual, normalized, ResidualRational.normalized_zero_value out normalized⟩

theorem positive_unreduced_ratio_source : ∃ numerator den out,
    signedValue numerator = 6 ∧ natValue den = 8 ∧
    free_surface.residual.NonnegativeRational.new numerator den .Kinematic = ok (.Ok out) ∧
    ResidualRational.numeratorValue out = 6 ∧ ResidualRational.denominatorValue out = 8 ∧
    ResidualRational.value out = 3 / 4 := by
  obtain ⟨numerator, canonical, exact_num⟩ := signed_literal 6#i64
  change signedValue numerator = 6 at exact_num
  have positive_sign : numerator.negative = false := by
    unfold signedValue at exact_num
    split at exact_num
    · omega
    · simpa using (Bool.eq_false_iff.mpr (by assumption : numerator.negative ≠ true))
  obtain ⟨den, exact_den⟩ := natural_literal 8#u64
  change natValue den = 8 at exact_den
  obtain ⟨out, actual⟩ := (ResidualRational.new_success_iff numerator den .Kinematic).mpr
    ⟨positive_sign, by omega⟩
  have correct := ResidualRational.new_success numerator den .Kinematic out actual
  have magnitude_value : natValue numerator.magnitude = 6 := by
    have absolute := signed_value_natAbs numerator
    rw [exact_num] at absolute
    exact absolute.symm
  have unchanged := correct.2.2.2.2.2 (by omega : natValue numerator.magnitude ≠ 0)
  refine ⟨numerator, den, out, exact_num, exact_den, actual, ?_, ?_, ?_⟩
  · simpa only [ResidualRational.numeratorValue, unchanged.1] using magnitude_value
  · simpa only [ResidualRational.denominatorValue, unchanged.2] using exact_den
  · rw [correct.2.2.2.1, exact_num, exact_den]
    norm_num

private theorem signed_pair (a b : Std.I64) : ∃ values : SignedArray,
    ∀ phase : Fin 2, signedValue (arrayEntry values phase) = if phase.val = 0 then a.val else b.val := by
  obtain ⟨first, _, first_value⟩ := signed_literal a
  obtain ⟨second, _, second_value⟩ := signed_literal b
  refine ⟨Array.make 2#usize [first, second] (by rfl), ?_⟩
  intro phase
  fin_cases phase <;> simp [arrayEntry, Array.make, first_value, second_value]

def startWords : WordArray := Array.make 2#usize [0#u64, 0#u64] (by rfl)
def endWords : WordArray := Array.make 2#usize [1#u64, 2#u64] (by rfl)

set_option exponentiation.threshold 8192 in
private theorem small_capacity : 1000000 < capacity := by
  norm_num [capacity, Navier.SourceProofs.Inventory.radix]

theorem terminal_noncanonical_source (context : free_surface.residual.Context)
    (native0 native1 : SignedArray) (rate : Natural) :
    free_surface.residual.kinematic_numerator_loop context native0 native1 startWords endWords rate negativeZero 2#usize =
      ok (.Ok negativeZero) ∧ ¬Canonical negativeZero := by
  exact ⟨kinematic_numerator_terminal context native0 native1 _ _ rate negativeZero 2#usize (by decide),
    negative_zero_noncanonical⟩

theorem exact_quadratic_time_weights :
    quadratic 2 3 = 78 ∧ quadratic 2 (-3) = 6 ∧
      (quadratic 2 3 : ℚ) / 192 = (1 / 32 : ℚ) * (2 ^ 2 + 2 * 3 + 3 ^ 2 / 3) := by
  norm_num [quadratic]

theorem both_phases_source (seed : free_surface.residual.Context) : ∃ context native0 native1 rate out,
    signedValue context.beta = 1 ∧ natValue rate = 1 ∧
    phaseTerm context native0 native1 startWords endWords rate 0 = 5402 ∧
    phaseTerm context native0 native1 startWords endWords rate 1 = 21966 ∧
    free_surface.residual.kinematic_numerator context native0 native1 startWords endWords rate = ok (.Ok out) ∧
    Canonical out ∧ signedValue out = 27368 := by
  obtain ⟨beta, _, beta_value⟩ := signed_literal 1#i64
  change signedValue beta = 1 at beta_value
  let context := { seed with beta := beta }
  have context_beta : signedValue context.beta = 1 := beta_value
  obtain ⟨native0, native0_values⟩ := signed_pair 1#i64 2#i64
  obtain ⟨native1, native1_values⟩ := signed_pair 3#i64 5#i64
  obtain ⟨rate, rate_value⟩ := natural_literal 1#u64
  change natValue rate = 1 at rate_value
  have terms (i : Nat) (inside : i < 2) :
      phaseTerm context native0 native1 startWords endWords rate i = if i = 0 then 5402 else 21966 := by
    interval_cases i <;>
      simp only [phaseTerm, dif_pos inside, z0, z1, heightNumerator, quadratic, context_beta,
        native0_values, native1_values, rate_value] <;>
      norm_num [wordValue, startWords, endWords, arrayEntry, Array.make]
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists
    (kinematic_numerator_spec context native0 native1 startWords endWords rate)
  cases reply with
  | Ok out =>
    have success := kinematic_numerator_success context native0 native1 startWords endWords rate out called
    refine ⟨context, native0, native1, rate, out, context_beta, rate_value,
      by simpa using terms 0 (by decide), by simpa using terms 1 (by decide), called, success.1, ?_⟩
    rw [success.2, numeratorValue]
    norm_num [Finset.sum_range_succ, terms]
  | Err error =>
    obtain ⟨phase, current, _, accumulated, attempted, member, overflow⟩ := meaning.2
    have current_value : signedValue current = if phase.val = 0 then 0 else 5402 := by
      fin_cases phase <;>
        simpa [ResidualMoment.Accumulator, ResidualMoment.partialSum,
          ResidualMoment.signed_zero_value, Finset.sum_range_succ, terms] using accumulated.1
    have bound : attempted.natAbs ≤ 1000000 := by
      fin_cases phase <;>
        simp only [phaseOperations, z0, z1, heightNumerator, quadratic, context_beta,
          native0_values, native1_values, rate_value, current_value] at member <;>
        norm_num [wordValue, startWords, endWords, arrayEntry, Array.make] at member <;>
        rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        norm_num
    have room := small_capacity
    omega

private theorem high_scale_capacity : capacity ≤ natValue highNatural * scale := by
  have high_value : signedValue highSigned = (natValue highNatural : Int) := by
    simp only [highSigned, signedValue, Bool.false_eq_true, ↓reduceIte]
  have doubled := high_double_capacity
  rw [high_value, Int.natAbs_mul, Int.natAbs_natCast] at doubled
  change natValue highNatural * 2 = capacity at doubled
  rw [← doubled]
  exact Nat.mul_le_mul_left _ (by norm_num [scale])

private theorem product_refusal (calculation : Check Natural) (factors : List Nat) (stage : Stage)
    (total : calculation ⦃ reply => ResidualContext.ProductReply factors stage reply ⦄)
    (overflow : capacity ≤ factors.prod) : calculation = ok (.Err (.ArithmeticCapacity stage)) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok out =>
    have exact_value : natValue out = factors.prod := meaning
    have small := natValue_bound out
    rw [exact_value] at small
    omega
  | Err error => simpa only [meaning.1] using called

private theorem list_product_two (a b : Nat) : [a, b].prod = a * b := by
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one]

private theorem product_two_refusal (a b : Natural) (stage : Stage)
    (overflow : capacity ≤ natValue a * natValue b) :
    free_surface.residual.product2 a b stage = ok (.Err (.ArithmeticCapacity stage)) :=
  product_refusal _ _ stage (ResidualContext.product2_spec a b stage)
    (overflow.trans_eq (list_product_two _ _).symm)

private theorem kinematic_rate_refusal (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (native0 native1 : SignedArray) (s : Natural)
    (s_call : free_surface.residual.arithmetic.natural 281474976710656#u64 = ok s)
    (called : free_surface.residual.product2 context.kappa_denominator s .Kinematic = ok (.Err (.ArithmeticCapacity .Kinematic))) :
    free_surface.residual.kinematic context receipt native0 native1 = ok (.Err (.ArithmeticCapacity .Kinematic)) := by
  simp only [free_surface.residual.kinematic, free_surface.CellReceipt.impl.reconstruction,
    free_surface.CellReconstruction.impl.eta_start, free_surface.CellReconstruction.impl.eta_end,
    free_surface.Q44Phase.impl.words, NavierFreeSurfaceSource.free_surface.Q44Phase.impl.words,
    q48_equation, bind_tc_ok, s_call, called, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

/-- This arbitrary helper context carries no constructor or terminal reachability claim. -/
theorem earlier_rate_capacity_before_zero_denominator_source
    (seed : free_surface.residual.Context) (receipt : free_surface.CellReceipt) (native0 native1 : SignedArray) :
    let context := { seed with kappa_denominator := highNatural, native_denominator := reference.Register.ZERO 64#usize }
    natValue context.native_denominator = 0 ∧
      free_surface.residual.kinematic context receipt native0 native1 = ok (.Err (.ArithmeticCapacity .Kinematic)) := by
  dsimp only
  refine ⟨zero_value, ?_⟩
  obtain ⟨s, s_call, s_value⟩ := spec_imp_exists (natural_spec 281474976710656#u64)
  have s_exact : natValue s = scale := by
    calc natValue s = 281474976710656 := s_value
         _ = scale := by norm_num [scale]
  have called := product_two_refusal highNatural s .Kinematic (by rw [s_exact]; exact high_scale_capacity)
  exact kinematic_rate_refusal _ receipt native0 native1 s s_call called

theorem minimum_signed_endpoint_decode_source : ∃ out,
    free_surface.residual.arithmetic.Signed.from_word 9223372036854775808#u64 = ok out ∧
      Canonical out ∧ signedValue out = -(2 ^ 63) := by
  obtain ⟨out, called, canonical, value⟩ := spec_imp_exists (from_word_spec 9223372036854775808#u64)
  refine ⟨out, called, canonical, ?_⟩
  rw [value]
  norm_num [wordValue]

private theorem signed_success (calculation : Result (core.result.Result Signed Unit)) (wanted : Int)
    (total : calculation ⦃ reply => SignedReply reply wanted ⦄) (small : wanted.natAbs < capacity) :
    ∃ out, calculation = ok (.Ok out) ∧ Canonical out ∧ signedValue out = wanted := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok out => exact ⟨out, called, meaning⟩
  | Err error => exact False.elim (Nat.not_le_of_lt small meaning)

private theorem zero_word_read : Array.index_usize startWords 0#usize = ok 0#u64 := by
  simpa [startWords, arrayEntry, Array.make] using array_read startWords 0#usize (by decide)

private theorem repeat_read (value : Signed) :
    Array.index_usize (Array.repeat 2#usize value) 0#usize = ok value := by
  simpa [arrayEntry, Array.repeat] using array_read (Array.repeat 2#usize value) 0#usize (by decide)

private theorem body_done (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Natural) (current : Signed) (phase : Std.Usize)
    (reply : core.result.Result Signed Refusal)
    (actual : free_surface.residual.kinematic_numerator_loop.body context native0 native1 eta0 eta1 rate current phase =
      ok (.done reply)) :
    free_surface.residual.kinematic_numerator_loop context native0 native1 eta0 eta1 rate current phase = ok reply := by
  have total : free_surface.residual.kinematic_numerator_loop context native0 native1 eta0 eta1 rate current phase
      ⦃ out => out = reply ⦄ := by
    unfold free_surface.residual.kinematic_numerator_loop
    apply loop.spec_decr_nat (measure := fun _ => 0)
      (inv := fun state : Signed × Std.Usize => state.1 = current ∧ state.2 = phase)
      (post := fun out => out = reply)
      (body := fun (value, index) => free_surface.residual.kinematic_numerator_loop.body
        context native0 native1 eta0 eta1 rate value index) (x := (current, phase))
    · rintro ⟨value, index⟩ ⟨sameV, sameI⟩
      change value = current at sameV
      change index = phase at sameI
      simp only [sameV, sameI, actual, spec_ok]
    · exact ⟨rfl, rfl⟩
  obtain ⟨out, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

theorem product_refusal_and_loop_propagation_source (seed : free_surface.residual.Context) :
    ∃ context native0 native1 rate,
      free_surface.residual.kinematic_numerator_loop.body context native0 native1 startWords startWords rate
          free_surface.residual.arithmetic.Signed.ZERO 0#usize =
        ok (.done (.Err (.ArithmeticCapacity .Kinematic))) ∧
      free_surface.residual.kinematic_numerator context native0 native1 startWords startWords rate =
        ok (.Err (.ArithmeticCapacity .Kinematic)) := by
  obtain ⟨two, _, two_value⟩ := signed_literal 2#i64
  change signedValue two = 2 at two_value
  obtain ⟨rate, _⟩ := natural_literal 1#u64
  let context := { seed with beta := highSigned }
  let native0 := Array.repeat 2#usize two
  let native1 := Array.repeat 2#usize free_surface.residual.arithmetic.Signed.ZERO
  obtain ⟨word, word_call, _, _⟩ := spec_imp_exists (from_word_spec 0#u64)
  obtain ⟨delta, delta_call, _, delta_value⟩ := signed_success _ 0
    (by simpa only [sub_self] using signed_subtract_spec word word)
    (by simpa only [Int.natAbs_zero] using capacity_positive)
  obtain ⟨scaled, scaled_call, _, scaled_value⟩ := signed_success _ 0
    (by simpa only [delta_value, zero_mul] using signed_scale_word_spec delta 32#u64)
    (by simpa only [Int.natAbs_zero] using capacity_positive)
  obtain ⟨height, height_call, _, _⟩ := signed_success _ 0
    (by simpa only [scaled_value, zero_mul] using signed_scale_spec scaled rate)
    (by simpa only [Int.natAbs_zero] using capacity_positive)
  have product_call : free_surface.residual.arithmetic.Signed.multiply highSigned two = ok (.Err ()) := by
    apply (signed_multiply_refusal_iff highSigned two).mpr
    rw [two_value, high_double_capacity]
  have refused : free_surface.residual.kinematic_numerator_loop.body context native0 native1 startWords startWords rate
      free_surface.residual.arithmetic.Signed.ZERO 0#usize = ok (.done (.Err (.ArithmeticCapacity .Kinematic))) := by
    simp only [free_surface.residual.kinematic_numerator_loop.body, if_pos (by decide : 0#usize < 2#usize),
      zero_word_read, repeat_read, context, native0, word_call, delta_call, scaled_call, height_call,
      product_call, free_surface.residual.checked, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  exact ⟨context, native0, native1, rate, refused, body_done context native0 native1 startWords startWords
    rate _ 0#usize _ refused⟩

private theorem high_signed_natural : signedValue highSigned = (natValue highNatural : Int) := by
  simp only [highSigned, signedValue, Bool.false_eq_true, ↓reduceIte]

private theorem high_times_thirty_two_capacity : capacity ≤ (32 * (natValue highNatural : Int)).natAbs := by
  have doubled := high_double_capacity
  rw [high_signed_natural, Int.natAbs_mul, Int.natAbs_natCast] at doubled
  change natValue highNatural * 2 = capacity at doubled
  have expanded := Nat.mul_le_mul_left (natValue highNatural) (by decide : 2 ≤ 32)
  rw [doubled] at expanded
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, show Int.natAbs (32 : Int) = 32 from rfl, Nat.mul_comm] using expanded

def oneWords : WordArray := Array.repeat 2#usize 1#u64

private theorem one_word_read : Array.index_usize oneWords 0#usize = ok 1#u64 := by
  simpa [oneWords, arrayEntry, Array.repeat] using array_read oneWords 0#usize (by decide)

/-- Intermediate checked scaling may refuse even when both complete phase quadratics vanish. -/
theorem scale_refusal_with_cancellation_source (seed : free_surface.residual.Context) :
    ∃ context native rate,
      numeratorValue context native native startWords oneWords rate = 0 ∧
      free_surface.residual.kinematic_numerator context native native startWords oneWords rate =
        ok (.Err (.ArithmeticCapacity .Kinematic)) := by
  obtain ⟨thirtyTwo, _, thirtyTwo_value⟩ := signed_literal 32#i64
  change signedValue thirtyTwo = 32 at thirtyTwo_value
  let context := { seed with beta := highSigned }
  let native := Array.repeat 2#usize thirtyTwo
  have mathematical_zero : numeratorValue context native native startWords oneWords highNatural = 0 := by
    unfold numeratorValue
    apply Finset.sum_eq_zero
    intro i inside
    have small := Finset.mem_range.mp inside
    interval_cases i <;>
      norm_num [phaseTerm, z0, z1, heightNumerator, quadratic, context, native, high_signed_natural,
        thirtyTwo_value, wordValue, startWords, oneWords, arrayEntry, Array.repeat, Array.make] <;> ring
  obtain ⟨lastWord, last_call, _, last_value⟩ := spec_imp_exists (from_word_spec 1#u64)
  have last_exact : signedValue lastWord = 1 := by simpa [wordValue] using last_value
  obtain ⟨firstWord, first_call, _, first_value⟩ := spec_imp_exists (from_word_spec 0#u64)
  have first_exact : signedValue firstWord = 0 := by simpa [wordValue] using first_value
  obtain ⟨delta, delta_call, _, delta_value⟩ := signed_success _ 1
    (by simpa only [last_exact, first_exact, sub_zero] using signed_subtract_spec lastWord firstWord)
    (by have room := small_capacity; norm_num; omega)
  obtain ⟨scaled, scaled_call, _, scaled_value⟩ := signed_success _ 32
    (by simpa only [delta_value, one_mul, show (32#u64 : Std.U64).val = 32 from rfl, Nat.cast_ofNat] using
      signed_scale_word_spec delta 32#u64) (by have room := small_capacity; norm_num; omega)
  have scale_call : free_surface.residual.arithmetic.Signed.scale scaled highNatural = ok (.Err ()) := by
    apply (signed_scale_refusal_iff scaled highNatural).mpr
    rw [scaled_value]
    exact high_times_thirty_two_capacity
  have refused : free_surface.residual.kinematic_numerator_loop.body context native native startWords oneWords highNatural
      free_surface.residual.arithmetic.Signed.ZERO 0#usize = ok (.done (.Err (.ArithmeticCapacity .Kinematic))) := by
    simp only [free_surface.residual.kinematic_numerator_loop.body, if_pos (by decide : 0#usize < 2#usize),
      one_word_read, zero_word_read, last_call, first_call, delta_call, scaled_call, scale_call,
      free_surface.residual.checked, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  exact ⟨context, native, highNatural, mathematical_zero,
    body_done context native native startWords oneWords highNatural _ 0#usize _ refused⟩

private theorem loop_refuses_final_capacity (context : free_surface.residual.Context) (native0 native1 : SignedArray)
    (eta0 eta1 : WordArray) (rate : Natural) (initial : Signed)
    (overflow : capacity ≤ (signedValue initial + numeratorValue context native0 native1 eta0 eta1 rate).natAbs) :
    free_surface.residual.kinematic_numerator_loop context native0 native1 eta0 eta1 rate initial 0#usize =
      ok (.Err (.ArithmeticCapacity .Kinematic)) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists
    (kinematic_numerator_loop_spec context native0 native1 eta0 eta1 rate initial initial 0 0#usize
      (by decide) (by decide) (ResidualMoment.accumulator_initial _ _ _))
  cases reply with
  | Err error => simpa only [meaning.1] using called
  | Ok out =>
    have exact_value : signedValue out = signedValue initial + numeratorValue context native0 native1 eta0 eta1 rate := by
      simpa only [ResidualMoment.partial_zero, numeratorValue] using meaning.1
    have bounded : (signedValue out).natAbs < capacity := by
      rw [signed_value_natAbs]
      exact natValue_bound _
    rw [exact_value] at bounded
    omega

private theorem positive_natural_value (value : Natural) : signedValue ⟨false, value⟩ = (natValue value : Int) := by
  simp only [signedValue, Bool.false_eq_true, ↓reduceIte]

/-- This private loop seed is arbitrary; it is not the zero-seeded wrapper state. -/
theorem accumulator_refusal_source (seed : free_surface.residual.Context) : ∃ context native rate initial term,
    signedValue term = 6144 ∧
    numeratorValue context native native startWords oneWords rate = 12288 ∧
    free_surface.residual.arithmetic.Signed.add initial term = ok (.Err ()) ∧
    free_surface.residual.kinematic_numerator_loop context native native startWords oneWords rate initial 0#usize =
      ok (.Err (.ArithmeticCapacity .Kinematic)) := by
  obtain ⟨zero, _, zero_value⟩ := signed_literal 0#i64
  change signedValue zero = 0 at zero_value
  obtain ⟨term, _, term_value⟩ := signed_literal 6144#i64
  change signedValue term = 6144 at term_value
  obtain ⟨rate, rate_value⟩ := natural_literal 1#u64
  change natValue rate = 1 at rate_value
  let context := { seed with beta := zero }
  let native := Array.repeat 2#usize zero
  let initial : Signed := ⟨false, ResidualArithmeticRegressions.maximumRegister⟩
  have initial_value : signedValue initial = (natValue ResidualArithmeticRegressions.maximumRegister : Int) :=
    positive_natural_value _
  have whole : numeratorValue context native native startWords oneWords rate = 12288 := by
    norm_num [numeratorValue, phaseTerm, z0, z1, heightNumerator, quadratic, context, native,
      zero_value, rate_value, wordValue, startWords, oneWords, arrayEntry, Array.repeat, Array.make,
      Finset.sum_range_succ]
  have overflow (added : Int) (large : 1 ≤ added) : capacity ≤ (signedValue initial + added).natAbs := by
    rw [initial_value]
    have cast_abs : ((Int.natAbs ((natValue ResidualArithmeticRegressions.maximumRegister : Int) + added) : Nat) : Int) =
        (natValue ResidualArithmeticRegressions.maximumRegister : Int) + added :=
      Int.ofNat_natAbs_of_nonneg (by omega)
    have filled : (natValue ResidualArithmeticRegressions.maximumRegister : Int) + 1 = (capacity : Int) := by
      exact_mod_cast ResidualArithmeticRegressions.maximumRegister_value
    have bound : (capacity : Int) ≤ ((Int.natAbs ((natValue ResidualArithmeticRegressions.maximumRegister : Int) + added) : Nat) : Int) := by
      rw [cast_abs]
      omega
    exact_mod_cast bound
  have add_refusal : free_surface.residual.arithmetic.Signed.add initial term = ok (.Err ()) := by
    apply (signed_add_refusal_iff initial term).mpr
    rw [term_value]
    exact overflow 6144 (by decide)
  refine ⟨context, native, rate, initial, term, term_value, whole, add_refusal, ?_⟩
  apply loop_refuses_final_capacity context native native startWords oneWords rate initial
  rw [whole]
  exact overflow 12288 (by decide)

def minimumWords : WordArray := Array.repeat 2#usize 9223372036854775808#u64

set_option exponentiation.threshold 8192 in
private theorem endpoint_capacity : 2 ^ 144 < capacity := by
  norm_num [capacity, Navier.SourceProofs.Inventory.radix]

theorem minimum_signed_endpoints_kinematic_source (seed : free_surface.residual.Context) :
    ∃ context native rate out,
      free_surface.residual.kinematic_numerator context native native startWords minimumWords rate = ok (.Ok out) ∧
      Canonical out ∧ signedValue out = 12 * (2 ^ 68 + 1) ^ 2 := by
  obtain ⟨one, _, one_value⟩ := signed_literal 1#i64
  change signedValue one = 1 at one_value
  let context := { seed with beta := one }
  let native := Array.repeat 2#usize one
  obtain ⟨rate, rate_value⟩ := natural_literal 1#u64
  change natValue rate = 1 at rate_value
  have terms (i : Nat) (inside : i < 2) :
      phaseTerm context native native startWords minimumWords rate i = 6 * (2 ^ 68 + 1) ^ 2 := by
    interval_cases i <;>
      norm_num [phaseTerm, z0, z1, heightNumerator, quadratic, context, native, one_value,
        rate_value, wordValue, startWords, minimumWords, arrayEntry, Array.repeat, Array.make]
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists
    (kinematic_numerator_spec context native native startWords minimumWords rate)
  cases reply with
  | Ok out =>
    have success := kinematic_numerator_success context native native startWords minimumWords rate out called
    refine ⟨context, native, rate, out, called, success.1, ?_⟩
    rw [success.2, numeratorValue]
    norm_num [Finset.sum_range_succ, terms]
  | Err error =>
    obtain ⟨phase, current, _, accumulated, attempted, member, overflow⟩ := meaning.2
    have current_value : signedValue current = if phase.val = 0 then 0 else 6 * (2 ^ 68 + 1) ^ 2 := by
      fin_cases phase <;>
        simpa [ResidualMoment.Accumulator, ResidualMoment.partialSum, ResidualMoment.signed_zero_value,
          Finset.sum_range_succ, terms] using accumulated.1
    have bounded : attempted.natAbs ≤ 2 ^ 144 := by
      fin_cases phase <;>
        norm_num [phaseOperations, z0, z1, heightNumerator, quadratic, context, native, one_value,
          rate_value, current_value, wordValue, startWords, minimumWords, arrayEntry, Array.repeat, Array.make] at member <;>
        rcases member with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        norm_num
    have room := endpoint_capacity
    omega

def zeroNative : SignedArray := Array.repeat 2#usize free_surface.residual.arithmetic.Signed.ZERO

private theorem zero_native_value (phase : Fin 2) : signedValue (arrayEntry zeroNative phase) = 0 := by
  simpa only [zeroNative, arrayEntry, Array.repeat, List.getElem_replicate] using ResidualMoment.signed_zero_value

private theorem zero_phase_term (context : free_surface.residual.Context) (eta : WordArray) (rate : Natural) (index : Nat) :
    phaseTerm context zeroNative zeroNative eta eta rate index = 0 := by
  unfold phaseTerm
  split
  · simp only [z0, z1, heightNumerator, zero_native_value, sub_self, zero_mul, mul_zero, quadratic, zero_add]
  · rfl

private theorem zero_raw_numerator (context : free_surface.residual.Context) (eta : WordArray) (rate : Nat) :
    rawNumerator context zeroNative zeroNative eta eta rate = 0 := by
  unfold rawNumerator
  apply Finset.sum_eq_zero
  intro i member
  simp only [dif_pos (Finset.mem_range.mp member), zero_native_value, z1, sub_self, zero_mul,
    mul_zero, quadratic, zero_add]

private theorem zero_phase_no_failure (context : free_surface.residual.Context) (eta : WordArray) (rate : Natural) :
    ¬PhaseFailure context zeroNative zeroNative eta eta rate free_surface.residual.arithmetic.Signed.ZERO 0 := by
  rintro ⟨phase, current, _, prior, attempted, member, overflow⟩
  have current_value : signedValue current = 0 := by
    simpa only [ResidualMoment.partialSum, zero_phase_term, ResidualMoment.signed_zero_value,
      Finset.sum_const_zero, add_zero, sub_zero] using prior.1
  have empty : attempted = 0 := by
    simpa only [phaseOperations, z0, z1, heightNumerator, zero_native_value, current_value,
      sub_self, zero_mul, mul_zero, sub_zero, add_zero, quadratic, zero_add, List.mem_cons,
      List.not_mem_nil, or_false, or_self] using member
  rw [empty, Int.natAbs_zero] at overflow
  have positive := capacity_positive
  omega

private theorem prefix_two_no_overflow (a b : Nat) (first : a < capacity) (whole : a * b < capacity) :
    ¬ResidualContext.PrefixOverflow [a, b] := by
  rintro ⟨count, positive, bounded, overflow⟩
  have small : count ≤ 2 := by simpa using bounded
  interval_cases count <;> simp_all only [List.take_succ_cons, List.take_zero, List.prod_cons,
    List.prod_nil, Nat.mul_one] <;> omega

private theorem zero_wrapper_reply (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (calculation : Check ResidualRational.Stored)
    (total : calculation ⦃ reply => KinematicReply context receipt zeroNative zeroNative reply ⦄)
    (dk : natValue context.kappa_denominator = 1) (da : natValue context.native_denominator = 1)
    (eta : etaStart receipt = etaEnd receipt) :
    ∃ out, calculation = ok (.Ok out) ∧ ResidualRational.ZeroNormalized out ∧ ResidualRational.value out = 0 := by
  have raw_zero : rawNumerator context zeroNative zeroNative (etaStart receipt) (etaEnd receipt)
      (natValue context.kappa_denominator * scale) = 0 := by
    rw [← eta]
    exact zero_raw_numerator context _ _
  have small_scale : scale < capacity :=
    (by norm_num [scale] : scale < 2 ^ 144).trans endpoint_capacity
  have small_one : 1 < capacity := (by norm_num : 1 < 2 ^ 144).trans endpoint_capacity
  have no_prefix := prefix_two_no_overflow 1 scale small_one (by simpa only [Nat.one_mul] using small_scale)
  have square_small : scale ^ 2 < capacity :=
    (by norm_num [scale] : scale ^ 2 < 2 ^ 144).trans endpoint_capacity
  have denominator_small : scale ^ 2 * 192 < capacity :=
    (by norm_num [scale] : scale ^ 2 * 192 < 2 ^ 144).trans endpoint_capacity
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok out =>
    have normalized := meaning.2.2.2 raw_zero
    exact ⟨out, called, normalized, ResidualRational.normalized_zero_value out normalized⟩
  | Err error =>
    rcases meaning with ⟨_, failed⟩ | ⟨_, failed⟩
    · rcases failed with overflow | overflow | ⟨rate, _, failed⟩ | overflow | overflow
      · exact False.elim (no_prefix (by simpa only [dk] using overflow))
      · exact False.elim (no_prefix (by simpa only [da] using overflow))
      · rw [← eta] at failed
        exact False.elim (zero_phase_no_failure context _ rate failed)
      · rw [da, Nat.one_mul] at overflow
        omega
      · rw [denominator, da, Nat.one_mul] at overflow
        omega
    · rw [da] at failed
      omega

/-- The other Context fields are arbitrary; this fixture makes no admission claim. -/
theorem zero_kinematic_wrapper_source (context : free_surface.residual.Context) (receipt : free_surface.CellReceipt)
    (dk : natValue context.kappa_denominator = 1) (da : natValue context.native_denominator = 1)
    (eta : etaStart receipt = etaEnd receipt) :
    ∃ out, free_surface.residual.kinematic context receipt zeroNative zeroNative = ok (.Ok out) ∧
      ResidualRational.ZeroNormalized out ∧ ResidualRational.value out = 0 :=
  zero_wrapper_reply context receipt _ (kinematic_spec context receipt zeroNative zeroNative) dk da eta

end
end Navier.FreeSurface.ResidualKinematicRegressions
