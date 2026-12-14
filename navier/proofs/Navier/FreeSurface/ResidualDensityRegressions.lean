import Navier.FreeSurface.ResidualDensity
import Navier.FreeSurface.ResidualPolynomialRegressions
import Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions

/-! Source controls for re-admission, full-mode decoding, all twelve coefficients and
ordered capacity refusal. Physical fixture conclusions retain actual source-call premises. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
  Navier.FreeSurface.ResidualPolynomialRegressions Navier.FreeSurface.ResidualContext
  Navier.FreeSurface.ResidualDensity
open Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab

namespace Navier.FreeSurface.ResidualDensityRegressions

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] natValue signedValue coefficient rational stored

private theorem signed_literal (word : Std.I64) : ∃ x : Signed, Canonical x ∧ signedValue x = word.val := by
  obtain ⟨x, _, canonical, value⟩ := spec_imp_exists (from_word_spec (IScalar.hcast .U64 word))
  exact ⟨x, canonical, value.trans (signed_word_cast word)⟩

private theorem zero_signed : signedValue free_surface.residual.arithmetic.Signed.ZERO = 0 :=
  signed_value_zero _ zero_magnitude

private theorem capacity_positive : 0 < capacity := by
  have bound := natValue_bound free_surface.residual.arithmetic.Signed.ZERO.magnitude
  simpa only [zero_magnitude] using bound

private theorem coefficient_fits (p : Stored) (i : Nat) : (coefficient p i).natAbs < capacity := by
  by_cases inside : i < 12
  · rw [coefficient_inside _ _ inside, signedValue_abs]
    exact natValue_bound _
  · rw [coefficient_outside _ _ (by omega)]
    exact capacity_positive

private theorem zero_scales_no_failure (initial curvature massPolynomial : Stored) (i : Nat) :
    ¬DensityFailure initial curvature massPolynomial free_surface.residual.arithmetic.Signed.ZERO
      free_surface.residual.arithmetic.Signed.ZERO i := by
  have fits := coefficient_fits initial i
  have room := capacity_positive
  simp only [DensityFailure, strainTerm, massTerm, firstDifference, densityTerm, zero_signed,
    mul_zero, sub_zero, Int.natAbs_zero]
  omega

/-- Zero scales still normalize every output coefficient and do not rely on source
canonicality of the initial polynomial. -/
theorem zero_scales_preserve_coefficients_source (initial curvature massPolynomial : Stored) :
    ∃ out, free_surface.residual.density_coefficients initial free_surface.residual.arithmetic.Signed.ZERO
      free_surface.residual.arithmetic.Signed.ZERO curvature massPolynomial = ok (.Ok out) ∧
      AllCanonical out ∧ ∀ i, coefficient out i = coefficient initial i := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists
    (density_coefficients_spec initial curvature massPolynomial free_surface.residual.arithmetic.Signed.ZERO
      free_surface.residual.arithmetic.Signed.ZERO)
  cases reply with
  | Ok out =>
    refine ⟨out, called, meaning.1, ?_⟩
    intro i
    simpa only [densityTerm, firstDifference, strainTerm, massTerm, zero_signed, mul_zero, sub_zero] using meaning.2 i
  | Err _ =>
    obtain ⟨i, _, _, failed⟩ := meaning.2
    exact False.elim (zero_scales_no_failure initial curvature massPolynomial i failed)

theorem zero_density_coefficients_source : ∃ out,
    free_surface.residual.density_coefficients zero free_surface.residual.arithmetic.Signed.ZERO
      free_surface.residual.arithmetic.Signed.ZERO zero zero = ok (.Ok out) ∧
      AllCanonical out ∧ rational out unitDenominator = 0 := by
  obtain ⟨out, called, canonical, values⟩ := zero_scales_preserve_coefficients_source zero zero zero
  refine ⟨out, called, canonical, ?_⟩
  apply Polynomial.ext
  intro i
  simp only [rational_coefficient, values, zero_coefficient, Int.cast_zero, zero_div, Polynomial.coeff_zero]

/-- Degree-seven source words reach degree eleven after K/Kstar composition, and the
actual density loop retains that last coefficient rather than silently truncating it. -/
theorem degree_seven_to_eleven_density_source : ∃ p0 p1 p2 p3 p4 out,
    free_surface.residual.Polynomial.auxiliary degreeSevenWords = ok p0 ∧
      free_surface.residual.Polynomial.primitive p0 false = ok (.Ok p1) ∧
      free_surface.residual.Polynomial.primitive p1 false = ok (.Ok p2) ∧
      free_surface.residual.Polynomial.primitive p2 true = ok (.Ok p3) ∧
      free_surface.residual.Polynomial.primitive p3 true = ok (.Ok p4) ∧
      free_surface.residual.density_coefficients p4 free_surface.residual.arithmetic.Signed.ZERO
        free_surface.residual.arithmetic.Signed.ZERO zero zero = ok (.Ok out) ∧
      coefficient out 11 = 74550012768000 ∧ (rational out fourthDenominator).natDegree = 11 := by
  obtain ⟨p0, p1, p2, p3, p4, auxiliary, call1, call2, call3, call4, _, top, _⟩ :=
    degree_seven_to_eleven_after_four_source
  obtain ⟨out, density, _, values⟩ := zero_scales_preserve_coefficients_source p4 zero zero
  have out_top : coefficient out 11 = 74550012768000 := (values 11).trans top
  refine ⟨p0, p1, p2, p3, p4, out, auxiliary, call1, call2, call3, call4, density, out_top, ?_⟩
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (rational_degree _ _)
  rw [rational_coefficient, out_top]
  exact div_ne_zero (by norm_num) (by exact_mod_cast Nat.ne_of_gt fourthDenominator.property)

def zeroMode : Array Std.I32 2#usize := Array.make 2#usize [0#i32, 0#i32] (by rfl)
def minimumMode : Array Std.I32 2#usize :=
  Array.make 2#usize [(-2147483648)#i32, (-2147483648)#i32] (by rfl)

theorem zero_mode_refusal_source : free_surface.residual.mode_square zeroMode = ok (.Err .ZeroMode) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (mode_square_spec zeroMode)
  have exact_square : modeSquare zeroMode = 0 := by
    norm_num [modeSquare_formula, zeroMode, arrayEntry, Array.make]
  cases reply with
  | Ok out => exact False.elim (by have := meaning.1; have := meaning.2; omega)
  | Err _ => simpa only [meaning.1] using called

theorem i32_minimum_mode_source : ∃ squared,
    free_surface.residual.mode_square minimumMode = ok (.Ok squared) ∧ squared.val = 2 ^ 63 := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (mode_square_spec minimumMode)
  have exact_square : modeSquare minimumMode = 2 ^ 63 := by
    norm_num [modeSquare_formula, minimumMode, arrayEntry, Array.make]
  cases reply with
  | Ok out => exact ⟨out, called, meaning.1.trans exact_square⟩
  | Err _ => exact False.elim (by have := meaning.2; norm_num [exact_square] at this)

/-- Re-admission compares the original cache as well as re-reading its ratio tuple. -/
def zeroCachedReceipt (seed : free_surface.CellReceipt) : free_surface.CellReceipt :=
  { seed with reconstruction := { seed.reconstruction with parameters :=
    { seed.reconstruction.parameters with kappa_denominator := 0#u128 } } }

theorem altered_cache_refusal_source (seed : free_surface.CellReceipt) (m : Std.U64) :
    (zeroCachedReceipt seed).reconstruction.parameters.ratios = seed.reconstruction.parameters.ratios ∧
    free_surface.residual.Context.new (zeroCachedReceipt seed) m = ok (.Err .ParameterAdmission) := by
  refine ⟨rfl, context_new_admission_refusal _ _ ?_⟩
  intro admitted
  have positive := (Success.parameter_bounds _ admitted).2.1
  change 0 < (0#u128).val at positive
  norm_num at positive

private theorem single_coefficient (index : Std.Usize) (value : Signed) (i : Nat) :
    coefficient (replace zero index value) i =
      if index.val = i then (if i < 12 then signedValue value else 0) else 0 := by
  rw [coefficient_replace_formula, zero_coefficient]

private theorem multiply_opposites (x : Int) : (0 - x * 2) - x * (-2) = 0 := by ring

/-- A zero final coefficient cannot rescue an overflowing earlier product. -/
theorem cancelling_products_refuse_source : ∃ curvature two negative_two,
    signedValue two = 2 ∧ signedValue negative_two = -2 ∧
      densityTerm zero curvature curvature two negative_two 0 = 0 ∧
      free_surface.residual.density_coefficients zero two negative_two curvature curvature =
        ok (.Err (.ArithmeticCapacity .Density)) := by
  obtain ⟨two, _, two_value⟩ := signed_literal 2#i64
  obtain ⟨negative_two, _, negative_two_value⟩ := signed_literal (-2)#i64
  change signedValue two = 2 at two_value
  change signedValue negative_two = -2 at negative_two_value
  let curvature := replace zero 0#usize highSigned
  have first : coefficient curvature 0 = signedValue highSigned := by
    simp only [curvature, single_coefficient, show (0#usize).val = 0 from rfl, ↓reduceIte, if_pos (by decide : 0 < 12)]
  have overflow : capacity ≤ (strainTerm curvature two 0).natAbs := by
    rw [strainTerm, first, two_value, high_double_capacity]
  refine ⟨curvature, two, negative_two, two_value, negative_two_value, ?_,
    density_coefficients_failure_refusal zero curvature curvature two negative_two
      ⟨0, by decide, Or.inl overflow⟩⟩
  simp only [densityTerm, firstDifference, strainTerm, massTerm, zero_coefficient, first, two_value, negative_two_value]
  exact multiply_opposites _

/-- The last coefficient is checked after a nonempty safe prefix. -/
theorem last_coefficient_capacity_refusal_source : ∃ curvature two,
    (∀ i < 11, coefficient curvature i = 0) ∧
      coefficient curvature 11 = signedValue highSigned ∧
      free_surface.residual.density_coefficients zero two free_surface.residual.arithmetic.Signed.ZERO curvature zero =
        ok (.Err (.ArithmeticCapacity .Density)) := by
  obtain ⟨two, _, two_value⟩ := signed_literal 2#i64
  change signedValue two = 2 at two_value
  let curvature := replace zero 11#usize highSigned
  have top : coefficient curvature 11 = signedValue highSigned := by
    simp only [curvature, single_coefficient, show (11#usize).val = 11 from rfl, ↓reduceIte, if_pos (by decide : 11 < 12)]
  have overflow : capacity ≤ (strainTerm curvature two 11).natAbs := by
    rw [strainTerm, top, two_value, high_double_capacity]
  refine ⟨curvature, two, ?_, top,
    density_coefficients_failure_refusal zero curvature zero two free_surface.residual.arithmetic.Signed.ZERO
      ⟨11, by decide, Or.inl overflow⟩⟩
  intro i before
  simp only [curvature, single_coefficient, show (11#usize).val = 11 from rfl, if_neg (by omega : 11 ≠ i)]

/-- An omitted source top coefficient is a real guard refusal, not an assumed degree certificate. -/
theorem omitted_top_degree_source_control : ∃ input,
    coefficient input 11 = 1 ∧
      free_surface.residual.Polynomial.primitive input false = ok (.Err (.ArithmeticCapacity .Primitive)) ∧
      free_surface.residual.Polynomial.primitive input true = ok (.Err (.ArithmeticCapacity .Primitive)) :=
  omitted_top_degree_source_refusal

/-- The actual source constructor separates the unit spring from the q=5 target spring. -/
theorem stationary_native_target_springs (receipt : free_surface.CellReceipt)
    (shape : receipt.reconstruction = Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryReconstruction)
    (context : free_surface.residual.Context)
    (constructed : free_surface.residual.Context.new receipt 25#u64 = ok (.Ok context)) :
    (natValue context.kappa_native : ℚ) / natValue context.kappa_denominator = 2 ∧
      (natValue context.kappa_target : ℚ) / natValue context.kappa_denominator = 26 := by
  have meaning := context_new_meaning receipt 25#u64 context constructed
  rw [meaning.numbers.kappa_native, meaning.numbers.kappa_target, meaning.numbers.kappa_denominator, shape]
  norm_num [targetNumerator, Admission.kappaNumerator, Admission.kappaDenominator,
    Admission.numerator, Admission.denominator, Admission.ratioWord,
    Navier.Semantics.FreeSurfaceModalCandidateFixtures.stationaryReconstruction,
    ObservationRegressions.unitParameters, AdmissionRegressions.uniformRatios, Array.make]

/-- The physical ramp control is realized by an actual producer receipt. This is a
producer existence result, not a claim that every residual-checker witness fits. -/
theorem quintic_fixture_receipt_source :
    ∃ receipt after remaining,
      free_surface.commit.Producer.advance
        (Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampOwner .Quintic)
        (Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPacket false false) ⟨1#u32⟩ =
          ok (.Ok receipt, after, remaining) ∧
      Success.ReceiptMeaning (Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampOwner .Quintic)
        (Navier.Semantics.FreeSurfaceModalCandidateFixtures.rampPacket false false) receipt ∧
      receipt.reconstruction = Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions.quinticRamp :=
  Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions.quintic_ramp_actual

/-- The source-realizable quintic two-phase ramp's top density coefficient survives the
new actual-call bridge; it cannot be replaced by a lower-degree polynomial. -/
theorem quintic_actual_density_top (receipt : free_surface.CellReceipt)
    (shape : receipt.reconstruction = Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions.quinticRamp)
    (context : free_surface.residual.Context) (curvature : Stored) (out0 out1 : Fin 2 → Stored)
    (constructed : free_surface.residual.Context.new receipt 25#u64 = ok (.Ok context))
    (actual_curvature : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (calls0 : ∀ phase, DensitySourceCalls context receipt.reconstruction false phase curvature (out0 phase))
    (calls1 : ∀ phase, DensitySourceCalls context receipt.reconstruction true phase curvature (out1 phase)) :
    let meaning := context_new_meaning receipt 25#u64 context constructed
    let d := sourceDensityDenominator meaning (by decide : 0 < (25#u64).val)
    (rational (out1 0) d - rational (out0 0) d).coeff 7 = 25 * 2863337990938 / (42 * 2 ^ 92) ∧
      (rational (out1 1) d - rational (out0 1) d).coeff 7 = -(25 * 2863337990938 / (42 * 2 ^ 92)) := by
  have same_mode : waveSquareRat Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions.q5 = ((25#u64).val : ℚ) := by
    norm_num [waveSquareRat, Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions.q5,
      Navier.Semantics.FreeSurfaceModeIndex.frequency, Navier.Semantics.FreeSurfaceModeIndex.xAxis]
  have first (i : Fin 2) := density_source_success receipt 25#u64 context
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions.q5 same_mode (by decide)
    false i curvature (out0 i) constructed actual_curvature (calls0 i)
  have last (i : Fin 2) := density_source_success receipt 25#u64 context
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions.q5 same_mode (by decide)
    true i curvature (out1 i) constructed actual_curvature (calls1 i)
  dsimp only
  rw [first 0, first 1, last 0, last 1, shape]
  exact Navier.Semantics.FreeSurfaceSourcePolynomialResidualRegressions.quintic_ramp_top_degree_control

end

end Navier.FreeSurface.ResidualDensityRegressions
