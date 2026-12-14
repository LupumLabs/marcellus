import Navier.FreeSurface.ResidualPhase
import Navier.FreeSurface.ResidualPolynomialRegressions

/-! Source controls for phase custody, temporal coefficient meaning and refusal order.
Conditional whole-phase controls do not claim numeric success or public reachability. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
  Navier.FreeSurface.ResidualPhase Navier.FreeSurface.ResidualPolynomialRegressions
open Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab
open Navier.Semantics.FreeSurfacePolynomialDenotation
  (forwardRat backwardRat forwardRat_add forwardRat_sub forwardRat_smul forwardRat_C forwardRat_monomial)

namespace Navier.FreeSurface.ResidualPhaseRegressions

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] capacity natValue signedValue coefficient rational stored

def zeroWords : Array Std.I64 8#usize :=
  Array.make 8#usize [0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64] (by rfl)

def oneWords : Array Std.I64 8#usize :=
  Array.make 8#usize [1#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64] (by rfl)

def slopeOnlyPhaseOne : Auxiliary := {
  coefficients := Array.make 2#usize [
    Array.make 2#usize [zeroWords, zeroWords] (by rfl),
    Array.make 2#usize [zeroWords, oneWords] (by rfl)] (by rfl) }

def interceptOnlyPhaseOne : Auxiliary := {
  coefficients := Array.make 2#usize [
    Array.make 2#usize [zeroWords, oneWords] (by rfl),
    Array.make 2#usize [zeroWords, zeroWords] (by rfl)] (by rfl) }

theorem second_phase_slope_words :
    auxiliaryWords slopeOnlyPhaseOne true 0#usize (by decide) = zeroWords ∧
    auxiliaryWords slopeOnlyPhaseOne true 1#usize (by decide) = oneWords := by
  constructor <;> rfl

theorem second_phase_intercept_words :
    auxiliaryWords interceptOnlyPhaseOne false 1#usize (by decide) = oneWords := rfl

private theorem one_words_coefficients (i : Nat) : wordsCoefficient oneWords i = if i = 0 then 1 else 0 := by
  by_cases inside : i < 8
  · interval_cases i <;> norm_num [wordsCoefficient, oneWords, arrayEntry, Array.make]
  · rw [words_coefficient_outside oneWords i (by omega)]
    simp only [if_neg (by omega : i ≠ 0)]

private theorem one_auxiliary_source : ∃ out,
    free_surface.residual.Polynomial.auxiliary oneWords = ok out ∧
    rational out auxiliaryDenominator = Polynomial.C (1 / (2 ^ 48 : ℚ)) := by
  obtain ⟨out, called, _, values⟩ := spec_imp_exists (auxiliary_spec oneWords)
  refine ⟨out, called, ?_⟩
  apply Polynomial.ext
  intro i
  rw [rational_coefficient, values i, one_words_coefficients, Polynomial.coeff_C]
  by_cases at_zero : i = 0
  · subst i
    change (1 : ℚ) / ((2 ^ 48 : Nat) : ℚ) = 1 / (2 ^ 48 : ℚ)
    norm_num
  · simp only [if_neg at_zero, Int.cast_zero, zero_div]

private theorem one_words_polynomial : wordsPolynomial oneWords = Polynomial.C (1 / (2 ^ 48 : ℚ)) := by
  obtain ⟨out, called, value⟩ := one_auxiliary_source
  have raw := auxiliary_rational_spec oneWords
  rw [called, spec_ok] at raw
  exact raw.2.1.symm.trans value

/-- A finite actual auxiliary call preserves a nonzero second real phase. This is not
an assertion that all earlier calls of phase_data succeed for every raw context. -/
theorem nonzero_second_phase_auxiliary_source : ∃ out,
    free_surface.residual.Polynomial.auxiliary
      (auxiliaryWords slopeOnlyPhaseOne true 1#usize (by decide)) = ok out ∧
    rational out auxiliaryDenominator = Polynomial.C (1 / (2 ^ 48 : ℚ)) ∧
    rational out auxiliaryDenominator ≠ 0 := by
  obtain ⟨out, called, value⟩ := one_auxiliary_source
  refine ⟨out, ?_, value, ?_⟩
  · simpa only [second_phase_slope_words.2] using called
  · rw [value]
    norm_num

/-- On actual successful phase assembly, that second-phase slope is not copied from phase zero. -/
theorem phase_one_keeps_nonzero_auxiliary_source (context : Context) (r : Reconstruction)
    (curvature : Stored) (out : Data)
    (actual : free_surface.residual.phase_data context r slopeOnlyPhaseOne curvature 1#usize = ok (.Ok out)) :
    rational out.y1 auxiliaryDenominator = Polynomial.C (1 / (2 ^ 48 : ℚ)) ∧
      rational out.y1 auxiliaryDenominator ≠ 0 := by
  obtain ⟨calls, meaning⟩ := phase_success context r slopeOnlyPhaseOne curvature 1#usize (by decide) out actual
  have value := meaning.y1_value
  rw [second_phase_slope_words.2, one_words_polynomial] at value
  refine ⟨value, ?_⟩
  rw [value]
  norm_num

private theorem array_two_outside {α : Type} (input : Array α 2#usize) :
    Array.index_usize input 2#usize = fail .arrayOutOfBounds := by
  have outside : input.val[(2#usize).val]? = none :=
    List.getElem?_eq_none (by rw [input.property])
  simp only [Array.index_usize, Array.getElem?_Usize_eq, outside]

/-- The valid-phase condition is essential. Invalid private index2 is an outer bounds
failure before the first endpoint, not an ordinary numerical refusal. -/
theorem invalid_phase_two_outer_failure_source (context : Context) (r : Reconstruction)
    (auxiliary : Auxiliary) (curvature : Stored) :
    free_surface.residual.phase_data context r auxiliary curvature 2#usize = fail .arrayOutOfBounds := by
  simp only [free_surface.residual.phase_data,
    free_surface.CellReconstruction.impl.force_start, free_surface.CellReconstruction.impl.force_end,
    free_surface.CellReconstruction.impl.eta_start, free_surface.CellReconstruction.impl.eta_end,
    free_surface.Q44Phase.impl.words, NavierFreeSurfaceSource.free_surface.Q44Phase.impl.words,
    bind_tc_ok, array_two_outside, bind_tc_fail]

/-- g1 is the end-minus-start temporal coefficient. It differs from the end when the
actual initial density is nonzero; no represented-density premise is substituted. -/
theorem temporal_end_is_not_slope_source (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (out : Data) (d : Denominator)
    (actual : free_surface.residual.phase_data context r auxiliary curvature phase = ok (.Ok out))
    (initial_nonzero : rational out.g0 d ≠ 0) :
    ∃ calls : PhaseCalls context r auxiliary curvature phase inside out,
      rational out.g1 d + rational out.g0 d = rational calls.densityEnd d ∧
      rational out.g1 d ≠ rational calls.densityEnd d := by
  obtain ⟨calls⟩ := phase_calls context r auxiliary curvature phase inside out actual
  have value := subtract_rational_success calls.densityEnd out.g0 out.g1 .Density d calls.density1_call
  refine ⟨calls, ?_, ?_⟩
  · rw [value]
    abel
  · intro same
    exact initial_nonzero (sub_eq_self.mp (value.symm.trans same))

/-- This is an actual checked32 scaling refusal at the accepted high register value. -/
theorem rate_capacity_source :
    checkedSigned (free_surface.residual.arithmetic.Signed.scale_word highSigned 32#u64) =
      ok (.Err (.ArithmeticCapacity .Density)) := by
  have too_large : capacity ≤ (signedValue highSigned * 32).natAbs := by
    have factor : signedValue highSigned * 32 = (signedValue highSigned * 2) * 16 := by ring
    rw [factor, Int.natAbs_mul, high_double_capacity]
    norm_num
    omega
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists
    (checked_signed_spec _ _ (signed_scale_word_spec highSigned 32#u64))
  cases reply with
  | Err error =>
    change error = .ArithmeticCapacity .Density ∧ _ at meaning
    rw [meaning.1] at called
    exact called
  | Ok out =>
    change Canonical out ∧ signedValue out = signedValue highSigned * 32 at meaning
    have fits := natValue_bound out.magnitude
    rw [← signedValue_abs out, meaning.2] at fits
    omega

/-- A conditional exact successful prefix propagates that rate refusal before any
target or density call. The prefix is not asserted publicly reachable. -/
theorem rate_capacity_before_target_source (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (native0 native1 : Signed)
    (first : free_surface.residual.Context.endpoint context (forceWord r false phase inside)
      (etaWord r false phase inside) false = ok (.Ok native0))
    (last : free_surface.residual.Context.endpoint context (forceWord r true phase inside)
      (etaWord r true phase inside) false = ok (.Ok native1))
    (difference : checkedSigned (free_surface.residual.arithmetic.Signed.subtract native1 native0) = ok (.Ok highSigned)) :
    free_surface.residual.phase_data context r auxiliary curvature phase = ok (.Err (.ArithmeticCapacity .Density)) := by
  apply (refusal_path_iff context r auxiliary curvature phase inside _).mpr
  exact Or.inr ⟨native0, first, Or.inr ⟨native1, last,
    Or.inr ⟨highSigned, difference, Or.inl rate_capacity_source⟩⟩⟩

private theorem forwardRat_constants (a b : ℚ) :
    forwardRat (Polynomial.C a * Polynomial.C b) = Polynomial.monomial 1 (a * b) := by
  rw [← map_mul, forwardRat_C]

private theorem constant_curvature_top (q c : ℚ) :
    (curvatureRat q (Polynomial.C c)).coeff 4 = c * q ^ 2 / 24 := by
  norm_num [curvatureRat, backwardRat, forwardRat_add, forwardRat_sub, forwardRat_smul,
    forwardRat_C, forwardRat_monomial, forwardRat_constants, Polynomial.coeff_monomial]
  ring

private theorem constant_curvature_nonzero (q c : ℚ) (nonzero : c ≠ 0) :
    curvatureRat q (Polynomial.C c) ≠ 0 := by
  intro vanished
  by_cases zero : q = 0
  · subst q
    have coefficient := congrArg (fun p : Polynomial ℚ => p.coeff 0) vanished
    have : c = 0 := by simpa [curvatureRat] using coefficient
    exact nonzero this
  · have coefficient := congrArg (fun p : Polynomial ℚ => p.coeff 4) vanished
    rw [constant_curvature_top, Polynomial.coeff_zero] at coefficient
    exact (div_ne_zero (mul_ne_zero nonzero (pow_ne_zero 2 zero)) (by norm_num : (24 : ℚ) ≠ 0)) coefficient

def RestWords (r : Reconstruction) (phase : Std.Usize) (inside : phase.val < 2) : Prop :=
  forceWord r false phase inside = 0#u64 ∧ forceWord r true phase inside = 0#u64 ∧
    etaWord r false phase inside = 0#u64 ∧ etaWord r true phase inside = 0#u64

private theorem rest_density (r : Reconstruction) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
    (phase : Std.Usize) (inside : phase.val < 2) (rest : RestWords r phase inside) :
    densityRat r k false ⟨phase.val, inside⟩ = 0 := by
  have f0 : phaseWord r.force_start ⟨phase.val, inside⟩ = 0 := by
    change ((wordValue (forceWord r false phase inside) : Int) : ℚ) / 2 ^ 44 = 0
    rw [rest.1]
    norm_num [wordValue]
  have f1 : phaseWord r.force_end ⟨phase.val, inside⟩ = 0 := by
    change ((wordValue (forceWord r true phase inside) : Int) : ℚ) / 2 ^ 44 = 0
    rw [rest.2.1]
    norm_num [wordValue]
  have e0 : phaseWord r.eta_start ⟨phase.val, inside⟩ = 0 := by
    change ((wordValue (etaWord r false phase inside) : Int) : ℚ) / 2 ^ 44 = 0
    rw [rest.2.2.1]
    norm_num [wordValue]
  have e1 : phaseWord r.eta_end ⟨phase.val, inside⟩ = 0 := by
    change ((wordValue (etaWord r true phase inside) : Int) : ℚ) / 2 ^ 44 = 0
    rw [rest.2.2.2]
    norm_num [wordValue]
  simp only [densityRat, nativeRate, nativeEndpoint, targetEndpoint, forceEndpoint, etaEndpoint,
    Bool.false_eq_true, ↓reduceIte, f0, f1, e0, e1, mul_zero, sub_self, zero_smul]

/-- If the actual physical phase call succeeds, a nonzero constant auxiliary at rest
has a nonzero retained defect. No numeric-success or admitted-fixture reachability is asserted. -/
theorem poor_auxiliary_retains_defect_source (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : Context) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
    (same_mode : waveSquareRat k = (m.val : ℚ)) (positive : 0 < m.val) (curvature : Stored) (out : Data)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context))
    (actual_curvature : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (actual : free_surface.residual.phase_data context receipt.reconstruction interceptOnlyPhaseOne curvature 1#usize = ok (.Ok out))
    (rest : RestWords receipt.reconstruction 1#usize (by decide)) :
    let meaning := Navier.FreeSurface.ResidualContext.context_new_meaning receipt m context constructed
    rational out.d0 (Navier.FreeSurface.ResidualDensity.sourceDensityDenominator meaning positive) ≠ 0 := by
  obtain ⟨calls, facts⟩ := phase_source_success receipt m context k same_mode positive
    interceptOnlyPhaseOne curvature 1#usize (by decide) out constructed actual_curvature actual
  let meaning := Navier.FreeSurface.ResidualContext.context_new_meaning receipt m context constructed
  let d := Navier.FreeSurface.ResidualDensity.sourceDensityDenominator meaning positive
  have y0 := facts.y0_value
  rw [second_phase_intercept_words, one_words_polynomial] at y0
  have curvature_nonzero := constant_curvature_nonzero (depthSquareRat receipt.reconstruction k)
    (1 / (2 ^ 48 : ℚ)) (by norm_num)
  have alpha_nonzero : alphaRat receipt.reconstruction k ≠ 0 := by
    rw [← Navier.FreeSurface.ResidualDensity.alpha_rational meaning positive k same_mode]
    apply div_ne_zero
    · exact_mod_cast Nat.ne_of_gt (Navier.FreeSurface.ResidualDensity.alpha_numerator_positive meaning)
    · exact_mod_cast Nat.ne_of_gt (Navier.FreeSurface.ResidualDensity.alpha_denominator_positive meaning positive)
  have ay_nonzero : rational out.ay0 d ≠ 0 := by
    rw [facts.ay0_value, y0]
    exact smul_ne_zero alpha_nonzero curvature_nonzero
  change rational out.d0 d ≠ 0
  rw [facts.d0_value, facts.density0_value, rest_density receipt.reconstruction k 1#usize (by decide) rest]
  simpa only [zero_sub, neg_ne_zero] using ay_nonzero

end
end Navier.FreeSurface.ResidualPhaseRegressions
