import Navier.Endpoint.AffineGuard
import Navier.Semantics.AffineTail
import Mathlib.Tactic.FinCases

/-! An exact stored-rate trajectory has safe endpoint observations and an interior crossing. -/

namespace Navier.Endpoint.AffineGuardCrossingRegressions

open Aeneas Aeneas.Std Navier.SourceProofs Navier.Semantics
open HybridModel FieldSampling Finset
open scoped NNReal

noncomputable section

private def unit : NonnegativeWord :=
  ⟨4607182418800017408#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩
private def zero : NonnegativeWord :=
  ⟨0#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem unit_decode : decode unit.val = 1 := by
  norm_num [decode, unit, Word.magnitude, Word.exponent, Word.fraction]
private theorem zero_decode : decode zero.val = 0 := by
  norm_num [decode, zero, Word.magnitude, Word.exponent, Word.fraction]

private abbrev ring : Ring := ⟨3, le_rfl, by decide, unit, zero⟩
private def source : State ring := ![1, 0, 0]
private def first : State ring := ![-1, 1, 0]
private def second : State ring := ![1, -2, 1]
private def third : State ring := ![0, 3, -3]
private def fourth : State ring := ![-3, -3, 6]
private def coefficients : State ring := ![0, 1, -16]
private def transport : Coefficients := ⟨1, 0, 0⟩

private theorem vector_last (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private theorem action (field : State ring) :
    ring.generator field = ![field 2 - field 0, field 0 - field 1, field 1 - field 2] := by
  ext i
  fin_cases i <;>
    norm_num [Ring.generator_apply, Ring.outgoing, ring, unit_decode, zero_decode,
      finRotate_symm_apply] <;> rfl

private theorem source_generator : ring.generator source = first := by
  rw [action]
  ext i
  fin_cases i <;> norm_num [source, first, vector_last]

private theorem first_generator : ring.generator first = second := by
  rw [action]
  ext i
  fin_cases i <;> norm_num [first, second, vector_last]

private theorem second_generator : ring.generator second = third := by
  rw [action]
  ext i
  fin_cases i <;> norm_num [second, third, vector_last]

private theorem third_generator : ring.generator third = fourth := by
  rw [action]
  ext i
  fin_cases i <;> norm_num [third, fourth, vector_last]

private theorem generator_eq : generator 3 transport = ring.generator := by
  ext field i
  rw [generator_apply, Ring.generator_apply]
  norm_num [Ring.outgoing, transport, ring, unit_decode, zero_decode]

private def flow : AffineField 3 where
  transport := transport
  initial := source
  constant := 0
  slope := 0

private theorem flow_first : flow.initialDerivative = first := by
  simpa [AffineField.initialDerivative, flow, generator_eq] using source_generator

private theorem flow_second : flow.initialSecond = second := by
  change generator 3 transport flow.initialDerivative + 0 = second
  rw [flow_first, generator_eq, first_generator, add_zero]

private theorem flow_value (time : ℝ) : flow.value time = ring.endpoint time source := by
  have continuous : Continuous (fun t => evolve transport t source) :=
    continuous_iff_continuousAt.mpr fun t =>
      (AffineField.evolve_derivative transport source t).continuousAt
  have commutes : AffineField.primitive transport (generator 3 transport source) time =
      generator 3 transport (AffineField.primitive transport source time) := by
    symm
    rw [AffineField.primitive, ← (generator 3 transport).intervalIntegral_comp_comm
      (continuous.intervalIntegrable 0 time)]
    simp_rw [evolve_generator]
    rfl
  have primitive := AffineField.generator_primitive transport source time
  rw [AffineField.value]
  simp only [flow, AffineField.initialDerivative, add_zero]
  have zeroPrimitive : AffineField.secondPrimitive (cells := 3) transport 0 time = 0 := by
    simp [AffineField.secondPrimitive, AffineField.primitive, evolve]
  rw [zeroPrimitive, add_zero, commutes, primitive]
  have exactFlow : evolve transport time source = ring.endpoint time source := by
    rw [evolve, generator_eq]
    rfl
  rw [exactFlow]
  abel

private theorem flow_polynomial (time : ℝ) : flow.endpoint 3 time =
    source + time • first + (time ^ 2 / 2) • second +
      (time ^ 3 / 6) • third + (time ^ 4 / 24) • fourth := by
  have powerZero : (generator 3 transport ^ 0) second = second := by simp
  have powerOne : (generator 3 transport ^ 1) second = third := by
    rw [pow_one, generator_eq, second_generator]
  have powerTwo : (generator 3 transport ^ 2) second = fourth := by
    rw [pow_two, mul_apply_eq_comp, generator_eq, second_generator, third_generator]
  rw [AffineField.endpoint_succ, AffineField.endpoint_succ, AffineField.endpoint_succ]
  simp only [AffineField.endpoint, flow_first, flow_second,
    show flow.initial = source from rfl, show flow.transport = transport from rfl,
    sum_range_zero, add_zero, powerZero, powerOne, powerTwo]
  ext i
  fin_cases i <;> norm_num [source, first, second, third, fourth, vector_last,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecHead, Matrix.vecTail]

private theorem projection (field : State ring) :
    affineObservation coefficients field = field 1 - 16 * field 2 := by
  norm_num [affineObservation, coefficients, Fin.sum_univ_succ]
  ring

private def observation (time : ℝ) : ℝ := affineObservation coefficients (ring.endpoint time source)
private def polynomial (time : ℝ) : ℝ := time - 9 * time ^ 2 + 17 * time ^ 3 / 2 - 33 * time ^ 4 / 8

private theorem projected_polynomial (time : ℝ) :
    affineObservation coefficients (flow.endpoint 3 time) = polynomial time := by
  rw [projection, flow_polynomial]
  norm_num [polynomial, source, first, second, third, fourth, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, vector_last, Matrix.vecHead, Matrix.vecTail]
  ring

private theorem projected_remainder {time : ℝ} (nonnegative : 0 ≤ time) :
    |observation time - polynomial time| ≤ 17 * (32 * time ^ 5 / 120) := by
  have remainder := flow.endpoint_error_from_amount 3 nonnegative
  rw [flow_second] at remainder
  have vectorBound : ‖flow.value time - flow.endpoint 3 time‖ ≤ 32 * time ^ 5 / 120 := by
    convert remainder using 1
    norm_num [AmountComparison.amount, second, Fin.sum_univ_succ,
      AffineField.generatorBound, flow, transport]
  have cellOne : |flow.value time 1 - flow.endpoint 3 time 1| ≤ 32 * time ^ 5 / 120 := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (flow.value time - flow.endpoint 3 time) (1 : Fin 3)).trans vectorBound
  have cellTwo : |flow.value time 2 - flow.endpoint 3 time 2| ≤ 32 * time ^ 5 / 120 := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (flow.value time - flow.endpoint 3 time) (2 : Fin 3)).trans vectorBound
  have split : observation time - polynomial time =
      (flow.value time 1 - flow.endpoint 3 time 1) -
        16 * (flow.value time 2 - flow.endpoint 3 time 2) := by
    rw [observation, ← flow_value, ← projected_polynomial, projection, projection]
    ring
  rw [split]
  have triangle := abs_sub (flow.value time 1 - flow.endpoint 3 time 1)
    (16 * (flow.value time 2 - flow.endpoint 3 time 2))
  rw [abs_mul] at triangle
  norm_num at triangle
  linarith

theorem safe_endpoints_with_interior_crossing :
    observation 0 < 1 / 64 ∧ observation (1 / 8) < 1 / 64 ∧
      (1 / 64 : ℝ) < observation (1 / 16) := by
  have atEnd := projected_remainder (time := 1 / 8) (by norm_num)
  have atInterior := projected_remainder (time := 1 / 16) (by norm_num)
  have ends := abs_le.mp atEnd
  have interior := abs_le.mp atInterior
  norm_num [polynomial] at ends interior
  refine ⟨?_, by linarith [ends.2], by linarith [interior.1]⟩
  norm_num [observation, ring.endpoint_zero, projection, source, vector_last]

theorem crossing_blocks_strict_separation (slope : State ring) :
    ¬max (affineObservation coefficients source)
      (affineObservation coefficients (AffineTransport.path source slope (1 / 8))) +
      16 * ring.affineRadius source slope 0 (1 / 8) < 1 / 64 := by
  intro separated
  have cap : ∀ i, |coefficients i| ≤ (16 : ℝ≥0) := by
    intro i
    fin_cases i <;> norm_num [coefficients]
  have initial : distance source source ≤ (0 : ℝ≥0) := by simp [distance]
  have falseBound := ring.affine_observation_below source slope source coefficients 0 16
    (by norm_num) initial cap separated (1 / 16) ⟨by norm_num, by norm_num⟩
  exact (not_lt_of_ge safe_endpoints_with_interior_crossing.2.2.le) falseBound

theorem removing_residual_would_accept_the_constant_path :
    max (affineObservation coefficients source)
      (affineObservation coefficients (AffineTransport.path source 0 (1 / 8))) < 1 / 64 ∧
    ¬max (affineObservation coefficients source)
      (affineObservation coefficients (AffineTransport.path source 0 (1 / 8))) +
      16 * ring.affineRadius source 0 0 (1 / 8) < 1 / 64 := by
  refine ⟨?_, crossing_blocks_strict_separation 0⟩
  norm_num [projection, source, AffineTransport.path, vector_last]

end
end Navier.Endpoint.AffineGuardCrossingRegressions

/-- info: 'Navier.Endpoint.AffineGuardCrossingRegressions.safe_endpoints_with_interior_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardCrossingRegressions.safe_endpoints_with_interior_crossing

/-- info: 'Navier.Endpoint.AffineGuardCrossingRegressions.crossing_blocks_strict_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardCrossingRegressions.crossing_blocks_strict_separation

/-- info: 'Navier.Endpoint.AffineGuardCrossingRegressions.removing_residual_would_accept_the_constant_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardCrossingRegressions.removing_residual_would_accept_the_constant_path
