import Navier.Endpoint.Source
import Navier.Endpoint.Trace

namespace Navier.Endpoint.Regressions

open Aeneas Aeneas.Std Navier.SourceProofs

private def zero : NonnegativeWord := ⟨0#u64, Word.signed_zeros_admitted.1⟩
private def negativeZero : NonnegativeWord :=
  ⟨9223372036854775808#u64, Word.signed_zeros_admitted.2.1⟩
private def unit : NonnegativeWord :=
  ⟨4607182418800017408#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem unit_decode : decode unit.val = 1 := by
  norm_num [decode, unit, Word.magnitude, Word.exponent, Word.fraction]

theorem signed_zero_decode : decode zero.val = decode negativeZero.val := by
  change decode 0#u64 = decode 9223372036854775808#u64
  rw [(decode_zero_iff _).mpr Word.signed_zeros_admitted.2.2.1,
    (decode_zero_iff _).mpr Word.signed_zeros_admitted.2.2.2]

private def ring : Ring := ⟨3, le_rfl, by decide, zero, negativeZero⟩

private def source : Field ring where
  input := ⟨[⟨unit.val⟩, ⟨zero.val⟩, ⟨zero.val⟩], by scalar_tac⟩
  shape := rfl
  admitted i := by
    fin_cases i
    · exact unit.property
    · exact zero.property
    · exact zero.property

private def candidate : Field ring where
  input := ⟨[⟨zero.val⟩, ⟨unit.val⟩, ⟨negativeZero.val⟩], by scalar_tac⟩
  shape := rfl
  admitted i := by
    fin_cases i
    · exact zero.property
    · exact unit.property
    · exact negativeZero.property

private def interval : Interval.AdmittedInterval :=
  ⟨⟨⟨unit.val⟩, ⟨unit.val⟩⟩, by
    constructor
    · norm_num [Interval.Finite, unit, Word.exponent]
    · norm_num [Interval.PositiveFinite, unit]⟩

private def request : Request := ⟨ring, source, candidate, interval⟩

private theorem source_values : source.rational = ![1, 0, 0] := by
  funext i
  fin_cases i
  · exact unit_decode
  · exact (decode_zero_iff _).mpr Word.signed_zeros_admitted.2.2.1
  · exact (decode_zero_iff _).mpr Word.signed_zeros_admitted.2.2.1

private theorem candidate_values : candidate.rational = ![0, 1, 0] := by
  funext i
  fin_cases i
  · exact (decode_zero_iff _).mpr Word.signed_zeros_admitted.2.2.1
  · exact unit_decode
  · exact (decode_zero_iff _).mpr Word.signed_zeros_admitted.2.2.2

theorem shifted_mass : request.candidate.mass = request.source.mass := by
  change (∑ i, candidate.rational i) = ∑ i, source.rational i
  rw [candidate_values, source_values]
  change (∑ i : Fin 3, (![0, 1, 0] : Fin 3 → ℚ) i) = ∑ i : Fin 3, ![1, 0, 0] i
  norm_num [Fin.sum_univ_succ]

theorem mass_equality_does_not_identify_endpoint :
    request.candidate.mass = request.source.mass ∧
      request.candidate.real ≠ request.ring.endpoint (request.duration : ℝ) request.source.real := by
  refine ⟨shifted_mass, ?_⟩
  rw [request.ring.endpoint_zero_rates _ _ Word.signed_zeros_admitted.2.2.1
    Word.signed_zeros_admitted.2.2.2]
  intro same
  have cell := congrFun same (0 : Fin 3)
  change (candidate.rational (0 : Fin 3) : ℝ) = (source.rational (0 : Fin 3) : ℝ) at cell
  rw [candidate_values, source_values] at cell
  norm_num at cell

theorem later_exact_step_does_not_reset_error (first second : ℝ) :
    distance candidate.real (ring.endpoint second candidate.real) = 0 ∧
      distance candidate.real (ring.endpoint second (ring.endpoint first source.real)) = 2 := by
  have stationary (duration : ℝ) (q : State ring) : ring.endpoint duration q = q :=
    ring.endpoint_zero_rates duration q Word.signed_zeros_admitted.2.2.1
      Word.signed_zeros_admitted.2.2.2
  rw [stationary, stationary, stationary]
  constructor
  · simp [distance]
  · change (∑ i : Fin 3, |(candidate.rational i : ℝ) - (source.rational i : ℝ)|) = 2
    rw [candidate_values, source_values]
    norm_num [Fin.sum_univ_succ]

end Navier.Endpoint.Regressions

/-- info: 'Navier.Endpoint.Regressions.unit_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Regressions.unit_decode

/-- info: 'Navier.Endpoint.Regressions.signed_zero_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Regressions.signed_zero_decode

/-- info: 'Navier.Endpoint.Regressions.shifted_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Regressions.shifted_mass

/-- info: 'Navier.Endpoint.Regressions.mass_equality_does_not_identify_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Regressions.mass_equality_does_not_identify_endpoint

/-- info: 'Navier.Endpoint.Regressions.later_exact_step_does_not_reset_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Regressions.later_exact_step_does_not_reset_error
