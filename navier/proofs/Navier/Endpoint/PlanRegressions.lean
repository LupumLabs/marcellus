import Navier.Endpoint.Admission
import Navier.Endpoint.PreparedPlan
import Mathlib.Tactic.NormNum.NatSqrt

namespace Navier.Endpoint.Uniformization.PlanRegressions

open Aeneas Aeneas.Std Navier.SourceProofs

theorem tail_denominator_boundary (degree : TailDegree ⟨2, by norm_num⟩) : 0 < degree.val := by
  have positive := degree.property
  norm_num at positive
  exact_mod_cast positive

theorem zero_tail : (TailDegree.fraction (theta := ⟨0, le_rfl⟩) ⟨0, by norm_num⟩) = 0 := by
  norm_num [TailDegree.fraction, TailDegree.majorant, TailDegree.ratio, weightSum, weight]

theorem first_tail : (TailDegree.fraction (theta := ⟨1, by norm_num⟩) ⟨1, by norm_num⟩) = 3 / 11 := by
  norm_num [TailDegree.fraction, TailDegree.majorant, TailDegree.ratio, weightSum, weight,
    Finset.sum_range_succ]

private def zero : NonnegativeWord := ⟨0#u64, Word.signed_zeros_admitted.1⟩
private def unit : NonnegativeWord :=
  ⟨4607182418800017408#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩
private def half : NonnegativeWord :=
  ⟨4602678819172646912#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

private theorem zero_decode : decode zero.val = 0 :=
  (decode_zero_iff _).mpr Word.signed_zeros_admitted.2.2.1

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem unit_decode : decode unit.val = 1 := by
  norm_num [decode, unit, Word.magnitude, Word.exponent, Word.fraction]

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem half_decode : decode half.val = 1 / 2 := by
  norm_num [decode, half, Word.magnitude, Word.exponent, Word.fraction]

private abbrev ring : Ring := ⟨3, le_rfl, by decide, unit, zero⟩

private def source : Field ring where
  input := ⟨[⟨unit.val⟩, ⟨zero.val⟩, ⟨zero.val⟩], by scalar_tac⟩
  shape := rfl
  admitted i := by
    fin_cases i
    · exact unit.property
    · exact zero.property
    · exact zero.property

private def candidate : Field ring where
  input := ⟨[⟨half.val⟩, ⟨half.val⟩, ⟨zero.val⟩], by scalar_tac⟩
  shape := rfl
  admitted i := by
    fin_cases i
    · exact half.property
    · exact half.property
    · exact zero.property

private def interval : Interval.AdmittedInterval :=
  ⟨⟨⟨unit.val⟩, ⟨unit.val⟩⟩, by
    constructor
    · norm_num [Interval.Finite, unit, Word.exponent]
    · norm_num [Interval.PositiveFinite, unit]⟩

private abbrev request : Request := ⟨ring, source, candidate, interval⟩

private theorem source_values : source.rational = ![1, 0, 0] := by
  funext i
  fin_cases i
  · exact unit_decode
  · exact zero_decode
  · exact zero_decode

private theorem candidate_values : candidate.rational = ![1 / 2, 1 / 2, 0] := by
  funext i
  fin_cases i
  · exact half_decode
  · exact half_decode
  · exact zero_decode

private theorem source_mass : request.source.mass = 1 := by
  change (∑ i : Fin 3, source.rational i) = 1
  rw [source_values]
  norm_num [Fin.sum_univ_succ]

private theorem outgoing : request.ring.outgoing = 1 := by
  change decode unit.val + decode zero.val = 1
  rw [unit_decode, zero_decode]
  norm_num

private theorem stiffness : (requestStiffness request).val = 1 := by
  change decode unit.val * request.ring.outgoing = 1
  rw [unit_decode, outgoing]
  norm_num

private abbrev plan : Plan request where
  active := by rw [outgoing]; norm_num
  scale := 1
  scale_positive := by norm_num
  normalized := source_mass.le
  grid := ⟨4⟩
  resolved := by rw [stiffness]; norm_num [Grid.scale, Grid.size]
  tail := .geometric ⟨1, by rw [stiffness]; norm_num⟩

theorem lower_values : plan.lower = ![1 / 2, 1 / 2, 0] := by
  have normalized : plan.source = ![1, 0, 0] := by
    change (fun i => source.rational i / 1) = _
    simp [source_values]
  have theta : requestStiffness request = ⟨1, by norm_num⟩ := Subtype.ext stiffness
  have right : plan.kernel.right = 1 := by
    change decode unit.val / request.ring.outgoing = 1
    rw [unit_decode, outgoing]
    norm_num
  have left : plan.kernel.left = 0 := by
    change decode zero.val / request.ring.outgoing = 0
    rw [zero_decode]
    norm_num
  change (fun i : Fin 3 => (1 : ℚ) * (Grid.run ⟨4⟩ plan.kernel (requestStiffness request)
    plan.source plan.source_nonnegative 1).vectors.center i) = _
  simp only [Grid.run, LowerState.next, LowerState.initial, WeightBounds.next,
    WeightBounds.initial, WeightBounds.upperValue, WeightBounds.lowerValue,
    Grid.step, Grid.down, Grid.scale, Grid.size, weightUpdate, lowerClamp,
    normalized, theta, right, left]
  have shifted (i : Fin 3) : (![1, 0, 0] : Fin 3 → ℚ) ((finRotate 3).symm i) =
      (![0, 1, 0] : Fin 3 → ℚ) i := by
    fin_cases i <;> norm_num <;> decide
  simp only [shifted]
  funext i
  fin_cases i <;> norm_num

theorem complete_radius : plan.upper = 217 / 176 := by
  have distance : plan.candidateDistance = 0 := by
    change (∑ i : Fin 3, |candidate.rational i - plan.lower i|) = 0
    rw [candidate_values, lower_values]
    simp
  have theta : requestStiffness request = ⟨1, by norm_num⟩ := Subtype.ext stiffness
  have fraction : plan.tail.fraction = 3 / 11 := by
    change (TailDegree.fraction (theta := requestStiffness request) ⟨1, _⟩) = _
    simp only [TailDegree.fraction, TailDegree.majorant, TailDegree.ratio, theta]
    norm_num [weightSum, weight, Finset.sum_range_succ]
  have arithmetic : plan.arithmeticRadius = 11 / 16 := by
    change (1 : ℚ) * (radiusCoefficient 3 (requestStiffness request) 1 : ℚ) / 16 = _
    rw [theta]
    norm_num [radiusCoefficient, widthSum, widthScale, Finset.sum_range_succ]
  rw [Plan.upper, distance, arithmetic, Plan.tailRadius, source_mass, fraction]
  norm_num

theorem endpoint_accepted : request.Acceptable ⟨2, 0, by norm_num, le_rfl⟩ := by
  apply plan.accepts
  rw [complete_radius]
  norm_num [Policy.threshold]

private def admissionInput : AdmissionInput request where
  active := by rw [outgoing]; norm_num
  scale := 1
  scale_positive := by norm_num
  normalized := source_mass.le
  allowance := 1 / 8
  allowance_positive := by norm_num

theorem profile_cap : capDegree ⟨2048, by norm_num⟩ ⟨44, by decide⟩ = 2517 := by
  norm_num [capDegree, ceilRoot]

theorem fractional_cap : capDegree ⟨17 / 4, by norm_num⟩ ⟨2, by decide⟩ = 12 := by
  have ceiling : ⌈(17 / 4 : ℚ)⌉₊ = 5 := by
    apply (Nat.ceil_eq_iff (by omega : (5 : Nat) ≠ 0)).mpr
    norm_num
  norm_num [capDegree, ceilRoot, ceiling]

theorem early_cap_rejected : ¬ capDegree ⟨1, by norm_num⟩ ⟨4, by decide⟩ ≤ 7 := by
  norm_num [capDegree, ceilRoot]

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem least_precision :
    (match admissionInput.admit ⟨{12, 10, 8}, 8⟩ with
    | .admitted tail _ precision => tail.bits.val == 4 && tail.degree == 8 && precision.bits == 10
    | _ => false) = true := by decide +kernel

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem degree_limit :
    (match admissionInput.admit ⟨{4, 8, 10}, 7⟩ with
    | .degreeCap tail _ => tail.bits.val == 4 && tail.degree == 8
    | _ => false) = true := by decide +kernel

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem missing_precision :
    (match admissionInput.admit ⟨{4, 8}, 8⟩ with
    | .noPrecision _ _ _ => true
    | _ => false) = true := by decide +kernel

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem missing_tail :
    (match admissionInput.admit ⟨{3}, 8⟩ with
    | .noTail _ => true
    | _ => false) = true := by decide +kernel

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem empty_policy :
    (match admissionInput.admit ⟨∅, 8⟩ with
    | .noTail _ => true
    | _ => false) = true := by decide +kernel

theorem integer_lower_units : (fun i => (plan.integerRun.center i).val) = ![8, 8, 0] := by
  have center : plan.integerRun.centerValue = ![1 / 2, 1 / 2, 0] := by
    have lower := plan.integerLower_eq.trans lower_values
    change (fun i => (1 : ℚ) * plan.integerRun.centerValue i) = _ at lower
    simpa only [one_mul] using lower
  funext i
  have value := congrFun center i
  change ((plan.integerRun.center i).val : ℚ) / 16 = _ at value
  have units := (div_eq_iff (by norm_num : (16 : ℚ) ≠ 0)).mp value
  fin_cases i <;> norm_num at units ⊢ <;> exact_mod_cast units

theorem integer_complete_radius : plan.integerUpper = 217 / 176 := by
  rw [plan.integerUpper_eq, complete_radius]

private def scale : ScaleEncoding plan.scale :=
  ⟨⟨7, by decide⟩, ⟨7, by decide⟩, by norm_num⟩

private def prepared : PreparedPlan plan := plan.prepare scale

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem word_stiffness_unreduced :
    prepared.stiffness.numerator = 2 ^ 2148 ∧ prepared.stiffness.denominator.val = 2 ^ 2148 := by
  decide +kernel

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem prepared_source_units : (fun i => (prepared.source i).val) = ![16, 0, 0] := by
  funext i
  fin_cases i <;> decide +kernel

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem prepared_center_units : (fun i => ((prepared.run 1).center i).val) = ![8, 8, 0] := by
  funext i
  fin_cases i <;> decide +kernel

theorem prepared_complete_radius : prepared.upper = 217 / 176 := by
  rw [prepared.upper_eq, complete_radius]

theorem prepared_step_capacity : ScalarStepCapacity prepared.scalarCapacity ⟨0, by decide⟩ :=
  prepared.step_fits _

theorem canonical_step_capacity :
    ScalarStepCapacity (ScalarCapacity.canonical plan plan.stiffnessEncoding) ⟨0, by decide⟩ :=
  (ScalarCapacity.canonical plan plan.stiffnessEncoding).step_fits _

private abbrev mixedRing : Ring := ⟨3, le_rfl, by decide, unit, half⟩
private def mixedSource : Field mixedRing := ⟨source.input, source.shape, source.admitted⟩
private def mixedCandidate : Field mixedRing := ⟨candidate.input, candidate.shape, candidate.admitted⟩
private abbrev mixedRequest : Request := ⟨mixedRing, mixedSource, mixedCandidate, interval⟩

private theorem mixedOutgoing : mixedRequest.ring.outgoing = 3 / 2 := by
  change decode unit.val + decode half.val = _
  rw [unit_decode, half_decode]
  norm_num

private theorem mixedStiffness : (requestStiffness mixedRequest).val = 3 / 2 := by
  change decode unit.val * mixedRequest.ring.outgoing = _
  rw [unit_decode, mixedOutgoing, one_mul]

private abbrev mixedPlan : Plan mixedRequest where
  active := by rw [mixedOutgoing]; norm_num
  scale := 3 / 2
  scale_positive := by norm_num
  normalized := by
    have mass : mixedRequest.source.mass = 1 := source_mass
    rw [mass]
    norm_num
  grid := ⟨4⟩
  resolved := by rw [mixedStiffness]; norm_num [Grid.scale, Grid.size]
  tail := .geometric ⟨1, by rw [mixedStiffness]; norm_num⟩

private def mixedScale : ScaleEncoding mixedPlan.scale :=
  ⟨⟨3, by decide⟩, ⟨2, by decide⟩, by norm_num⟩

private def mixedPrepared : PreparedPlan mixedPlan := mixedPlan.prepare mixedScale

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem mixed_preparation :
    mixedPrepared.mix.first = 10 ∧ mixedPrepared.mix.second = 5 ∧
    mixedPrepared.stiffness.numerator = 3 * 2 ^ 2147 ∧
    mixedPrepared.stiffness.denominator.val = 2 ^ 2148 ∧
    (mixedPrepared.source 0).val = 10 := by decide +kernel

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem mixed_center_units : (fun i => ((mixedPrepared.run 1).center i).val) = ![3, 3, 1] := by
  funext i
  fin_cases i <;> decide +kernel

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 16384 in
theorem mixed_complete_radius : mixedPrepared.upper = 763 / 304 := by decide +kernel

theorem mixed_preparation_capacity : PreparationCapacity mixedPlan mixedScale 2 :=
  mixedPlan.preparationCapacity mixedScale ⟨by decide, by decide⟩

end Navier.Endpoint.Uniformization.PlanRegressions

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.tail_denominator_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.tail_denominator_boundary

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.zero_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.zero_tail

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.first_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.first_tail

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.lower_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.lower_values

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.complete_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.complete_radius

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.endpoint_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.endpoint_accepted

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.profile_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.profile_cap

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.fractional_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.fractional_cap

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.early_cap_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.early_cap_rejected

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.least_precision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.least_precision

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.degree_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.degree_limit

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.missing_precision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.missing_precision

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.missing_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.missing_tail

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.empty_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.empty_policy

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.integer_lower_units' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.integer_lower_units

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.integer_complete_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.integer_complete_radius

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.word_stiffness_unreduced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.word_stiffness_unreduced

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.prepared_source_units' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.prepared_source_units

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.prepared_center_units' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.prepared_center_units

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.prepared_complete_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.prepared_complete_radius

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.prepared_step_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.prepared_step_capacity

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.canonical_step_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.canonical_step_capacity

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.mixed_preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.mixed_preparation

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.mixed_center_units' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.mixed_center_units

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.mixed_complete_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.mixed_complete_radius

/-- info: 'Navier.Endpoint.Uniformization.PlanRegressions.mixed_preparation_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PlanRegressions.mixed_preparation_capacity
