import Navier.Endpoint.GuardedEpisode
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FinCases

/-! Concrete amount-policy counterexamples and inherited-candidate regressions. -/

namespace Navier.Endpoint.GuardedEpisodeRegressions

set_option autoImplicit false

open Aeneas Aeneas.Std Navier.SourceProofs Set Filter
open GuardedEpisode
open scoped NNReal Topology

noncomputable section

private def zero : NonnegativeWord :=
  ⟨0#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

private def unit : NonnegativeWord :=
  ⟨4607182418800017408#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

private theorem zero_decode : decode zero.val = 0 := by
  norm_num [decode, zero, Word.magnitude, Word.exponent, Word.fraction]

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem unit_decode : decode unit.val = 1 := by
  norm_num [decode, unit, Word.magnitude, Word.exponent, Word.fraction]

private abbrev zeroRing : Ring := ⟨3, le_rfl, by decide, zero, zero⟩
private abbrev unitRing : Ring := ⟨3, le_rfl, by decide, unit, zero⟩
private def circle : Spatial.Domain := ⟨1, by norm_num⟩
private def cut (values : State zeroRing) : Hybrid.Cut zeroRing circle := .released values
private def contactField : State zeroRing := ![0, 1, 0]
private def uncertain : State zeroRing := ![0, 1 / 4, 0]
private def first : State unitRing := ![1, 0, 0]

private def safePolicy : GuardedEpisode.Policy zeroRing := ⟨[⟨1, 1 / 8⟩], by simp⟩
private def prefixPolicy : GuardedEpisode.Policy zeroRing := ⟨[⟨0, 1⟩], by simp⟩
private def fullPolicy : GuardedEpisode.Policy zeroRing := ⟨[⟨0, 1⟩, ⟨1, 1⟩], by simp⟩

private theorem zero_endpoint (duration : ℝ) (values : State zeroRing) :
    zeroRing.endpoint duration values = values := by
  apply zeroRing.endpoint_zero_rates <;>
    norm_num [zeroRing, zero, Word.magnitude, Word.exponent, Word.fraction]

private theorem zero_charge (duration : ℝ) : zeroRing.polygonCharge 0 0 duration = 0 := by
  simp [Ring.polygonCharge, Ring.polygonResidual_first, Ring.polygonResidual_last,
    zeroRing.generator_zero_rates (by norm_num [zero, Word.magnitude, Word.exponent, Word.fraction])
      (by norm_num [zero, Word.magnitude, Word.exponent, Word.fraction]),
    Navier.Semantics.AmountComparison.amount]

private def zeroChain : PolygonChain zeroRing 0 0 :=
  .cons 1 (by norm_num) (.nil 0)

private def zeroFamily : SourceFamily (cut 0) (.released 0) where
  members := {cut 0}
  nonempty := ⟨cut 0, by simp⟩
  related := by
    intro reference member
    obtain rfl := Set.mem_singleton_iff.mp member
    simp [cut, Hybrid.Related, distance]

private def zeroEvidence : IntervalEvidence safePolicy zeroFamily 1 where
  last := 0
  chain := zeroChain
  nonempty := by norm_num [zeroChain, PolygonChain.length]
  elapsed := by norm_num [zeroChain, PolygonChain.elapsed]
  guarded := by
    intro entry declared
    have same : entry = ⟨1, 1 / 8⟩ := by simpa [safePolicy] using declared
    subst entry
    norm_num [zeroChain, PolygonChain.CellGuarded, PolygonChain.Guarded,
      PolygonChain.slabCharge, zero_charge, affineObservation, Pi.single_apply, fieldRadius, field, cut]

theorem empty_family_is_not_admitted {ring : Ring} {domain : Spatial.Domain}
    {source : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    (family : SourceFamily source grade) : family.members ≠ ∅ := by
  exact family.nonempty.ne_empty

theorem zero_duration_has_no_polygon_certificate {ring : Ring} {domain : Spatial.Domain}
    {policy : GuardedEpisode.Policy ring} {source : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    {family : SourceFamily source grade} : ¬Nonempty (IntervalEvidence policy family 0) := by
  rintro ⟨evidence⟩
  have positive := evidence.duration_positive
  norm_num at positive

theorem empty_chain_guards_do_not_certify_absence :
    (PolygonChain.nil contactField).CellGuarded 1 0 1 ∧
      ¬fullPolicy.Absent {cut contactField} 0 0 := by
  refine ⟨by trivial, ?_⟩
  intro absent
  have clear := fullPolicy.absent_initiallyClear {cut contactField} 0 0 absent
  apply clear (cut contactField) (by simp)
  refine ⟨⟨1, 1⟩, by simp [fullPolicy], ?_⟩
  norm_num [field, cut, contactField]

theorem missing_last_manifest_entry_is_unsound :
    prefixPolicy.Absent {cut contactField} 0 1 ∧
      ¬fullPolicy.Absent {cut contactField} 0 1 := by
  constructor
  · intro reference member time _ active
    obtain rfl := Set.mem_singleton_iff.mp member
    obtain ⟨entry, declared, reached⟩ := active
    have same : entry = ⟨0, 1⟩ := by simpa [prefixPolicy] using declared
    subst entry
    rw [field_delay, zero_endpoint] at reached
    norm_num [field, cut, contactField] at reached
  · intro absent
    apply (fullPolicy.absent_initiallyClear {cut contactField} 0 1 absent) (cut contactField) (by simp)
    refine ⟨⟨1, 1⟩, by simp [fullPolicy], ?_⟩
    norm_num [field, cut, contactField]

theorem irrelevant_endpoint_coordinate_is_not_the_guard :
    zeroRing.endpoint 1 contactField 0 = 0 ∧
      distance contactField (zeroRing.endpoint 1 contactField) = 0 ∧
      safePolicy.Active (cut contactField) := by
  rw [zero_endpoint]
  refine ⟨by norm_num [contactField], by simp [distance], ?_⟩
  refine ⟨⟨1, 1 / 8⟩, by simp [safePolicy], ?_⟩
  norm_num [field, cut, contactField]

theorem conserved_total_is_not_cell_separation :
    (∑ cell, zeroRing.endpoint 1 contactField cell) = (∑ cell, contactField cell) ∧
      safePolicy.Active (cut contactField) := by
  exact ⟨zeroRing.endpoint_mass 1 contactField, irrelevant_endpoint_coordinate_is_not_the_guard.2.2⟩

theorem wrong_source_family_breaks_compatibility :
    (∀ time ∈ Icc (0 : ℝ) 1, zeroRing.endpoint time (0 : State zeroRing) 1 < 1 / 8) ∧
      ¬Hybrid.Related (cut 0) (cut uncertain) (.released 0) ∧
      safePolicy.Active (cut uncertain) := by
  refine ⟨?_, ?_, ?_⟩
  · intro time _
    rw [zero_endpoint]
    norm_num
  · norm_num [Hybrid.Related, cut, distance, uncertain, Fin.sum_univ_succ]
  · refine ⟨⟨1, 1 / 8⟩, by simp [safePolicy], ?_⟩
    norm_num [field, cut, uncertain]

theorem inherited_error_blocks_the_analysis_guard :
    Hybrid.Related (cut 0) (cut uncertain) (.released (1 / 4)) ∧
      ¬zeroChain.CellGuarded 1 (1 / 4) (1 / 8) := by
  constructor
  · norm_num [Hybrid.Related, cut, distance, uncertain, Fin.sum_univ_succ]
  · norm_num [zeroChain, PolygonChain.CellGuarded, PolygonChain.Guarded,
      PolygonChain.slabCharge, zero_charge, affineObservation, Pi.single_apply]

theorem analysis_endpoint_is_not_candidate_accuracy :
    zeroChain.CellGuarded 1 0 (1 / 8) ∧
      ¬DelayAccuracy (cut 0) (cut contactField) 0 1 0 0 := by
  constructor
  · exact zeroEvidence.guarded ⟨1, 1 / 8⟩ (by simp [safePolicy])
  · simp only [cut, DelayAccuracy]
    rw [zero_endpoint]
    norm_num [cut, distance, contactField, Fin.sum_univ_succ]

theorem candidate_error_is_independent_of_analysis_charge :
    safePolicy.Absent zeroFamily.members 0 1 ∧
      Hybrid.Related (cut contactField) ((cut 0).delay 0 1) (.released 1) := by
  have accuracy : DelayAccuracy (cut 0) (cut contactField) 0 1 1 0 := by
    simp only [cut, DelayAccuracy]
    rw [zero_endpoint]
    norm_num [cut, distance, contactField, Fin.sum_univ_succ]
  have result := zeroEvidence.delay 0 accuracy
  refine ⟨result.1, ?_⟩
  simpa only [Hybrid.Grade.delay, zero_add] using result.2.2 (cut 0) (by simp [zeroFamily])

theorem zero_duration_still_checks_initial_contact :
    ¬fullPolicy.Absent {cut contactField} 0 0 :=
  empty_chain_guards_do_not_certify_absence.2

theorem reset_does_not_zero_inherited_error {ring : Ring} {domain : Spatial.Domain}
    (stock residual position : ℝ≥0) :
    0 < fieldRadius ((Hybrid.Grade.present (1 / 4) position).release ring domain stock residual) := by
  rw [reset_retains_inherited]
  positivity

private theorem first_generator : unitRing.generator first = ![-1, 1, 0] := by
  ext cell
  fin_cases cell <;>
    norm_num [Ring.generator_apply, Ring.outgoing, unitRing, first,
      unit_decode, zero_decode, finRotate_symm_apply] <;> rfl

/-- With a positive stored rate, the first cell immediately falls below its initial
threshold. A successful terminal-only test still misses the active initial cut. -/
theorem terminal_endpoint_only_misses_initial_contact :
    ∃ duration : ℝ≥0, 0 < (duration : ℝ) ∧
      unitRing.endpoint duration first 0 < 1 ∧ first 0 = 1 := by
  have derivative : HasDerivAt (fun time : ℝ => unitRing.endpoint time first 0) (-1) 0 := by
    simpa [unitRing.endpoint_zero, first_generator] using
      (hasDerivAt_pi.mp (unitRing.endpoint_ode 0 first) 0)
  have negative : ∀ᶠ time in 𝓝[>] (0 : ℝ),
      slope (fun t : ℝ => unitRing.endpoint t first 0) 0 time < 0 :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp derivative).2.eventually
      (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨time, negativeSlope, positive⟩ := (negative.and self_mem_nhdsWithin).exists
  have less : unitRing.endpoint time first 0 < 1 := by
    rw [slope_def_field, sub_zero, unitRing.endpoint_zero] at negativeSlope
    have numerator : unitRing.endpoint time first 0 - first 0 < 0 :=
      by
        have bound := (div_lt_iff₀ positive).mp negativeSlope
        simpa only [zero_mul] using bound
    norm_num [first] at numerator
    exact numerator
  exact ⟨⟨time, positive.le⟩, positive, less, by norm_num [first]⟩

private def peak : State unitRing := ![2, 2, 1]
private def peakPolicy : GuardedEpisode.Policy unitRing := ⟨[⟨1, 2⟩], by simp⟩

private theorem peak_generator : unitRing.generator peak = ![-1, 0, 1] := by
  ext cell
  fin_cases cell <;>
    norm_num [Ring.generator_apply, Ring.outgoing, unitRing, peak,
      unit_decode, zero_decode, finRotate_symm_apply, Fin.sub_def, Fin.neg_def]
  change (1 : ℝ) - 2 = -1
  norm_num

private theorem peak_second_generator :
    unitRing.generator (unitRing.generator peak) = ![2, -1, -1] := by
  rw [peak_generator]
  ext cell
  fin_cases cell <;>
    norm_num [Ring.generator_apply, Ring.outgoing, unitRing,
      unit_decode, zero_decode, finRotate_symm_apply, Fin.sub_def, Fin.neg_def]
  change (1 : ℝ) + 1 = 2
  norm_num

/-- Both endpoint cell values can be strictly below the boundary while the exact
positive-rate, positive-initial-amount trajectory touches it in the interior. -/
theorem both_endpoints_can_miss_an_interior_boundary :
    ∃ initial : State unitRing, ∃ duration time : ℝ≥0,
      0 < time ∧ time < duration ∧ (∀ cell, 0 < initial cell) ∧
      initial 1 < 2 ∧ unitRing.endpoint duration initial 1 < 2 ∧
      unitRing.endpoint time initial 1 = 2 := by
  let observed : ℝ → ℝ := fun time => unitRing.endpoint time peak 1
  let derivative : ℝ → ℝ := fun time => unitRing.generator (unitRing.endpoint time peak) 1
  have firstDerivative : ∀ time, HasDerivAt observed (derivative time) time := by
    intro time
    exact hasDerivAt_pi.mp (unitRing.endpoint_ode time peak) 1
  have secondDerivative : HasDerivAt derivative (-1) 0 := by
    have vector := unitRing.generator.hasFDerivAt.comp_hasDerivAt 0
      (unitRing.endpoint_ode 0 peak)
    simpa [derivative, Function.comp_def, unitRing.endpoint_zero, peak_second_generator] using
      hasDerivAt_pi.mp vector 1
  have derivativeZero : derivative 0 = 0 := by
    simp [derivative, unitRing.endpoint_zero, peak_generator]
  have observedZero : observed 0 = 2 := by simp [observed, unitRing.endpoint_zero, peak]
  have derivativeEq : deriv observed = derivative := funext fun time => (firstDerivative time).deriv
  have maximum : IsLocalMax observed 0 := by
    apply isLocalMax_of_deriv_deriv_neg
    · rw [derivativeEq, secondDerivative.deriv]
      norm_num
    · rw [derivativeEq, derivativeZero]
    · exact (firstDerivative 0).continuousAt
  have localBounds : ∀ᶠ time in 𝓝 (0 : ℝ),
      ∀ᶠ nearby in 𝓝 time, observed nearby ≤ observed 0 :=
    eventually_eventually_nhds.mpr maximum
  have strict (time : ℝ)
      (negativeSlope : slope derivative 0 time < 0)
      (bounds : ∀ᶠ nearby in 𝓝 time, observed nearby ≤ observed 0) :
      observed time < observed 0 := by
    have nonzero : derivative time ≠ 0 := by
      intro zeroValue
      simp [slope_def_field, derivativeZero, zeroValue] at negativeSlope
    refine lt_of_le_of_ne bounds.self_of_nhds ?_
    intro equality
    have anotherMaximum : IsLocalMax observed time := by
      change ∀ᶠ nearby in 𝓝 time, observed nearby ≤ observed time
      simpa only [equality] using bounds
    exact nonzero (anotherMaximum.hasDerivAt_eq_zero (firstDerivative time))
  have leftSlope : ∀ᶠ time in 𝓝[<] (0 : ℝ), slope derivative 0 time < 0 :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp secondDerivative).1.eventually
      (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0))
  have rightSlope : ∀ᶠ time in 𝓝[>] (0 : ℝ), slope derivative 0 time < 0 :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp secondDerivative).2.eventually
      (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0))
  have positiveNear : ∀ᶠ time in 𝓝 (0 : ℝ), ∀ cell, 0 < unitRing.endpoint time peak cell := by
    apply Filter.eventually_all.mpr
    intro cell
    apply (hasDerivAt_pi.mp (unitRing.endpoint_ode 0 peak) cell).continuousAt.eventually
    apply eventually_gt_nhds
    change 0 < unitRing.endpoint 0 peak cell
    rw [unitRing.endpoint_zero]
    fin_cases cell <;> norm_num [peak]
  have leftFacts : ∀ᶠ time in 𝓝[<] (0 : ℝ),
      time < 0 ∧ observed time < 2 ∧ ∀ cell, 0 < unitRing.endpoint time peak cell := by
    filter_upwards [leftSlope, localBounds.filter_mono nhdsWithin_le_nhds,
      positiveNear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with time negativeSlope bounds positive negative
    exact ⟨negative, by simpa only [observedZero] using strict time negativeSlope bounds, positive⟩
  have rightFacts : ∀ᶠ time in 𝓝[>] (0 : ℝ), 0 < time ∧ observed time < 2 := by
    filter_upwards [rightSlope, localBounds.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with time negativeSlope bounds positive
    exact ⟨positive, by simpa only [observedZero] using strict time negativeSlope bounds⟩
  obtain ⟨left, negative, belowLeft, positiveInitial⟩ := leftFacts.exists
  obtain ⟨right, positive, belowRight⟩ := rightFacts.exists
  let duration : ℝ≥0 := ⟨right - left, by linarith⟩
  let time : ℝ≥0 := ⟨-left, by linarith⟩
  refine ⟨unitRing.endpoint left peak, duration, time, ?_, ?_, positiveInitial,
    belowLeft, ?_, ?_⟩
  · change 0 < -left
    linarith
  · change -left < right - left
    linarith
  · rw [← unitRing.endpoint_add]
    change unitRing.endpoint (left + (right - left)) peak 1 < 2
    have sum : left + (right - left) = right := by ring
    rw [sum]
    exact belowRight
  · rw [← unitRing.endpoint_add]
    change unitRing.endpoint (left + -left) peak 1 = 2
    simp [unitRing.endpoint_zero, peak]

theorem both_endpoint_checks_do_not_prove_declared_absence :
    ∃ initial : State unitRing, ∃ duration : ℝ≥0,
      (∀ cell, 0 < initial cell) ∧ initial 1 < 2 ∧
      unitRing.endpoint duration initial 1 < 2 ∧
      ¬peakPolicy.Absent {(.released initial : Hybrid.Cut unitRing circle)} 0 duration := by
  obtain ⟨initial, duration, time, _, inside, positive, firstBelow, lastBelow, contact⟩ :=
    both_endpoints_can_miss_an_interior_boundary
  refine ⟨initial, duration, positive, firstBelow, lastBelow, ?_⟩
  intro absent
  apply absent (.released initial) (by simp) time inside.le
  refine ⟨⟨1, 2⟩, by simp [peakPolicy], ?_⟩
  change (2 : ℝ) ≤ unitRing.endpoint time initial 1
  exact contact.ge

end
end Navier.Endpoint.GuardedEpisodeRegressions

/-! Exact axiom reports for every public declaration in this module. -/

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.empty_family_is_not_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.empty_family_is_not_admitted

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.zero_duration_has_no_polygon_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.zero_duration_has_no_polygon_certificate

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.empty_chain_guards_do_not_certify_absence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.empty_chain_guards_do_not_certify_absence

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.missing_last_manifest_entry_is_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.missing_last_manifest_entry_is_unsound

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.irrelevant_endpoint_coordinate_is_not_the_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.irrelevant_endpoint_coordinate_is_not_the_guard

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.conserved_total_is_not_cell_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.conserved_total_is_not_cell_separation

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.wrong_source_family_breaks_compatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.wrong_source_family_breaks_compatibility

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.inherited_error_blocks_the_analysis_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.inherited_error_blocks_the_analysis_guard

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.analysis_endpoint_is_not_candidate_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.analysis_endpoint_is_not_candidate_accuracy

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.candidate_error_is_independent_of_analysis_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.candidate_error_is_independent_of_analysis_charge

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.zero_duration_still_checks_initial_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.zero_duration_still_checks_initial_contact

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.reset_does_not_zero_inherited_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.reset_does_not_zero_inherited_error

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.terminal_endpoint_only_misses_initial_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.terminal_endpoint_only_misses_initial_contact

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.both_endpoints_can_miss_an_interior_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.both_endpoints_can_miss_an_interior_boundary

/-- info: 'Navier.Endpoint.GuardedEpisodeRegressions.both_endpoint_checks_do_not_prove_declared_absence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.GuardedEpisodeRegressions.both_endpoint_checks_do_not_prove_declared_absence
