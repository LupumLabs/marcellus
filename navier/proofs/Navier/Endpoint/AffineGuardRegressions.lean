import Navier.Endpoint.AffineGuard
import Mathlib.Tactic.FinCases

/-! Exact edge cases and an inherited-family, nonzero-flow guard certificate. -/

namespace Navier.Endpoint.AffineGuardRegressions

open Aeneas Aeneas.Std Navier.SourceProofs Navier.Semantics
open scoped NNReal NNRat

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

private abbrev unitRing : Ring := ⟨3, le_rfl, by decide, unit, zero⟩
private abbrev zeroRing : Ring := ⟨3, le_rfl, by decide, zero, zero⟩
private def source : State unitRing := ![1, 0, 0]
private def eulerSlope : State unitRing := ![-1, 1, 0]
private def second : State unitRing := ![1, -2, 1]

private theorem source_generator : unitRing.generator source = eulerSlope := by
  ext i
  fin_cases i <;>
    norm_num [Ring.generator_apply, Ring.outgoing, unitRing, source, eulerSlope,
      unit_decode, zero_decode, finRotate_symm_apply] <;> rfl

private theorem slope_generator : unitRing.generator eulerSlope = second := by
  ext i
  fin_cases i <;>
    norm_num [Ring.generator_apply, Ring.outgoing, unitRing, eulerSlope, second,
      unit_decode, zero_decode, finRotate_symm_apply] <;> rfl

private theorem zero_generator : zeroRing.generator = 0 := by
  apply zeroRing.generator_zero_rates <;>
    norm_num [zeroRing, zero, Word.magnitude, Word.exponent, Word.fraction]

theorem zero_duration_radius (ring : Ring) (center slope : State ring) (inherited : ℝ≥0) :
    ring.affineRadius center slope inherited 0 = inherited := by
  simp [Ring.affineRadius, Ring.affineBudget]

theorem inherited_euler_radius :
    unitRing.affineRadius source eulerSlope (1 / 16) (1 / 8) = 3 / 32 := by
  rw [Ring.affineRadius, Ring.affineBudget, source_generator, slope_generator]
  norm_num [distance, eulerSlope, second, Fin.sum_univ_succ]

theorem inherited_euler_cell_guard (initial : State unitRing)
    (inherited : distance source initial ≤ (1 / 16 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8), unitRing.endpoint t initial 1 < 1 / 4 := by
  have radius : unitRing.affineRadius source eulerSlope (1 / 16) ((1 / 8 : ℚ≥0) : ℝ) ≤
      ((3 / 32 : ℚ≥0) : ℝ) := by
    norm_num
    exact inherited_euler_radius.le
  have result := unitRing.affine_cell_below_rational source eulerSlope initial (1 / 16) 1
    (1 / 8) 0 1 (1 / 4) (3 / 32) (by norm_num [source]) (by norm_num [eulerSlope])
    inherited radius (by norm_num)
  norm_num at result
  intro t time
  exact result t time.1 time.2

theorem zero_flow_keeps_inherited (initial : State zeroRing)
    (inherited : distance 0 initial ≤ (1 / 4 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 100, zeroRing.endpoint t initial 1 < 1 / 2 := by
  apply zeroRing.affine_cell_below 0 0 initial (1 / 4) 1 (by norm_num) inherited
  norm_num [Ring.affineRadius, Ring.affineBudget, zero_generator, distance]

private def uncertainInitial : State zeroRing := ![0, 1 / 4, 0]

theorem erasing_inherited_would_certify_a_false_bound :
    distance 0 uncertainInitial = 1 / 4 ∧
    zeroRing.affineRadius 0 0 (1 / 4) 1 = 1 / 4 ∧
    ¬zeroRing.affineRadius 0 0 (1 / 4) 1 < 1 / 8 ∧
    zeroRing.affineRadius 0 0 0 1 < 1 / 8 ∧
    (1 / 8 : ℝ) < zeroRing.endpoint 1 uncertainInitial 1 := by
  have fixed : zeroRing.endpoint 1 uncertainInitial = uncertainInitial := by
    apply zeroRing.endpoint_stationary
    rw [zero_generator]
    rfl
  rw [fixed]
  norm_num [uncertainInitial, Ring.affineRadius, Ring.affineBudget,
    zero_generator, distance, Fin.sum_univ_succ]

theorem equality_is_unresolved :
    (⟨0, 1 / 4⟩ : ObservationWindow).audit (1 / 4) = .unresolved := by
  norm_num [ObservationWindow.audit, ObservationWindow.lower, ObservationWindow.upper]

theorem negative_coefficients_need_absolute_cap :
    |affineObservation (ring := unitRing) ![0, 1, -16] ![0, 0, 1] -
      affineObservation (ring := unitRing) ![0, 1, -16] 0| = 16 ∧
    distance (n := 3) ![0, 0, 1] 0 = 1 := by
  norm_num [affineObservation, distance, Fin.sum_univ_succ]

theorem signed_observation_guard (initial : State unitRing)
    (inherited : distance 0 initial ≤ (1 / 64 : ℝ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 10,
      affineObservation (ring := unitRing) ![0, 1, -16] (unitRing.endpoint t initial) < 1 / 2 := by
  apply unitRing.affine_observation_below 0 0 initial ![0, 1, -16] (1 / 64) 16
    (by norm_num) inherited
  · intro i
    fin_cases i <;> norm_num
  · norm_num [affineObservation, AffineTransport.path, Ring.affineRadius, Ring.affineBudget,
      distance, Fin.sum_univ_succ]

theorem decreasing_path_keeps_the_origin_endpoint :
    AffineTransport.path source ![-2, 0, 0] (1 / 4) 0 < 3 / 4 ∧
    ¬source 0 + (1 / 4 : ℝ) * max ((![-2, 0, 0] : State unitRing) 0) 0 < 3 / 4 := by
  norm_num [AffineTransport.path, source]

end
end Navier.Endpoint.AffineGuardRegressions

/-- info: 'Navier.Endpoint.AffineGuardRegressions.zero_duration_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardRegressions.zero_duration_radius

/-- info: 'Navier.Endpoint.AffineGuardRegressions.inherited_euler_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardRegressions.inherited_euler_radius

/-- info: 'Navier.Endpoint.AffineGuardRegressions.inherited_euler_cell_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardRegressions.inherited_euler_cell_guard

/-- info: 'Navier.Endpoint.AffineGuardRegressions.zero_flow_keeps_inherited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardRegressions.zero_flow_keeps_inherited

/-- info: 'Navier.Endpoint.AffineGuardRegressions.erasing_inherited_would_certify_a_false_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardRegressions.erasing_inherited_would_certify_a_false_bound

/-- info: 'Navier.Endpoint.AffineGuardRegressions.equality_is_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardRegressions.equality_is_unresolved

/-- info: 'Navier.Endpoint.AffineGuardRegressions.negative_coefficients_need_absolute_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardRegressions.negative_coefficients_need_absolute_cap

/-- info: 'Navier.Endpoint.AffineGuardRegressions.signed_observation_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardRegressions.signed_observation_guard

/-- info: 'Navier.Endpoint.AffineGuardRegressions.decreasing_path_keeps_the_origin_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.AffineGuardRegressions.decreasing_path_keeps_the_origin_endpoint
