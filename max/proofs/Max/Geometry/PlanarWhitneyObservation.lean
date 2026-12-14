import Max.Generated.PlanarWhitneyObservationSource
import Max.Geometry.PlanarWhitneyRemesh
import Max.Remeshing.RemeshingAnnulusJointObservation

/-! Exact rational refinement of the captured two-read observation kernels. -/

namespace Max.PlanarWhitneyObservation

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxPlanarWhitneyObservationSource.whitney_remesh.observation.kernel
open MaxPlanarWhitneyRemeshSource.whitney_remesh.kernel
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic
open RemeshingAnnulusJointObservation (Admits)

set_option autoImplicit false

private theorem bind_success {α β : Type} {step : Result α} {next : α → Result β} {out : β}
    (run : (step >>= next) = ok out) : ∃ a, step = ok a ∧ next a = ok out := by
  cases step with
  | ok a => exact ⟨a, rfl, run⟩
  | fail error => simp at run
  | div => simp at run

private theorem zero_valid : Valid Rational.ZERO := by norm_num [Valid, Rational.ZERO]

private theorem zero_value : value Rational.ZERO = 0 := by norm_num [value, Rational.ZERO]

/-- Successful slack evaluation returns the three entries of the remaining budget form. -/
theorem budget_slack_sound {remaining tolerance current cross future leftEntry crossEntry rightEntry :
    Rational} (toleranceValid : Valid tolerance)
    (run : budget_slack remaining tolerance current cross future =
      ok (some (leftEntry, crossEntry, rightEntry))) :
    Valid leftEntry ∧ Valid crossEntry ∧ Valid rightEntry ∧
      value leftEntry = value tolerance - value remaining * value current ∧
      value crossEntry = -(value remaining * value cross) ∧
      value rightEntry = value tolerance - value remaining * value future := by
  unfold budget_slack at run
  obtain ⟨_ | currentTerm, currentRun, rest⟩ := bind_success run
  · cases rest
  obtain ⟨_ | currentSlack, leftRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | crossTerm, crossRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | crossSlack, crossSlackRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | futureTerm, futureRun, rest⟩ := bind_success rest
  · cases rest
  obtain ⟨_ | futureSlack, rightRun, final⟩ := bind_success rest
  · cases final
  cases final
  obtain ⟨currentValid, currentValue⟩ := mul_sound currentRun
  obtain ⟨leftValid, leftValue⟩ := sub_sound toleranceValid currentValid leftRun
  obtain ⟨crossValid, crossValue⟩ := mul_sound crossRun
  obtain ⟨crossSlackValid, crossSlackValue⟩ := sub_sound zero_valid crossValid crossSlackRun
  obtain ⟨futureValid, futureValue⟩ := mul_sound futureRun
  obtain ⟨rightValid, rightValue⟩ := sub_sound toleranceValid futureValid rightRun
  exact ⟨leftValid, crossSlackValid, rightValid,
    by rw [leftValue, currentValue],
    by rw [crossSlackValue, crossValue, zero_value, zero_sub],
    by rw [rightValue, futureValue]⟩

/-- Successful evaluation subtracts the rank-one projection term from a Gram entry. -/
theorem residual_pair_sound {gramEntry leftPair rightPair inverseRowEnergy out : Rational}
    (gramValid : Valid gramEntry)
    (run : residual_pair gramEntry leftPair rightPair inverseRowEnergy = ok (some out)) :
    Valid out ∧
      value out = value gramEntry - (value leftPair * value rightPair) * value inverseRowEnergy := by
  unfold residual_pair at run
  obtain ⟨_ | product, productRun, rest⟩ := bind_success run
  · cases rest
  obtain ⟨_ | projection, projectionRun, final⟩ := bind_success rest
  · cases final
  obtain ⟨_, productValue⟩ := mul_sound productRun
  obtain ⟨projectionValid, projectionValue⟩ := mul_sound projectionRun
  obtain ⟨outValid, outValue⟩ := sub_sound gramValid projectionValid final
  exact ⟨outValid, by rw [outValue, projectionValue, productValue]⟩

/-- The bounded budget check decides the three exact principal-minor inequalities. -/
theorem budget_slack_principal_minors
    {remaining tolerance current cross future leftEntry crossEntry rightEntry : Rational}
    {accepted : Bool} (toleranceValid : Valid tolerance)
    (slackRun : budget_slack remaining tolerance current cross future =
      ok (some (leftEntry, crossEntry, rightEntry)))
    (checkRun : slack_psd leftEntry crossEntry rightEntry = ok (some accepted)) :
    accepted = true ↔
      0 ≤ value tolerance - value remaining * value current ∧
      0 ≤ value tolerance - value remaining * value future ∧
      (value remaining * value cross) ^ 2 ≤
        (value tolerance - value remaining * value current) *
        (value tolerance - value remaining * value future) := by
  obtain ⟨leftValid, _, rightValid, leftValue, crossValue, rightValue⟩ :=
    budget_slack_sound toleranceValid slackRun
  simpa only [leftValue, crossValue, rightValue, neg_sq] using
    PlanarWhitneyRemesh.slack_psd_decides leftValid rightValid checkRun

/-- A returned verdict decides joint admission for the encoded Gram and energy budget. -/
theorem budget_slack_decides_admission
    {remaining tolerance current cross future leftEntry crossEntry rightEntry : Rational}
    {accepted : Bool} (toleranceValid : Valid tolerance)
    (slackRun : budget_slack remaining tolerance current cross future =
      ok (some (leftEntry, crossEntry, rightEntry)))
    (checkRun : slack_psd leftEntry crossEntry rightEntry = ok (some accepted)) :
    accepted = true ↔
      Admits ⟨value current, value cross, value future⟩ (value remaining) (value tolerance) :=
  budget_slack_principal_minors toleranceValid slackRun checkRun

end Max.PlanarWhitneyObservation

/-- info: 'Max.PlanarWhitneyObservation.budget_slack_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyObservation.budget_slack_sound

/-- info: 'Max.PlanarWhitneyObservation.residual_pair_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyObservation.residual_pair_sound

/-- info: 'Max.PlanarWhitneyObservation.budget_slack_principal_minors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyObservation.budget_slack_principal_minors

/-- info: 'Max.PlanarWhitneyObservation.budget_slack_decides_admission' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarWhitneyObservation.budget_slack_decides_admission
