import Max.Geometry.PlanarWhitneyObservation
import Max.Remeshing.RemeshingAnnulusObservationCoordinates

/-! Original-energy error bounds from the captured two-read arithmetic. -/

namespace Max.WhitneyAnnulusObservationReplay

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxPlanarWhitneyObservationSource.whitney_remesh.observation.kernel
open MaxPlanarWhitneyRemeshSource.whitney_remesh.kernel (slack_psd)
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic
open RemeshingAnnulusJointObservation

set_option autoImplicit false

/-- A successful native principal-minor check and its operands. -/
structure AcceptedSlack where
  remaining : Rational
  tolerance : Rational
  first : Rational
  cross : Rational
  second : Rational
  leftEntry : Rational
  crossEntry : Rational
  rightEntry : Rational
  toleranceValid : Valid tolerance
  slackRun : budget_slack remaining tolerance first cross second =
    ok (some (leftEntry, crossEntry, rightEntry))
  psdRun : slack_psd leftEntry crossEntry rightEntry = ok (some true)

def AcceptedSlack.gram (certificate : AcceptedSlack) : Gram :=
  ⟨value certificate.first, value certificate.cross, value certificate.second⟩

theorem AcceptedSlack.admits (certificate : AcceptedSlack) :
    Admits certificate.gram (value certificate.remaining) (value certificate.tolerance) :=
  (PlanarWhitneyObservation.budget_slack_decides_admission certificate.toleranceValid
    certificate.slackRun certificate.psdRun).mp rfl

/-- An exact residual or an exhausted hidden radius needs no determinant test. -/
theorem zero_scaled_gram_admits (g : Gram) {remaining tolerance : ℚ} (nonnegative : 0 ≤ tolerance)
    (zeroResidual : remaining = 0 ∨ g = ⟨0, 0, 0⟩) : Admits g remaining tolerance := by
  rcases zeroResidual with rfl | rfl <;>
    simp [Admits, nonnegative, mul_self_nonneg]

/-- The checked Schur term is in the inverse of the original hidden mass. -/
theorem residual_entry (H : Mass) (r s u : Pair)
    {entry first second inverse out : Rational} (entryValid : Valid entry)
    (original : value entry = pair H r s) (firstPair : value first = pair H r u)
    (secondPair : value second = pair H s u) (inverseEnergy : value inverse = (pair H u u)⁻¹)
    (run : residual_pair entry first second inverse = ok (some out)) :
    value out = residualPair H r s u := by
  have evaluated := (PlanarWhitneyObservation.residual_pair_sound entryValid run).2
  simpa only [original, firstPair, secondPair, inverseEnergy, residualPair, div_eq_mul_inv]
    using evaluated

theorem omitted (certificate : AcceptedSlack) (H : Mass) (r s x : Pair) {base budget : ℚ}
    (energyBound : base + energy H x ≤ budget)
    (energyBinding : value certificate.remaining = budget - base)
    (gramBinding : certificate.gram = gram H r s) :
    read r x ^ 2 + read s x ^ 2 ≤ value certificate.tolerance := by
  have admitted := certificate.admits
  rw [energyBinding, gramBinding] at admitted
  exact omitted_joint_error_le H r s x energyBound admitted

theorem retained (certificate : AcceptedSlack) (H : Mass) (r s u x : Pair) {base budget : ℚ}
    (nonzero : 0 < pair H u u) (energyBound : base + energy H x ≤ budget)
    (energyBinding : value certificate.remaining = budget - base - charge H u (read u x))
    (gramBinding : certificate.gram = residualGram H r s u) :
    (read r x - prediction H r u (read u x)) ^ 2 +
      (read s x - prediction H s u (read u x)) ^ 2 ≤ value certificate.tolerance := by
  have admitted := certificate.admits
  rw [energyBinding, gramBinding] at admitted
  exact retained_joint_error_le H r s u x nonzero energyBound admitted

private def checkUnitBudget (tolerance first cross second : Rational) : Result (Option Bool) := do
  let unit ← Rational.from_word 1#i64 1#u64
  let slack ← budget_slack unit tolerance first cross second
  match slack with
  | none => ok none
  | some (leftEntry, crossEntry, rightEntry) => slack_psd leftEntry crossEntry rightEntry

private def coarseOnly (numerator : I64) (denominator : U64) : Result (Option Bool) := do
  let tolerance ← Rational.from_word numerator denominator
  let diagonal ← Rational.from_word 9#i64 4240#u64
  let cross ← Rational.from_word (-333)#i64 606320#u64
  checkUnitBudget tolerance diagonal cross diagonal

private def retainedDifference (numerator : I64) (denominator : U64) : Result (Option Bool) := do
  let tolerance ← Rational.from_word numerator denominator
  let diagonal ← Rational.from_word 9#i64 4240#u64
  let cross ← Rational.from_word (-333)#i64 606320#u64
  let a ← Rational.from_word 81#i64 30316#u64
  let b ← Rational.from_word (-81)#i64 30316#u64
  let inverse ← Rational.from_word 15158#i64 81#u64
  let first ← residual_pair diagonal a a inverse
  let cross ← residual_pair cross a b inverse
  let second ← residual_pair diagonal b b inverse
  match first, cross, second with
  | some first, some residualCross, some second => checkUnitBudget tolerance first residualCross second
  | _, _, _ => ok none

/-- The captured kernel rejects the diagonal-only bound and accepts the sharp joint bound. -/
theorem coarse_only_replay :
    coarseOnly 9#i64 4240#u64 = ok (some false) ∧
    coarseOnly 81#i64 30316#u64 = ok (some true) := by
  constructor <;> cbv

theorem retained_difference_replay :
    retainedDifference 1#i64 650#u64 = ok (some false) ∧
    retainedDifference 9#i64 5720#u64 = ok (some true) := by
  constructor <;> cbv

section Assembled

open RemeshingWhitneyAnnulusTimeEdge
open RemeshingWhitneyAnnulusMemory
  (physicalProjection fineGauss loopRead coarseInjection injected_midpoint projected_midpoint)
open RemeshingAnnulusObservationCoordinates

def baseCharge (before : State 18 9) : ℚ :=
  let p := physicalProjection before
  coarseSquaredEnergy p + (5 / 2) * (amplitude p (fineGauss before 8)) ^ 2

def visibleLoop (before : State 18 9) (coarse : State 16 8) : ℚ :=
  coarseLoop coarse + (3 / 8) * amplitude (physicalProjection before) (fineGauss before 8)

/-- The supplied lifted midpoint endpoint is the physical coarse arrival. -/
theorem accepted_coarse_arrival {h : ℚ} {before after : State 18 9} {supplied : State 16 8}
    (step : VacuumMidpoint h before after)
    (replay : VacuumMidpoint h (coarseInjection (physicalProjection before)) (coarseInjection supplied)) :
    supplied = physicalProjection after :=
  injected_vacuum_midpoint_unique replay (injected_midpoint (projected_midpoint step))

/-- A native joint verdict concerns the original fine step in original loop units. -/
theorem original_history_omitted (certificate : AcceptedSlack)
    {h : ℚ} {before after : State 18 9} {supplied : State 16 8} (step : VacuumMidpoint h before after)
    (replay : VacuumMidpoint h (coarseInjection (physicalProjection before)) (coarseInjection supplied))
    {budget : ℚ}
    (energyBound : fineSquaredEnergy before ≤ budget)
    (energyBinding : value certificate.remaining = budget - baseCharge before)
    (gramBinding : certificate.gram = gram mass currentRow (futureRow h)) :
    (loopRead before - visibleLoop before (physicalProjection before)) ^ 2 +
      (loopRead after - visibleLoop before supplied) ^ 2 ≤
      value certificate.tolerance := by
  obtain ⟨_, _, energySplit, readBefore, readAfter⟩ := history step
  have energy : baseCharge before + energy mass (coordinates before) ≤ budget := by
    rw [← show fineSquaredEnergy before = baseCharge before + energy mass (coordinates before)
      from energySplit]
    exact energyBound
  have bound := omitted certificate mass currentRow (futureRow h) (coordinates before)
    energy energyBinding gramBinding
  rw [accepted_coarse_arrival step replay, readBefore, readAfter]
  simpa only [visibleLoop, add_sub_cancel_left] using bound

/-- Retaining one read charges only its stationary lift in the hidden metric. -/
theorem original_history_retained (certificate : AcceptedSlack) (u : Pair)
    {h : ℚ} {before after : State 18 9} {supplied : State 16 8} (step : VacuumMidpoint h before after)
    (replay : VacuumMidpoint h (coarseInjection (physicalProjection before)) (coarseInjection supplied))
    {budget : ℚ}
    (nonzero : 0 < pair mass u u)
    (energyBound : fineSquaredEnergy before ≤ budget)
    (energyBinding : value certificate.remaining =
      budget - baseCharge before - charge mass u (read u (coordinates before)))
    (gramBinding : certificate.gram = residualGram mass currentRow (futureRow h) u) :
    let captured := read u (coordinates before)
    (loopRead before -
      (visibleLoop before (physicalProjection before) + prediction mass currentRow u captured)) ^ 2 +
      (loopRead after -
        (visibleLoop before supplied + prediction mass (futureRow h) u captured)) ^ 2
      ≤ value certificate.tolerance := by
  obtain ⟨_, _, energySplit, readBefore, readAfter⟩ := history step
  have energy : baseCharge before + energy mass (coordinates before) ≤ budget := by
    rw [← show fineSquaredEnergy before = baseCharge before + energy mass (coordinates before)
      from energySplit]
    exact energyBound
  have bound := retained certificate mass currentRow (futureRow h) u (coordinates before)
    nonzero energy energyBinding gramBinding
  dsimp only
  rw [accepted_coarse_arrival step replay, readBefore, readAfter]
  convert bound using 1
  unfold visibleLoop
  ring

end Assembled

end Max.WhitneyAnnulusObservationReplay
