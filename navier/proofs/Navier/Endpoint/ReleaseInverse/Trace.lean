import Navier.Endpoint.OneRelease
import Navier.Endpoint.ReleaseInverse.Recovery

/-! Terminal first-moment error through the accepted endpoint trace. -/

namespace Navier.ReleaseInverse

set_option autoImplicit false

open scoped NNReal
open Endpoint Endpoint.Hybrid Semantics

noncomputable section

/-- Exact stencil rates from the stored words, with the trace's packet velocity. -/
def ringCoefficients (ring : Ring) (velocity : ℝ) : HybridModel.Coefficients where
  right := ⟨decode ring.right.val, by exact_mod_cast decode_nonneg ring.right.val⟩
  left := ⟨decode ring.left.val, by exact_mod_cast decode_nonneg ring.left.val⟩
  velocity := velocity

private theorem endpoint_eq_evolve (ring : Ring) (velocity t : ℝ) (field : State ring) :
    ring.endpoint t field = FieldSampling.evolve (ringCoefficients ring velocity) t field := by
  have generator : ring.generator = HybridModel.generator ring.cells (ringCoefficients ring velocity) := by
    ext q i
    simp only [Ring.generator_apply, Ring.outgoing, Rat.cast_add, HybridModel.generator_apply,
      ringCoefficients]
    rfl
  rw [Ring.endpoint, FieldSampling.evolve, generator]

private def firstMoment (ring : Ring) : State ring →L[ℝ] ℂ := by
  letI : NeZero ring.cells := ⟨by have := ring.minimum; omega⟩
  exact CyclicSpectrum.coefficient (first ring.cells)

private theorem firstMoment_distance (ring : Ring) (a b : State ring) :
    ‖firstMoment ring a - firstMoment ring b‖ ≤ distance a b := by
  letI : NeZero ring.cells := ⟨by have := ring.minimum; omega⟩
  rw [← map_sub]
  exact CyclicSpectrum.coefficient_norm (first ring.cells) (a - b)

private theorem grid_next {domain : Spatial.Domain} (grid : Spatial.Grid domain)
    (i : Fin grid.cells) : grid.next i = finRotate grid.cells i := by
  letI : NeZero grid.cells := i.neZero
  rw [finRotate_apply]
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  change (i.val + 1) % grid.cells = (i.val + 1 % grid.cells) % grid.cells
  rw [Nat.mod_eq_of_lt (by have := grid.atLeastThree; omega : 1 < grid.cells)]

private theorem deposit_eq_adjacent (ring : Ring) (domain : Spatial.Domain)
    (stock : ℝ≥0) (point : Spatial.Position domain) :
    let deposit := (spatialGrid ring domain).barycentric point
    stationaryDeposit ring domain stock point =
      (stock : ℝ) • adjacent deposit.left deposit.fraction.val := by
  dsimp only
  let deposit := (spatialGrid ring domain).barycentric point
  change (fun k => (deposit.amounts stock k : ℝ)) =
    (stock : ℝ) • adjacent deposit.left deposit.fraction.val
  ext k
  have next : deposit.right = finRotate ring.cells deposit.left :=
    grid_next (spatialGrid ring domain) deposit.left
  simp only [Spatial.Barycentric.amounts, NNReal.coe_mul, deposit.weights_coe, next,
    adjacent, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_apply]
  rfl

private theorem trace_residual_error {ring : Ring} {domain : Spatial.Domain}
    {stock : ℝ≥0} {velocity : ℝ} {initial candidate : State ring}
    {point : Spatial.Position domain} {cut : ℝ≥0}
    (trace : Trace ring domain stock velocity (.present initial point) (.released candidate))
    (time : trace.releaseTimes = [cut]) :
    let atRelease := advect point velocity cut
    let deposit := (spatialGrid ring domain).barycentric atRelease
    let cell : Fin ring.cells := deposit.left
    distance (candidate - ring.endpoint trace.elapsed initial)
      (FieldSampling.evolve (ringCoefficients ring velocity) ((trace.elapsed : ℝ) - cut)
        ((stock : ℝ) • adjacent cell deposit.fraction.val)) ≤
      (trace.grade (Cut.present initial point).zeroGrade).fieldRadius := by
  let atRelease := advect point velocity cut
  let reference := stationaryDeposit ring domain stock atRelease
  have deposit := deposit_eq_adjacent ring domain stock atRelease
  have bound := trace.from_origin.field_bound
  rw [trace.reference_at_release time] at bound
  refine le_trans ?_ bound
  change distance (candidate - ring.endpoint trace.elapsed initial)
    (FieldSampling.evolve (ringCoefficients ring velocity) ((trace.elapsed : ℝ) - cut) _) ≤
      distance candidate (stationaryEndpoint ring domain stock initial atRelease trace.elapsed cut)
  have flow := (endpoint_eq_evolve ring velocity ((trace.elapsed : ℝ) - cut) reference).trans
    (congrArg (FieldSampling.evolve (ringCoefficients ring velocity) ((trace.elapsed : ℝ) - cut)) deposit)
  apply le_of_eq
  refine (congrArg (distance (candidate - ring.endpoint trace.elapsed initial)) flow.symm).trans ?_
  simp only [stationaryEndpoint, distance, Pi.sub_apply, Pi.add_apply, sub_sub, reference]

/-- Unequal exact elapsed sums contribute a clock discrepancy. Compare each terminal field
after subtracting its own evolved background. -/
theorem trace_release_time_bound {ring : Ring} {domain : Spatial.Domain} {stock : ℝ≥0}
    {velocity : ℝ} {initial firstCandidate secondCandidate : State ring}
    {firstPoint secondPoint : Spatial.Position domain} {firstCut secondCut : ℝ≥0}
    (firstTrace : Trace ring domain stock velocity (.present initial firstPoint) (.released firstCandidate))
    (secondTrace : Trace ring domain stock velocity (.present initial secondPoint) (.released secondCandidate))
    (firstTime : firstTrace.releaseTimes = [firstCut]) (secondTime : secondTrace.releaseTimes = [secondCut])
    (stockPositive : 0 < stock)
    (rightPositive : 0 < decode ring.right.val) (leftPositive : 0 < decode ring.left.val) :
    |(firstCut : ℝ) - secondCut| ≤ |(firstTrace.elapsed : ℝ) - secondTrace.elapsed| +
      ageConstant ring.cells (ringCoefficients ring velocity) stock (max firstTrace.elapsed secondTrace.elapsed : ℝ≥0) *
      ((firstTrace.grade (Cut.present initial firstPoint).zeroGrade).fieldRadius +
        distance (firstCandidate - ring.endpoint firstTrace.elapsed initial)
          (secondCandidate - ring.endpoint secondTrace.elapsed initial) +
        (secondTrace.grade (Cut.present initial secondPoint).zeroGrade).fieldRadius) := by
  letI : NeZero ring.cells := ⟨by have := ring.minimum; omega⟩
  let firstAge : ℝ := (firstTrace.elapsed : ℝ) - firstCut
  let secondAge : ℝ := (secondTrace.elapsed : ℝ) - secondCut
  let horizon : ℝ := (max firstTrace.elapsed secondTrace.elapsed : ℝ≥0)
  let firstDeposit := (spatialGrid ring domain).barycentric (advect firstPoint velocity firstCut)
  let secondDeposit := (spatialGrid ring domain).barycentric (advect secondPoint velocity secondCut)
  let firstCell : Fin ring.cells := firstDeposit.left
  let secondCell : Fin ring.cells := secondDeposit.left
  let firstExact := FieldSampling.evolve (ringCoefficients ring velocity) firstAge
    ((stock : ℝ) • adjacent firstCell firstDeposit.fraction.val)
  let secondExact := FieldSampling.evolve (ringCoefficients ring velocity) secondAge
    ((stock : ℝ) • adjacent secondCell secondDeposit.fraction.val)
  let firstResidual := firstCandidate - ring.endpoint firstTrace.elapsed initial
  let secondResidual := secondCandidate - ring.endpoint secondTrace.elapsed initial
  have firstError : distance firstResidual firstExact ≤ _ := trace_residual_error firstTrace firstTime
  have secondError : distance secondResidual secondExact ≤ _ := trace_residual_error secondTrace secondTime
  have firstInside : firstAge ∈ Set.Icc 0 horizon := by
    have prior := firstTrace.release_time_le_elapsed firstTime
    exact ⟨sub_nonneg.mpr (by exact_mod_cast prior),
      (sub_le_self _ firstCut.property).trans (by exact_mod_cast le_max_left firstTrace.elapsed secondTrace.elapsed)⟩
  have secondInside : secondAge ∈ Set.Icc 0 horizon := by
    have prior := secondTrace.release_time_le_elapsed secondTime
    exact ⟨sub_nonneg.mpr (by exact_mod_cast prior),
      (sub_le_self _ secondCut.property).trans (by exact_mod_cast le_max_right firstTrace.elapsed secondTrace.elapsed)⟩
  have rightRate : 0 < (ringCoefficients ring velocity).right := by
    change (0 : ℝ) < (decode ring.right.val : ℝ)
    exact_mod_cast rightPositive
  have leftRate : 0 < (ringCoefficients ring velocity).left := by
    change (0 : ℝ) < (decode ring.left.val : ℝ)
    exact_mod_cast leftPositive
  have stockReal : 0 < (stock : ℝ) := by exact_mod_cast stockPositive
  have inverse := age_stability ring.minimum (ringCoefficients ring velocity) rightRate leftRate stockReal
    firstInside secondInside firstCell secondCell
    ⟨firstDeposit.fraction.property.1, firstDeposit.fraction.property.2.le⟩
    ⟨secondDeposit.fraction.property.1, secondDeposit.fraction.property.2.le⟩
  have distanceBound := (distance_triangle firstExact firstResidual secondExact).trans
    (add_le_add
      ((distance_symm firstExact firstResidual).le.trans firstError)
      ((distance_triangle firstResidual secondResidual secondExact).trans (add_le_add le_rfl secondError)))
  have momentBound := (firstMoment_distance ring firstExact secondExact).trans distanceBound
  have timeDifference : (firstCut : ℝ) - secondCut =
      ((firstTrace.elapsed : ℝ) - secondTrace.elapsed) - (firstAge - secondAge) := by
    dsimp only [firstAge, secondAge]
    ring
  rw [timeDifference, add_assoc]
  refine (abs_sub _ _).trans (add_le_add le_rfl (inverse.trans (mul_le_mul_of_nonneg_left ?_ ?_)))
  · exact momentBound
  · exact ageConstant_nonneg ring.minimum (ringCoefficients ring velocity) rightRate leftRate stockReal horizon

/-- With equal exact elapsed sums, the common background cancels before comparison. -/
theorem trace_release_time_bound_of_same_horizon {ring : Ring} {domain : Spatial.Domain} {stock : ℝ≥0}
    {velocity : ℝ} {initial firstCandidate secondCandidate : State ring}
    {firstPoint secondPoint : Spatial.Position domain} {firstCut secondCut : ℝ≥0}
    (firstTrace : Trace ring domain stock velocity (.present initial firstPoint) (.released firstCandidate))
    (secondTrace : Trace ring domain stock velocity (.present initial secondPoint) (.released secondCandidate))
    (firstTime : firstTrace.releaseTimes = [firstCut]) (secondTime : secondTrace.releaseTimes = [secondCut])
    (sameHorizon : firstTrace.elapsed = secondTrace.elapsed)
    (stockPositive : 0 < stock)
    (rightPositive : 0 < decode ring.right.val) (leftPositive : 0 < decode ring.left.val) :
    |(firstCut : ℝ) - secondCut| ≤ ageConstant ring.cells (ringCoefficients ring velocity) stock firstTrace.elapsed *
      ((firstTrace.grade (Cut.present initial firstPoint).zeroGrade).fieldRadius +
        distance firstCandidate secondCandidate +
        (secondTrace.grade (Cut.present initial secondPoint).zeroGrade).fieldRadius) := by
  have bound := trace_release_time_bound firstTrace secondTrace firstTime secondTime
    stockPositive rightPositive leftPositive
  have cancel (background : State ring) :
      distance (firstCandidate - background) (secondCandidate - background) =
        distance firstCandidate secondCandidate := by
    simp only [distance, Pi.sub_apply, sub_sub_sub_cancel_right]
  simpa only [sameHorizon, sub_self, abs_zero, zero_add, max_self, cancel] using bound

end
end Navier.ReleaseInverse

/-- info: 'Navier.ReleaseInverse.ringCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseInverse.ringCoefficients

/-- info: 'Navier.ReleaseInverse.trace_release_time_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.ReleaseInverse.trace_release_time_bound

/-- info: 'Navier.ReleaseInverse.trace_release_time_bound_of_same_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.trace_release_time_bound_of_same_horizon
