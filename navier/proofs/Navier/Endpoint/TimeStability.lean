import Navier.Endpoint.Stability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Time sensitivity of the exact stored-rate flow in the explicit finite L1 distance. -/

namespace Navier.Endpoint

set_option autoImplicit false

open scoped NNReal
open MeasureTheory
open Navier.SourceProofs

noncomputable section

theorem Ring.outgoing_nonneg (ring : Ring) : 0 ≤ ring.outgoing :=
  add_nonneg (decode_nonneg _) (decode_nonneg _)

theorem Ring.generator_l1 (ring : Ring) (q : State ring) :
    (∑ i, |ring.generator q i|) ≤ 2 * (ring.outgoing : ℝ) * ∑ i, |q i| := by
  have right : 0 ≤ (decode ring.right.val : ℝ) := by exact_mod_cast decode_nonneg ring.right.val
  have left : 0 ≤ (decode ring.left.val : ℝ) := by exact_mod_cast decode_nonneg ring.left.val
  have outgoing : 0 ≤ (ring.outgoing : ℝ) := by exact_mod_cast ring.outgoing_nonneg
  have pointwise (i : Fin ring.cells) :
      |ring.generator q i| ≤
        (decode ring.right.val : ℝ) * |q ((finRotate ring.cells).symm i)| +
        (decode ring.left.val : ℝ) * |q (finRotate ring.cells i)| +
        (ring.outgoing : ℝ) * |q i| := by
    rw [ring.generator_apply]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg right, abs_of_nonneg left]))
      (by rw [abs_mul, abs_of_nonneg outgoing]))
  apply (Finset.sum_le_sum (fun i _ => pointwise i)).trans_eq
  have shiftedRight : (∑ i, |q ((finRotate ring.cells).symm i)|) = ∑ i, |q i| :=
    Equiv.sum_comp (finRotate ring.cells).symm (fun i => |q i|)
  have shiftedLeft : (∑ i, |q (finRotate ring.cells i)|) = ∑ i, |q i| :=
    Equiv.sum_comp (finRotate ring.cells) (fun i => |q i|)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, shiftedRight, shiftedLeft,
    Ring.outgoing, Rat.cast_add]
  ring

theorem Ring.endpoint_continuous (ring : Ring) (q : State ring) :
    Continuous (fun t => ring.endpoint t q) :=
  continuous_iff_continuousAt.mpr fun t => (ring.endpoint_ode t q).continuousAt

private theorem endpoint_time_lipschitz_ordered (ring : Ring) (q : State ring)
    (nonnegative : ∀ i, 0 ≤ q i) (first second : ℝ) (time : 0 ≤ first) (ordered : first ≤ second) :
    distance (ring.endpoint second q) (ring.endpoint first q) ≤
      2 * (ring.outgoing : ℝ) * (∑ i, q i) * (second - first) := by
  let derivative := fun t => ring.generator (ring.endpoint t q)
  have continuous : Continuous derivative := ring.generator.continuous.comp (ring.endpoint_continuous q)
  have coordinates (i : Fin ring.cells) : Continuous (fun t => derivative t i) :=
    (continuous_apply i).comp continuous
  have absolute (i : Fin ring.cells) : Continuous (fun t => |derivative t i|) :=
    (coordinates i).abs
  have fundamental (i : Fin ring.cells) :
      (∫ t in first..second, derivative t i) = ring.endpoint second q i - ring.endpoint first q i := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      exact ((ContinuousLinearMap.proj i : State ring →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (ring.endpoint_ode t q))
    · exact (coordinates i).intervalIntegrable first second
  have rate (t : ℝ) (inside : t ∈ Set.Icc first second) :
      (∑ i, |derivative t i|) ≤ 2 * (ring.outgoing : ℝ) * ∑ i, q i := by
    have positive := ring.endpoint_nonnegative t (time.trans inside.1) q nonnegative
    have bound := ring.generator_l1 (ring.endpoint t q)
    simpa only [derivative, abs_of_nonneg (positive _), ring.endpoint_mass] using bound
  have integrable : IntervalIntegrable (fun t => ∑ i, |derivative t i|) volume first second :=
    (continuous_finsetSum _ (fun i _ => absolute i)).intervalIntegrable first second
  calc
    _ = ∑ i, |∫ t in first..second, derivative t i| := by simp only [distance, fundamental]
    _ ≤ ∑ i, ∫ t in first..second, |derivative t i| := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := fun t => derivative t i) ordered)
    _ = ∫ t in first..second, ∑ i, |derivative t i| :=
      (intervalIntegral.integral_finsetSum (fun i _ => (absolute i).intervalIntegrable first second)).symm
    _ ≤ ∫ _t in first..second, 2 * (ring.outgoing : ℝ) * ∑ i, q i :=
      intervalIntegral.integral_mono_on ordered integrable
        (continuous_const.intervalIntegrable first second) rate
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

theorem Ring.endpoint_time_lipschitz (ring : Ring) (q : State ring)
    (nonnegative : ∀ i, 0 ≤ q i) (first second : ℝ) (firstTime : 0 ≤ first) (secondTime : 0 ≤ second) :
    distance (ring.endpoint first q) (ring.endpoint second q) ≤
      2 * (ring.outgoing : ℝ) * (∑ i, q i) * |first - second| := by
  rcases le_total first second with ordered | ordered
  · rw [distance_symm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ordered)]
    exact endpoint_time_lipschitz_ordered ring q nonnegative first second firstTime ordered
  · rw [abs_of_nonneg (sub_nonneg.mpr ordered)]
    exact endpoint_time_lipschitz_ordered ring q nonnegative second first secondTime ordered

theorem Ring.endpoint_time_mass_cap (ring : Ring) (q : State ring)
    (nonnegative : ∀ i, 0 ≤ q i) (first second : ℝ) (firstTime : 0 ≤ first) (secondTime : 0 ≤ second) :
    distance (ring.endpoint first q) (ring.endpoint second q) ≤ 2 * ∑ i, q i := by
  have positiveFirst := ring.endpoint_nonnegative first firstTime q nonnegative
  have positiveSecond := ring.endpoint_nonnegative second secondTime q nonnegative
  calc
    _ ≤ ∑ i, (ring.endpoint first q i + ring.endpoint second q i) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_of_nonneg (positiveFirst i), abs_of_nonneg (positiveSecond i)] using
        abs_sub (ring.endpoint first q i) (ring.endpoint second q i)
    _ = _ := by rw [Finset.sum_add_distrib, ring.endpoint_mass, ring.endpoint_mass]; ring

theorem Ring.endpoint_time_bound (ring : Ring) (q : State ring)
    (nonnegative : ∀ i, 0 ≤ q i) (first second : ℝ) (firstTime : 0 ≤ first) (secondTime : 0 ≤ second) :
    distance (ring.endpoint first q) (ring.endpoint second q) ≤
      min (2 * ∑ i, q i) (2 * (ring.outgoing : ℝ) * (∑ i, q i) * |first - second|) :=
  le_min (ring.endpoint_time_mass_cap q nonnegative first second firstTime secondTime)
    (ring.endpoint_time_lipschitz q nonnegative first second firstTime secondTime)

theorem Ring.endpoint_time_bound_of_mass (ring : Ring) (q : State ring) (mass : ℝ≥0)
    (nonnegative : ∀ i, 0 ≤ q i) (total : (∑ i, q i) = mass)
    (first second : ℝ) (firstTime : 0 ≤ first) (secondTime : 0 ≤ second) :
    distance (ring.endpoint first q) (ring.endpoint second q) ≤
      min (2 * (mass : ℝ)) (2 * (ring.outgoing : ℝ) * mass * |first - second|) := by
  simpa only [total] using ring.endpoint_time_bound q nonnegative first second firstTime secondTime

theorem Ring.endpoint_time_bound_zero_rates (ring : Ring) (q : State ring) (first second : ℝ)
    (right : Word.magnitude ring.right.val = 0) (left : Word.magnitude ring.left.val = 0) :
    distance (ring.endpoint first q) (ring.endpoint second q) = 0 := by
  rw [ring.endpoint_zero_rates first q right left, ring.endpoint_zero_rates second q right left]
  simp [distance]

theorem Ring.endpoint_time_bound_zero_stock (ring : Ring) (first second : ℝ) :
    distance (ring.endpoint first (0 : State ring)) (ring.endpoint second 0) = 0 := by
  simp [Ring.endpoint, distance]

theorem Ring.endpoint_time_bound_same_time (ring : Ring) (q : State ring) (time : ℝ) :
    distance (ring.endpoint time q) (ring.endpoint time q) = 0 := by simp [distance]

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.Ring.outgoing_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.outgoing_nonneg

/-- info: 'Navier.Endpoint.Ring.generator_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.generator_l1

/-- info: 'Navier.Endpoint.Ring.endpoint_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_continuous

/-- info: 'Navier.Endpoint.Ring.endpoint_time_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_time_lipschitz

/-- info: 'Navier.Endpoint.Ring.endpoint_time_mass_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_time_mass_cap

/-- info: 'Navier.Endpoint.Ring.endpoint_time_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_time_bound

/-- info: 'Navier.Endpoint.Ring.endpoint_time_bound_of_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_time_bound_of_mass

/-- info: 'Navier.Endpoint.Ring.endpoint_time_bound_zero_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_time_bound_zero_rates

/-- info: 'Navier.Endpoint.Ring.endpoint_time_bound_zero_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_time_bound_zero_stock

/-- info: 'Navier.Endpoint.Ring.endpoint_time_bound_same_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_time_bound_same_time
