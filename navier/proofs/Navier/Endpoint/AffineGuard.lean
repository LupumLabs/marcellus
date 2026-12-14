import Navier.Endpoint.AffineResidual
import Navier.Endpoint.Threshold
import Mathlib.Data.NNReal.Defs

/-! Whole-interval affine observation bounds for the exact stored-rate extension.
The initial-family relation is supplied; these bounds carry no installation authority. -/

namespace Navier.Endpoint

open Navier.Semantics Finset Set
open scoped NNReal NNRat

noncomputable section

def Ring.affineBudget (ring : Ring) (source slope : State ring) (time : ℝ) : ℝ :=
  time * distance (ring.generator source) slope +
    time ^ 2 / 2 * distance (ring.generator slope) 0

def Ring.affineRadius (ring : Ring) (source slope : State ring) (inherited : ℝ≥0)
    (time : ℝ) : ℝ := inherited + ring.affineBudget source slope time

def affineObservation {ring : Ring} (coefficients field : State ring) : ℝ :=
  ∑ i, coefficients i * field i

theorem Ring.affineBudget_nonnegative (ring : Ring) (source slope : State ring)
    {time : ℝ} (nonnegative : 0 ≤ time) : 0 ≤ ring.affineBudget source slope time := by
  unfold affineBudget
  exact add_nonneg (mul_nonneg nonnegative (distance_nonneg _ _))
    (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (distance_nonneg _ _))

theorem Ring.affineBudget_mono (ring : Ring) (source slope : State ring)
    {first second : ℝ} (nonnegative : 0 ≤ first) (ordered : first ≤ second) :
    ring.affineBudget source slope first ≤ ring.affineBudget source slope second := by
  have secondNonnegative : 0 ≤ second := nonnegative.trans ordered
  have squares : first ^ 2 ≤ second ^ 2 := by nlinarith
  exact add_le_add
    (mul_le_mul_of_nonneg_right ordered (distance_nonneg _ _))
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right squares (by norm_num)) (distance_nonneg _ _))

theorem Ring.affine_trajectory_error (ring : Ring) (source slope initial : State ring)
    (inherited : ℝ≥0) {time : ℝ} (nonnegative : 0 ≤ time)
    (initialBound : distance source initial ≤ inherited) :
    distance (AffineTransport.path source slope time) (ring.endpoint time initial) ≤
      ring.affineRadius source slope inherited time := by
  have bound := AffineTransport.trajectory_error ring.generator ring.generator_metzler
    ring.generator_mass source slope (reference := fun t => ring.endpoint t initial)
    (h := time) (initialError := inherited)
    (fun i => (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_pi.mp (ring.endpoint_ode t initial) i).continuousAt).continuousOn)
    (fun t _ i => (hasDerivAt_pi.mp (ring.endpoint_ode t initial) i).hasDerivWithinAt)
    (by simpa [ring.endpoint_zero, AmountComparison.amount, distance] using initialBound)
    time ⟨nonnegative, le_rfl⟩
  have intercept : AmountComparison.amount (slope - ring.generator source) =
      distance (ring.generator source) slope := by
    simp only [AmountComparison.amount, distance, Pi.sub_apply, abs_sub_comm]
  have curvature : AmountComparison.amount (ring.generator slope) =
      distance (ring.generator slope) 0 := by
    simp only [AmountComparison.amount, distance, Pi.zero_apply, sub_zero]
  rw [AffineTransport.budget, intercept, curvature] at bound
  exact bound

theorem Ring.affine_trajectory_bound (ring : Ring) (source slope initial : State ring)
    (inherited : ℝ≥0) {h : ℝ} (_duration : 0 ≤ h)
    (initialBound : distance source initial ≤ inherited) :
    ∀ t ∈ Icc 0 h,
      distance (AffineTransport.path source slope t) (ring.endpoint t initial) ≤
        ring.affineRadius source slope inherited h := by
  intro t time
  exact (ring.affine_trajectory_error source slope initial inherited time.1 initialBound).trans
    (add_le_add le_rfl (ring.affineBudget_mono source slope time.1 time.2))

theorem affineObservation_distance {ring : Ring} (coefficients : State ring) (cap : ℝ≥0)
    (coefficientBound : ∀ i, |coefficients i| ≤ cap) (left right : State ring) :
    |affineObservation coefficients left - affineObservation coefficients right| ≤
      (cap : ℝ) * distance left right := by
  have split : affineObservation coefficients left - affineObservation coefficients right =
      ∑ i, coefficients i * (left i - right i) := by
    simp [affineObservation, mul_sub, sum_sub_distrib]
  rw [split]
  calc
    _ ≤ ∑ i, |coefficients i * (left i - right i)| := abs_sum_le_sum_abs _ _
    _ = ∑ i, |coefficients i| * |left i - right i| := by simp only [abs_mul]
    _ ≤ ∑ i, (cap : ℝ) * |left i - right i| :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (coefficientBound i) (abs_nonneg _)
    _ = _ := by rw [← mul_sum]; rfl

theorem affineObservation_path {ring : Ring} (coefficients source slope : State ring) (time : ℝ) :
    affineObservation coefficients (AffineTransport.path source slope time) =
      affineObservation coefficients source + time * affineObservation coefficients slope := by
  simp only [affineObservation, AffineTransport.path, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, sum_add_distrib]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem affineObservation_path_le_max {ring : Ring} (coefficients source slope : State ring)
    {h t : ℝ} (time : t ∈ Icc 0 h) :
    affineObservation coefficients (AffineTransport.path source slope t) ≤
      max (affineObservation coefficients source)
        (affineObservation coefficients (AffineTransport.path source slope h)) := by
  rw [affineObservation_path]
  by_cases increasing : 0 ≤ affineObservation coefficients slope
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right time.2 increasing)).trans
      ((affineObservation_path coefficients source slope h).symm.le.trans (le_max_right _ _))
  · have nonpositive : affineObservation coefficients slope ≤ 0 := (not_le.mp increasing).le
    have step := mul_nonpos_of_nonneg_of_nonpos time.1 nonpositive
    exact (show affineObservation coefficients source + t * affineObservation coefficients slope ≤
      affineObservation coefficients source by linarith).trans (le_max_left _ _)

theorem Ring.affine_observation_upper (ring : Ring)
    (source slope initial coefficients : State ring) (inherited cap : ℝ≥0)
    {h : ℝ} (duration : 0 ≤ h) (initialBound : distance source initial ≤ inherited)
    (coefficientBound : ∀ i, |coefficients i| ≤ cap) :
    ∀ t ∈ Icc 0 h, affineObservation coefficients (ring.endpoint t initial) ≤
      max (affineObservation coefficients source)
        (affineObservation coefficients (AffineTransport.path source slope h)) +
      (cap : ℝ) * ring.affineRadius source slope inherited h := by
  intro t time
  have tube := ring.affine_trajectory_bound source slope initial inherited duration initialBound t time
  have observed := (affineObservation_distance coefficients cap coefficientBound
    (AffineTransport.path source slope t) (ring.endpoint t initial)).trans
    (mul_le_mul_of_nonneg_left tube cap.property)
  have lower := neg_le_abs (affineObservation coefficients (AffineTransport.path source slope t) -
    affineObservation coefficients (ring.endpoint t initial))
  have path := affineObservation_path_le_max coefficients source slope time
  linarith

theorem Ring.affine_observation_below (ring : Ring)
    (source slope initial coefficients : State ring) (inherited cap : ℝ≥0)
    {h threshold : ℝ} (duration : 0 ≤ h) (initialBound : distance source initial ≤ inherited)
    (coefficientBound : ∀ i, |coefficients i| ≤ cap)
    (separated : max (affineObservation coefficients source)
        (affineObservation coefficients (AffineTransport.path source slope h)) +
      (cap : ℝ) * ring.affineRadius source slope inherited h < threshold) :
    ∀ t ∈ Icc 0 h, affineObservation coefficients (ring.endpoint t initial) < threshold := by
  intro t time
  exact (ring.affine_observation_upper source slope initial coefficients inherited cap duration
    initialBound coefficientBound t time).trans_lt separated

theorem Ring.affine_cell_upper (ring : Ring) (source slope initial : State ring)
    (inherited : ℝ≥0) (cell : Fin ring.cells) {h : ℝ} (duration : 0 ≤ h)
    (initialBound : distance source initial ≤ inherited) :
    ∀ t ∈ Icc 0 h, ring.endpoint t initial cell ≤
      source cell + h * max (slope cell) 0 + ring.affineRadius source slope inherited h := by
  intro t time
  have tube := ring.affine_trajectory_bound source slope initial inherited duration initialBound t time
  have coordinate : |AffineTransport.path source slope t cell - ring.endpoint t initial cell| ≤
      distance (AffineTransport.path source slope t) (ring.endpoint t initial) := by
    unfold distance
    exact single_le_sum (f := fun i =>
      |AffineTransport.path source slope t i - ring.endpoint t initial i|)
      (fun _ _ => abs_nonneg _) (mem_univ cell)
  have observed := coordinate.trans tube
  have lower := neg_le_abs
    (AffineTransport.path source slope t cell - ring.endpoint t initial cell)
  have step := (mul_le_mul_of_nonneg_left (le_max_left (slope cell) 0) time.1).trans
    (mul_le_mul_of_nonneg_right time.2 (le_max_right (slope cell) 0))
  change |source cell + t * slope cell - ring.endpoint t initial cell| ≤ _ at observed
  change -(source cell + t * slope cell - ring.endpoint t initial cell) ≤ _ at lower
  linarith

theorem Ring.affine_cell_below (ring : Ring) (source slope initial : State ring)
    (inherited : ℝ≥0) (cell : Fin ring.cells) {h threshold : ℝ} (duration : 0 ≤ h)
    (initialBound : distance source initial ≤ inherited)
    (separated : source cell + h * max (slope cell) 0 +
      ring.affineRadius source slope inherited h < threshold) :
    ∀ t ∈ Icc 0 h, ring.endpoint t initial cell < threshold := by
  intro t time
  exact (ring.affine_cell_upper source slope initial inherited cell duration initialBound t time).trans_lt
    separated

/-- Only the supplied upper bound is used; this does not claim an interval window contains the path. -/
theorem Ring.affine_cell_below_of_window (ring : Ring) (source slope initial : State ring)
    (inherited : ℝ≥0) (cell : Fin ring.cells) {h : ℝ} (duration : 0 ≤ h)
    (initialBound : distance source initial ≤ inherited) (window : ObservationWindow) (threshold : ℚ)
    (upperBound : source cell + h * max (slope cell) 0 +
      ring.affineRadius source slope inherited h ≤ (window.upper : ℝ))
    (decision : window.audit threshold = .below) :
    ∀ t ∈ Icc 0 h, ring.endpoint t initial cell < (threshold : ℝ) := by
  have strict : (window.upper : ℝ) < (threshold : ℝ) := by
    exact_mod_cast (window.audit_below threshold).mp decision
  exact ring.affine_cell_below source slope initial inherited cell duration initialBound
    (upperBound.trans_lt strict)

theorem Ring.affine_cell_below_rational (ring : Ring) (source slope initial : State ring)
    (inherited : ℝ≥0) (cell : Fin ring.cells) (h : ℚ≥0) (center derivative threshold : ℚ)
    (radius : ℚ≥0) (sourceWord : source cell = (center : ℝ))
    (slopeWord : slope cell = (derivative : ℝ))
    (initialBound : distance source initial ≤ inherited)
    (radiusBound : ring.affineRadius source slope inherited (h : ℝ) ≤ (radius : ℝ))
    (separated : center + (h : ℚ) * max derivative 0 + (radius : ℚ) < threshold) :
    ∀ t ∈ Icc 0 (h : ℝ), ring.endpoint t initial cell < (threshold : ℝ) := by
  have strict : (center : ℝ) + (h : ℝ) * max (derivative : ℝ) 0 + (radius : ℝ) <
      (threshold : ℝ) := by exact_mod_cast separated
  apply ring.affine_cell_below source slope initial inherited cell (by positivity) initialBound
  rw [sourceWord, slopeWord]
  linarith

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.Ring.affineBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affineBudget

/-- info: 'Navier.Endpoint.Ring.affineRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affineRadius

/-- info: 'Navier.Endpoint.affineObservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.affineObservation

/-- info: 'Navier.Endpoint.Ring.affineBudget_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affineBudget_nonnegative

/-- info: 'Navier.Endpoint.Ring.affineBudget_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affineBudget_mono

/-- info: 'Navier.Endpoint.Ring.affine_trajectory_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_trajectory_error

/-- info: 'Navier.Endpoint.Ring.affine_trajectory_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_trajectory_bound

/-- info: 'Navier.Endpoint.affineObservation_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.affineObservation_distance

/-- info: 'Navier.Endpoint.affineObservation_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.affineObservation_path

/-- info: 'Navier.Endpoint.affineObservation_path_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.affineObservation_path_le_max

/-- info: 'Navier.Endpoint.Ring.affine_observation_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_observation_upper

/-- info: 'Navier.Endpoint.Ring.affine_observation_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_observation_below

/-- info: 'Navier.Endpoint.Ring.affine_cell_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_cell_upper

/-- info: 'Navier.Endpoint.Ring.affine_cell_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_cell_below

/-- info: 'Navier.Endpoint.Ring.affine_cell_below_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_cell_below_of_window

/-- info: 'Navier.Endpoint.Ring.affine_cell_below_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_cell_below_rational
