import Navier.CyclicTail.RelaxationStepError
import Navier.CyclicTail.SwitchedRelaxation
import Navier.CyclicTail.FrequencyFloor

/-! The exact endpoint sees only total signed exposure. A grid need not
reproduce the pointwise amplitude history to control its final error. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open ContinuousLinearMap MeasureTheory Set

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

variable {M : Op} {m b ρ : ℝ}

/-- This applies also to the unconditional identity metric with negative rate. -/
theorem CommonMetric.endpoints (h : CommonMetric M m b ρ) (t a : ℝ)
    (ht : 0 ≤ t) (ha : |a| = 20) :
    ‖NormedSpace.exp (t • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * t)) :=
  semigroup_bound h.positive h.upper h.selfAdjoint h.scale h.dissipation ht ha.le

theorem exposure_floor (T A : ℝ) :
    ‖exposureFlow T A‖ ≤ Real.exp (-T + 103849 / 2000000 * |A|) := by
  have bound := exposureFlow_bound identity_metric.endpoints T A
  rw [div_one, Real.sqrt_one, one_mul] at bound
  convert bound using 2
  ring

/-- Differentiate with respect to the accumulated amplitude. The slope costs
‖K‖/6 times the largest certified gain between the two exposures. -/
theorem CommonMetric.exposure_error (h : CommonMetric M m b ρ) (hr : ρ ≤ 1) (T A B : ℝ) :
    ‖exposureFlow T A - exposureFlow T B‖ ≤
      4 / 3 * (Real.sqrt (b / m) * Real.exp (-T + (1 - ρ) * max |A| |B| / 20)) * |A - B| := by
  let R := max |A| |B|
  let f' (u : ℝ) := (-1 / 6 : ℝ) • (exposureFlow T u * drift)
  have der (u : ℝ) : HasDerivAt (exposureFlow T) (f' u) u := by
    have d := (hasDerivAt_exp_smul_const drift _).scomp u
      ((hasDerivAt_id' u).neg.div_const 6)
    refine (d.const_smul (Real.exp (-T))).congr_deriv ?_
    simp only [f', exposureFlow, smul_mul_assoc, Pi.neg_apply]
    rw [smul_comm]
  have bound (u : ℝ) (hu : u ∈ Icc (-R) R) :
      ‖f' u‖ ≤ 4 / 3 * (Real.sqrt (b / m) * Real.exp (-T + (1 - ρ) * R / 20)) := by
    have cap := (exposureFlow_bound h.endpoints T u).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (sub_nonneg.mpr hr)) (by norm_num))))
        (Real.sqrt_nonneg _))
    have prod := (norm_mul_le (exposureFlow T u) drift).trans
      (mul_le_mul cap DynamicMargin.drift_cap (norm_nonneg _) (by positivity))
    unfold f'
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith only [prod]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (der u).hasDerivWithinAt) bound (convex_Icc _ _)
    (abs_le.mp (le_max_right |A| |B|)) (abs_le.mp (le_max_left |A| |B|))

def gridTime (τ : ℕ → ℝ) (n : ℕ) : ℝ := 2 * ∑ j ∈ Finset.range n, τ j

def gridExposure (amp τ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 2 * τ j * amp j

theorem sampledFlow_eq (amp τ : ℕ → ℝ) (x : Lattice) (n : ℕ) :
    sampledFlow amp τ x n = exposureFlow (gridTime τ n) (gridExposure amp τ n) x := by
  induction n with
  | zero => simp [sampledFlow, gridTime, gridExposure, exposureFlow]
  | succ n ih =>
    rw [sampledFlow, ih, exposureFlow_const]
    change (exposureFlow _ _ * exposureFlow _ _) x = _
    rw [exposureFlow_add]
    simp only [gridTime, gridExposure, Finset.sum_range_succ, mul_add, add_comm]

/-- The exposure charge vanishes for a matching total, even with rapid
switching within a step. The amplitude cap applies only to the grid. -/
theorem CommonMetric.integrable_midpoint_error (h : CommonMetric M m b ρ) (hr : ρ ≤ 1)
    {n : ℕ} {proj : ℕ → Op} {amp τ : ℕ → ℝ} {u z : ℕ → Lattice}
    {a : ℝ → ℝ} {x : ℝ → Lattice}
    (ha : ∀ j < n, |amp j| ≤ 20) (ht : ∀ j < n, 0 ≤ τ j)
    (update : ∀ j < n, u (j + 1) = advance (proj j) ρ (τ j) (u j) (z j))
    (hi : IntervalIntegrable a volume 0 (gridTime τ n))
    (hx : AbsolutelyContinuousOnInterval x 0 (gridTime τ n))
    (ode : ∀ᵐ t, t ∈ uIcc 0 (gridTime τ n) → HasDerivAt x (-atAmplitude (a t) (x t)) t) :
    let T := gridTime τ n
    let A := gridExposure amp τ n
    let B := ∫ t in (0 : ℝ)..T, a t
    ‖u n - x T‖ ≤ Real.sqrt (b / m) * Real.exp (-(ρ * T)) *
        (‖u 0 - x 0‖ + ∑ j ∈ Finset.range n, Real.exp (ρ * gridTime τ j) *
          midpointDefect (proj j) ρ (amp j) (τ j) (u j) (z j)) +
      4 / 3 * (Real.sqrt (b / m) * Real.exp (-T + (1 - ρ) * max |A| |B| / 20)) *
        |A - B| * ‖x 0‖ := by
  intro T A B
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sampledFlow amp τ (x 0) n) _).trans
    (add_le_add ?_ ?_)
  · simpa only [T, gridTime, ← mul_assoc, mul_comm ρ 2] using h.midpoint_error (x 0) ha ht update
  · rw [sampledFlow_eq, integrable_eq hi hx ode, ← sub_apply]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (h.exposure_error hr T A B) (norm_nonneg _))

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.endpoints

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.exposure_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.exposure_floor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.exposure_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.exposure_error

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.sampledFlow_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.sampledFlow_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.CommonMetric.integrable_midpoint_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.CommonMetric.integrable_midpoint_error
