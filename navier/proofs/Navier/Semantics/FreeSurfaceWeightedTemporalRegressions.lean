import Navier.Semantics.FreeSurfaceWeightedTemporalObservation
import Navier.Semantics.FreeSurfacePositiveParametersRegressions
import Navier.Semantics.FreeSurfaceModeContinuousKinematicsRegressions
import Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions
import Navier.Semantics.FreeSurfaceWeightedObservationRegressions

/-! Actual non-form startup motion, an invisible retained head, and original-mass controls. -/

namespace Navier.Semantics.FreeSurfaceWeightedTemporalRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution FreeSurfaceWeightedEnergy
open FreeSurfaceWeightedSquareBand FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution
open FreeSurfaceWeightedTemporal FreeSurfaceModeTemporalBounds FreeSurfaceModeTractionContinuous
open FreeSurfaceModeContinuousKinematicsRegressions FreeSurfacePositiveParametersRegressions
open FreeSurfaceWeightedTemporalObservation FreeSurfaceWeightedObservation FreeSurfaceWeightedObservationMeasure
open FreeSurfacePhysicalFourier
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable section

def zeroInput (p : Point) (a b : ℝ) : Input p a b where
  normal := fun _ _ => 0
  longitudinal := fun _ _ => 0
  transverse := fun _ _ => 0
  normal_memL2 := fun _ => memLp_const _
  longitudinal_memL2 := fun _ => memLp_const _
  transverse_memL2 := fun _ => memLp_const _
  budget_summable := by simp only [tractionBudgetDensity, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_add, zero_div, mul_zero, integral_zero]; exact summable_zero

def movingInitial (p : Point) (i : Index) : State p :=
  ⟨lp.single (E := fun j : Index => X p (frequency j)) 2 i
    (weight i • roughMovingInitial p (frequency i))⟩

theorem movingInitial_self (p : Point) (i : Index) :
    physicalCoordinate p (movingInitial p i) i = roughMovingInitial p (frequency i) := by
  simp only [physicalCoordinate, movingInitial, lp.single_apply_self, smul_smul,
    inv_mul_cancel₀ (weight_ne_zero i), one_smul]

theorem movingInitial_other (p : Point) (i j : Index) (different : j ≠ i) :
    (movingInitial p i).scaled j = 0 := by
  exact lp.single_apply_ne _ _ _ different

theorem startup_derivative (p : Point) (i : Index)
    (solution : Solution (zeroInput p 0 1) (movingInitial p i)) :
    HasDerivWithinAt (fun t => heightCoefficient p i (trace solution t))
      bothMovingPhases (Icc (0 : ℝ) 1) 0 := by
  have derivative := heightCoefficient_hasDerivWithinAt solution (by norm_num : (0 : ℝ) < 1)
    i 0 (by constructor <;> norm_num)
  have initial : trace solution 0 = movingInitial p i := congrArg State.mk solution.scaled.initial_eq
  simpa only [initial, movingInitial_self, roughMovingInitial_normal_trace] using derivative

theorem startup_not_form (p : Point) (i : Index)
    (solution : Solution (zeroInput p 0 1) (movingInitial p i)) :
    ∀ w : W p (frequency i), stateInclusion p (frequency i) w ≠
      physicalCoordinate p (trace solution 0) i := by
  have initial : trace solution 0 = movingInitial p i := congrArg State.mk solution.scaled.initial_eq
  rw [initial, movingInitial_self]
  exact roughMovingInitial_not_form p (frequency i)

theorem omitted_coordinate_zero (p : Point) (i j : Index) (different : j ≠ i)
    (solution : Solution (zeroInput p 0 1) (movingInitial p i))
    (t : ℝ) (inside : t ∈ Icc (0 : ℝ) 1) :
    physicalCoordinate p (trace solution t) j = 0 := by
  have bound := FreeSurfaceGlobalEvolution.uniform_coordinate_bound
    (by norm_num : (0 : ℝ) < 1) solution.scaled t inside j
  have budgetZero : FreeSurfaceGlobalEvolution.stateBudget
      (scaledInput (zeroInput p 0 1)) (movingInitial p i).scaled j = 0 := by
    simp only [FreeSurfaceGlobalEvolution.stateBudget, movingInitial_other p i j different,
      norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add,
      FreeSurfaceGlobalTraction.integratedBudget, FreeSurfaceGlobalTraction.budgetDensity,
      scaledInput, zeroInput, smul_zero, tractionBudgetDensity, zero_add, zero_div, integral_zero]
  rw [budgetZero] at bound
  have coordinateZero : solution.scaled.trace t j = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (solution.scaled.trace t j)])
  change (weight j)⁻¹ • solution.scaled.trace t j = 0
  rw [coordinateZero, smul_zero]

theorem omitted_head_zero (p : Point) (R : ℕ)
    (solution : Solution (zeroInput p 0 1) (movingInitial p (xAxis R))) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      pointSlope p (truncate (squareBand R) (trace solution t)) = 0 := by
  intro t ht
  rw [pointSlope_truncate]
  apply Finset.sum_eq_zero
  intro j hj
  have different : j ≠ xAxis R := by
    intro same
    rw [same, mem_squareBand] at hj
    norm_num [FreeSurfaceWeightedSquareBand.radius, xAxis] at hj
    omega
  have coordinateZero := omitted_coordinate_zero p (xAxis R) j different solution t ht
  simp only [term, heightCoefficient_apply, coordinateZero, map_zero]

theorem zero_slope_zero_height (p : Point) (z : State p) (zero : pointSlope p z = 0) (i : Index) :
    heightCoefficient p i z = 0 := by
  have physical : slopeL2 p (erase p z) = 0 := by rw [← pointSlope_toL2, zero, map_zero]
  have coefficients : slopeCoefficients p (erase p z) = 0 := by
    apply slopeSynthesis.injective
    change slopeL2 p (erase p z) = slopeSynthesis 0
    simpa only [map_zero] using physical
  have mode := congrArg (fun a : lp (fun _ : Index => PhaseVector) 2 => a i) coefficients
  simp only [slopeCoefficients_apply, lp.coeFn_zero, Pi.zero_apply, erase_apply] at mode
  exact (smul_eq_zero.mp mode).resolve_left (waveNumber_pos (frequency i)).ne'

/-- A cutoff that sees an identically zero head still misses actual nonzero surface motion. -/
theorem omitted_tail_moves (p : Point) (R : ℕ)
    (solution : Solution (zeroInput p 0 1) (movingInitial p (xAxis R))) :
    ¬ (∀ t ∈ Icc (0 : ℝ) 1, slopeTrace solution t = slopeTrace solution 0) := by
  intro stationary
  have sameHeight : ∀ t ∈ Icc (0 : ℝ) 1,
      heightCoefficient p (xAxis R) (trace solution t) =
        heightCoefficient p (xAxis R) (trace solution 0) := by
    intro t ht
    have zero : pointSlope p (trace solution t - trace solution 0) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (stationary t ht)
    have coefficient := zero_slope_zero_height p _ zero (xAxis R)
    rw [map_sub] at coefficient
    exact sub_eq_zero.mp coefficient
  have constantDerivative : HasDerivWithinAt
      (fun t => heightCoefficient p (xAxis R) (trace solution t)) 0 (Icc (0 : ℝ) 1) 0 :=
    (hasDerivWithinAt_const 0 (Icc (0 : ℝ) 1)
      (heightCoefficient p (xAxis R) (trace solution 0))).congr_of_mem
      (fun t ht => sameHeight t ht) (by constructor <;> norm_num)
  exact bothMovingPhases_nonzero (UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1)
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 (by constructor <;> norm_num))
    (startup_derivative p (xAxis R) solution) constantDerivative)

/-- This physical witness is outside native admission and has both moving phases at startup. -/
theorem water_startup_and_omitted_tail (R : ℕ) :
    ¬FreeSurfacePhysical.InBox waterPoint.1 ∧ bothMovingPhases ≠ 0 ∧
      ∃ solution : Solution (zeroInput waterPoint 0 1) (movingInitial waterPoint (xAxis R)),
        HasDerivWithinAt (fun t => heightCoefficient waterPoint (xAxis R) (trace solution t))
          bothMovingPhases (Icc (0 : ℝ) 1) 0 ∧
        (∀ w : W waterPoint (frequency (xAxis R)), stateInclusion waterPoint (frequency (xAxis R)) w ≠
          physicalCoordinate waterPoint (trace solution 0) (xAxis R)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, pointSlope waterPoint (truncate (squareBand R) (trace solution t)) = 0) ∧
        ¬ (∀ t ∈ Icc (0 : ℝ) 1, slopeTrace solution t = slopeTrace solution 0) := by
  obtain ⟨solution, _, _, _⟩ := solution_exists waterPoint 0 1 (by norm_num)
    (zeroInput waterPoint 0 1) (movingInitial waterPoint (xAxis R))
  exact ⟨water_outside_native_box, bothMovingPhases_nonzero, solution,
    startup_derivative _ _ solution, startup_not_form _ _ solution,
    omitted_head_zero _ _ solution, omitted_tail_moves _ _ solution⟩

theorem same_and_reversed_radius {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (R : ℕ) (s t : ℝ) :
    radius solution R s s = 0 ∧ radius solution R s t = radius solution R t s :=
  ⟨radius_self solution R s, radius_symm solution R s t⟩

theorem zero_budget_static (p : Point) (solution : Solution (zeroInput p 0 1) 0)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    slopeTrace solution t = slopeTrace solution s := by
  have energy : energyBudget (zeroInput p 0 1) 0 = 0 := by
    simp [energyBudget, budgetDensity, zeroInput, tractionBudgetDensity]
  have dissipationBound := intervalDissipation_le_energyBudget solution (by norm_num : (0 : ℝ) < 1) hs ht
  rw [energy] at dissipationBound
  have bound := slope_increment_le_enclosure solution (by norm_num : (0 : ℝ) < 1) 1 (by norm_num)
    hs ht energy.le dissipationBound
  simp only [mul_zero, Real.sqrt_zero, zero_mul, add_zero] at bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))

theorem partial_original_mass {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (ordered : a < b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (R : ℕ) (positive : 1 ≤ R)
    (x : FreeSurfaceHorizontalRealization.Horizontal) :
    let o := FreeSurfaceWeightedObservationRegressions.half
      (FreeSurfaceWeightedObservationRegressions.atom s hs x)
    o.mass = 1 ∧ o.fraction = 1 / 2 ∧
      E1 o (fixedHitIncrement solution o s t) ≤ (1 / 2 : ℝ) * radius solution R s t := by
  intro o
  have mass : o.mass = 1 := by simp [o, FreeSurfaceWeightedObservationRegressions.half,
    FreeSurfaceWeightedObservationRegressions.atom, Observation.mass]
  have fraction : o.fraction = 1 / 2 := by norm_num [o, Observation.fraction,
    FreeSurfaceWeightedObservationRegressions.half, FreeSurfaceWeightedObservationRegressions.atom, Observation.mass]
  exact ⟨mass, fraction, by simpa only [fraction] using fixedHit_E1 solution o ordered R positive hs ht⟩

end
end Navier.Semantics.FreeSurfaceWeightedTemporalRegressions
