import Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution
import Navier.Semantics.FreeSurfaceWeightedRegressions

/-! Exact normalization, domain separation, and nonvacuity controls for physical point slopes. -/

namespace Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace
open FreeSurfaceWeightedSquareBand FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution
open FreeSurfacePhysicalFourier FreeSurfaceWeightedEvolution
open scoped Topology ENNReal BigOperators RealInnerProductSpace BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem square_zero_and_counts : squareBand 0 = ∅ ∧ (squareBand 1).card = 4 ∧ (squareBand 2).card = 12 := by
  simp [squareBand_zero, squareBand_card]

theorem first_shell_members : xAxis 0 ∈ shell 0 ∧ yAxis 0 ∈ shell 0 ∧
    rightMode 0 (-1) ∈ shell 0 ∧ rightMode 0 1 ∈ shell 0 ∧ (shell 0).card = 4 := by
  norm_num [mem_shell, radius, xAxis, yAxis, rightMode, shell_card]

theorem telescoper_zero_and_one : shellMajorant 0 = reciprocal 0 - reciprocal 1 ∧
    shellMajorant 1 < reciprocal 1 - reciprocal 2 := by
  norm_num [shellMajorant, reciprocal]

theorem cutoff_constants (p : Point) : tailFactor p 0 = 4 / p.1.surfaceTension ∧
    tailFactor p 1 = 2 / p.1.surfaceTension ∧ tailFactor p 2 = 4 / (5 * p.1.surfaceTension) := by
  norm_num [tailFactor]
  ring_nf
  simp

/-- Neither a raw physical energy state nor stored encoded coordinates inhabit this trace domain. -/
def weighted_only (p : Point) (z : State p) : SlopeField := by
  fail_if_success exact pointSlope p z.scaled
  exact pointSlope p z

def unweighted_rejected (p : Point) (z : FreeSurfaceGlobalStateSpace.State p) : FreeSurfaceGlobalStateSpace.State p := by
  fail_if_success exact pointSlope p z
  exact z

def sinePhase : PhaseVector := WithLp.toLp 2 ![0, 1]
def cosinePhase : PhaseVector := WithLp.toLp 2 ![1, 0]

def physicalCell (p : Point) (i : Index) (a : PhaseVector) : X p (frequency i) :=
  energyState p (frequency i) 0 (heightScale p (frequency i) • a)

theorem physicalCell_height (p : Point) (i : Index) (a : PhaseVector) :
    physicalHeight p (frequency i) (physicalCell p i a) = a := by
  simp only [physicalCell, physicalHeight, smul_apply, heightEnergy_energyState, smul_smul]
  rw [inv_mul_cancel₀ (heightScale_pos p (frequency i)).ne', one_smul]

theorem physicalCell_velocity (p : Point) (i : Index) (a : PhaseVector) :
    velocity p (frequency i) (physicalCell p i a) = 0 := velocity_energyState _ _ _ _

theorem physicalCell_norm_sq (p : Point) (i : Index) (a : PhaseVector) :
    ‖physicalCell p i a‖ ^ 2 = restoringWeight p (frequency i) * ‖a‖ ^ 2 := by
  rw [physical_state_norm_sq, physicalCell_velocity, physicalCell_height, norm_zero, zero_pow (by decide), zero_add]

def weightedSingle (p : Point) (i : Index) (a : PhaseVector) : State p :=
  ⟨lp.single (E := fun j : Index => X p (frequency j)) 2 i (weight i • physicalCell p i a)⟩

theorem single_heightCoefficient (p : Point) (i j : Index) (a : PhaseVector) :
    heightCoefficient p j (weightedSingle p i a) = if j = i then a else 0 := by
  by_cases same : j = i
  · subst j
    rw [if_pos rfl, heightCoefficient_apply]
    change physicalHeight p (frequency i) ((weight i)⁻¹ •
      lp.single (E := fun j : Index => X p (frequency j)) 2 i (weight i • physicalCell p i a) i) = a
    rw [lp.single_apply_self, smul_smul, inv_mul_cancel₀ (weight_ne_zero i), one_smul]
    exact physicalCell_height p i a
  · rw [if_neg same, heightCoefficient_apply]
    change physicalHeight p (frequency j) ((weight j)⁻¹ •
      lp.single (E := fun j : Index => X p (frequency j)) 2 i (weight i • physicalCell p i a) j) = 0
    rw [lp.single_apply_ne _ _ _ same, smul_zero, map_zero]

theorem single_term (p : Point) (i j : Index) (a : PhaseVector) :
    term p (weightedSingle p i a) j = if j = i then modeField i a else 0 := by
  unfold term
  rw [single_heightCoefficient]
  split_ifs with same
  · subst j
    rfl
  · exact map_zero _

theorem single_pointSlope (p : Point) (i : Index) (a : PhaseVector) :
    pointSlope p (weightedSingle p i a) = modeField i a := by
  change (∑' j, term p (weightedSingle p i a) j) = _
  simp only [single_term, tsum_ite_eq]

theorem sine_origin (p : Point) :
    pointSlope p (weightedSingle p (xAxis 0) sinePhase) 0 = WithLp.toLp 2 ![Real.sqrt 2, 0] := by
  rw [single_pointSlope]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [modeField_apply, gradient, FreeSurfaceHorizontalRealization.slope,
    directionFactor, angle, sinePhase, xAxis]

def diagonal : Index := rightMode 0 1

theorem diagonal_origin (p : Point) :
    pointSlope p (weightedSingle p diagonal sinePhase) 0 = WithLp.toLp 2 ![Real.sqrt 2, Real.sqrt 2] := by
  rw [single_pointSlope]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [modeField_apply, gradient, FreeSurfaceHorizontalRealization.slope,
    directionFactor, angle, sinePhase, diagonal, rightMode]

theorem diagonal_origin_norm_sq (p : Point) :
    ‖pointSlope p (weightedSingle p diagonal sinePhase) 0‖ ^ 2 = 4 := by
  rw [diagonal_origin]
  norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt]

theorem cosine_quarter_turn (p : Point) :
    pointSlope p (weightedSingle p (xAxis 0) cosinePhase) ![Real.pi / 2, 0] =
      WithLp.toLp 2 ![-Real.sqrt 2, 0] := by
  rw [single_pointSlope]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [modeField_apply, gradient, FreeSurfaceHorizontalRealization.slope,
    directionFactor, angle, cosinePhase, xAxis]

theorem infinite_height_nonzero (p : Point) :
    pointSlope p (FreeSurfaceWeightedRegressions.sineInitial p) ≠ 0 := by
  intro zero
  have physical : slopeL2 p (erase p (FreeSurfaceWeightedRegressions.sineInitial p)) = 0 := by
    rw [← pointSlope_toL2, zero, map_zero]
  have coefficients : slopeCoefficients p (erase p (FreeSurfaceWeightedRegressions.sineInitial p)) = 0 := by
    apply slopeSynthesis.injective
    change slopeL2 p (erase p (FreeSurfaceWeightedRegressions.sineInitial p)) = slopeSynthesis 0
    simpa only [map_zero] using physical
  have mode := congrArg (fun a : lp (fun _ : Index => PhaseVector) 2 => a (xAxis 0)) coefficients
  simp only [slopeCoefficients_apply, lp.coeFn_zero, Pi.zero_apply, erase_apply] at mode
  have positive := FreeSurfaceWeightedRegressions.sineInitial_sine_positive p 0
  have nonzero : physicalHeight p (frequency (xAxis 0))
      (physicalCoordinate p (FreeSurfaceWeightedRegressions.sineInitial p) (xAxis 0)) ≠ 0 := by
    intro absent
    rw [absent] at positive
    simp at positive
  exact smul_ne_zero (waveNumber_pos (frequency (xAxis 0))).ne' nonzero mode

theorem infinite_height_has_point (p : Point) :
    ∃ x : Horizontal, pointSlope p (FreeSurfaceWeightedRegressions.sineInitial p) x ≠ 0 := by
  classical
  by_contra missing
  push Not at missing
  apply infinite_height_nonzero p
  apply BoundedContinuousFunction.ext
  intro x
  exact missing x

theorem infinite_non_l1_height_trace (p : Point) :
    ¬ Summable (fun i => ‖(FreeSurfaceWeightedRegressions.sineInitial p).scaled i‖) ∧
    Continuous (pointSlope p (FreeSurfaceWeightedRegressions.sineInitial p) : Horizontal → SlopeVector) ∧
    pointSlope p (FreeSurfaceWeightedRegressions.sineInitial p) ≠ 0 ∧
    IsPeriodicWeakGradient (heightL2 p (erase p (FreeSurfaceWeightedRegressions.sineInitial p)))
      (slopeToL2 (pointSlope p (FreeSurfaceWeightedRegressions.sineInitial p))) :=
  ⟨FreeSurfaceWeightedRegressions.sineInitial_not_l1 p,
    (pointSlope p (FreeSurfaceWeightedRegressions.sineInitial p)).continuous,
    infinite_height_nonzero p, pointSlope_is_weakGradient p _⟩

theorem infinite_height_point_evolution (p : Point) :
    ∃ solution : Solution (FreeSurfaceWeightedRegressions.weightedPulseInput p)
        (FreeSurfaceWeightedRegressions.sineInitial p),
      ContinuousOn (slopeTrace solution) (Icc (0 : ℝ) 2) ∧
      slopeTrace solution 0 = pointSlope p (FreeSurfaceWeightedRegressions.sineInitial p) ∧
      slopeTrace solution 0 ≠ 0 ∧
      (∀ R : ℕ, ∀ t ∈ Icc (0 : ℝ) 2,
        ‖slopeTrace solution t - pointSlope p (truncate (squareBand R) (trace solution t))‖ ^ 2 ≤
          tailFactor p R * energyBudget (FreeSurfaceWeightedRegressions.weightedPulseInput p)
            (FreeSurfaceWeightedRegressions.sineInitial p)) := by
  obtain ⟨solution, _, _, _⟩ := solution_exists p 0 2 (by norm_num)
    (FreeSurfaceWeightedRegressions.weightedPulseInput p) (FreeSurfaceWeightedRegressions.sineInitial p)
  refine ⟨solution, continuous_slopeTrace solution, initial_slopeTrace solution, ?_,
    fun R => uniform_slope_tail_sq (by norm_num) solution R⟩
  rw [initial_slopeTrace]
  exact infinite_height_nonzero p

end
end Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions
