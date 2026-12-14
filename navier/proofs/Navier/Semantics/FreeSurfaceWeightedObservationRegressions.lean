import Navier.Semantics.FreeSurfaceWeightedObservationCoverage
import Navier.Semantics.FreeSurfaceWeightedCameraCompatibility
import Navier.Semantics.FreeSurfaceWeightedPointSlopeRegressions

/-! Atomic physical hits, fixed denominators and infinite weighted data. -/

namespace Navier.Semantics.FreeSurfaceWeightedObservationRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceModeIndex
open FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution FreeSurfaceWeightedSquareBand
open FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution
open FreeSurfaceWeightedObservationMeasure FreeSurfaceWeightedObservation
open FreeSurfaceWeightedPointSlopeRegressions
open scoped Topology ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def atom {a b : ℝ} (t : ℝ) (inside : t ∈ Icc a b) (x : Horizontal) : Observation Unit a b where
  original := Measure.dirac ()
  finite := inferInstance
  positive := by simp
  retained := Measure.dirac ()
  le_original := le_rfl
  time := fun _ => t
  hit := fun _ => x
  time_measurable := measurable_const
  hit_measurable := measurable_const
  time_inside := Eventually.of_forall (fun _ => inside)

def half {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} (o : Observation Ω a b) : Observation Ω a b :=
  { o with retained := (1 / 2 : ℝ≥0∞) • o.original
           le_original := by
             intro s
             rw [Measure.smul_apply, smul_eq_mul]
             exact mul_le_of_le_one_left bot_le (by norm_num) }

theorem fixed_spatial_atom {a b : ℝ} (t : ℝ) (inside : t ∈ Icc a b) (x : Horizontal) :
    (atom t inside x).mass = 1 ∧
      (atom t inside x).original {z | (atom t inside x).hit z = x} = 1 := by
  simp [atom, Observation.mass]

theorem old_camera_rejects_fixed_hit {a b : ℝ} (x : Horizontal) :
    ¬ ∃ c : FreeSurfaceCamera.Camera Unit a b, c.hit = fun _ => x := by
  rintro ⟨c, hit⟩
  have zero := FreeSurfaceCamera.spatial_atom_zero c x
  rw [hit] at zero
  have mass : c.original univ = 0 := by simpa only [Set.setOf_true] using zero
  have positive := c.positive
  rw [measureReal_def, mass, ENNReal.toReal_zero] at positive
  exact (lt_irrefl 0) positive

theorem half_and_zero_original_mass {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (o : Observation Ω a b) :
    (half o).mass = o.mass ∧ o.empty.mass = o.mass ∧
      (half o).fraction = 1 / 2 ∧ o.empty.fraction = 0 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [Observation.fraction, half, measureReal_ennreal_smul_apply,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    change ((1 / 2) * o.mass) / o.mass = 1 / 2
    field_simp [o.mass_pos.ne']
  · simp [Observation.fraction, Observation.empty]

theorem half_and_zero_errors {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (o : Observation Ω a b) (F : Ω → SlopeVector) :
    E1 (half o) F = E1 o.full F / 2 ∧ E2 (half o) F = E2 o.full F / 2 ∧
      E1 o.empty F = 0 ∧ E2 o.empty F = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [E1, half, Observation.full, integral_smul_measure, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, Observation.mass]
    ring
  · simp only [E2, half, Observation.full, integral_smul_measure, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, Observation.mass]
    ring
  · simp [E1, Observation.empty]
  · simp [E2, Observation.empty]

theorem atom_E2 {a b : ℝ} (t : ℝ) (inside : t ∈ Icc a b) (x : Horizontal)
    (F : Unit → SlopeVector) : E2 (atom t inside x) F = ‖F ()‖ ^ 2 := by
  simp [E2, atom, Observation.mass]

theorem splitE2_constants {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (o : Observation Ω a b) (v w : SlopeVector) :
    splitE2 o (fun _ => v) (fun _ => w) =
      o.fraction * ‖v - w‖ ^ 2 + (1 - o.fraction) * ‖v‖ ^ 2 := by
  simp only [splitE2, integral_const, smul_eq_mul, o.omitted_mass]
  unfold Observation.fraction
  field_simp [o.mass_pos.ne']

theorem splitE1_constants {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    (o : Observation Ω a b) (v w : SlopeVector) :
    splitE1 o (fun _ => v) (fun _ => w) =
      o.fraction * ‖v - w‖ + (1 - o.fraction) * ‖v‖ := by
  simp only [splitE1, integral_const, smul_eq_mul, o.omitted_mass]
  unfold Observation.fraction
  field_simp [o.mass_pos.ne']

theorem atomic_fractional_split :
    let o := atom (a := 0) (b := 2) 0 (by norm_num) (0 : Horizontal)
    let v : SlopeVector := WithLp.toLp 2 ![Real.sqrt 2, 0]
    splitE2 (half o) (fun _ => v) (fun _ => v) = 1 ∧
      splitE2 o.empty (fun _ => v) (fun _ => v) = 2 ∧
      splitE2 (half o) (fun _ => v) (fun _ => 0) = 2 ∧
      splitE2 o.empty (fun _ => v) (fun _ => 0) = 2 := by
  dsimp only
  simp only [splitE2_constants, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, sub_zero, (half_and_zero_original_mass _).2.2.1,
    (half_and_zero_original_mass _).2.2.2]
  norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt]

theorem literal_finiteGradient {Ω : Type*} [MeasurableSpace Ω] {p : Point} {a b : ℝ}
    {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (o : Observation Ω a b) (R : ℕ) (z : Ω) :
    finiteField solution o R z =
      finiteGradient p (squareBand R) (erase p (trace solution (o.time z))) (o.hit z) ∧
    finiteField solution o R z =
      pointSlope p (truncate (squareBand R) (trace solution (o.time z))) (o.hit z) :=
  ⟨rfl, finiteField_literal solution o R z⟩

theorem sampledSlope_atom_norm_sq {p : Point} {a b : ℝ} {f : Input p a b}
    {initial : State p} (solution : Solution f initial) (ordered : a < b)
    (t : ℝ) (inside : t ∈ Icc a b) (x : Horizontal) :
    ‖sampledSlope solution (atom t inside x) ordered‖ ^ 2 =
      ‖sampleField solution (atom t inside x) ()‖ ^ 2 := by
  have same := E2_class (atom t inside x)
    (sampleField_memLp solution (atom t inside x) ordered)
  rw [atom_E2] at same
  simpa only [sampledSlope, Observation.mass, atom, probReal_univ, div_one] using same.symm

theorem atomic_initial_nonzero (p : Point) :
    ∃ solution : Solution (FreeSurfaceWeightedRegressions.weightedPulseInput p)
        (weightedSingle p (xAxis 0) sinePhase),
      let o := atom (a := 0) (b := 2) 0 (by norm_num) 0
      sampleField solution o () = WithLp.toLp 2 ![Real.sqrt 2, 0] ∧
      E2 o (sampleField solution o) = 2 ∧
      ‖sampledSlope solution o (by norm_num)‖ ^ 2 = 2 ∧
      E2 (half o) (sampleField solution o) = 1 ∧
      MemLp (sampleField solution o) 2 o.original := by
  obtain ⟨solution, _, _, _⟩ := solution_exists p 0 2 (by norm_num)
    (FreeSurfaceWeightedRegressions.weightedPulseInput p) (weightedSingle p (xAxis 0) sinePhase)
  let o := atom (a := 0) (b := 2) 0 (by norm_num) 0
  have value : sampleField solution o () = WithLp.toLp 2 ![Real.sqrt 2, 0] := by
    change slopeTrace solution 0 0 = _
    rw [initial_slopeTrace, sine_origin]
  have energy : E2 o (sampleField solution o) = 2 := by
    rw [atom_E2, value]
    norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt]
  refine ⟨solution, value, energy, ?_, ?_, sampleField_memLp_original solution o (by norm_num)⟩
  · rw [sampledSlope_atom_norm_sq, value]
    norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt]
  · have halves := (half_and_zero_errors o (sampleField solution o)).2.1
    have full : o.full = o := rfl
    rw [full, energy] at halves
    norm_num at halves ⊢
    exact halves

theorem infinite_non_l1_atomic_observation (p : Point) :
    ∃ x : Horizontal, ∃ solution : Solution (FreeSurfaceWeightedRegressions.weightedPulseInput p)
        (FreeSurfaceWeightedRegressions.sineInitial p),
      let o := atom (a := 0) (b := 2) 0 (by norm_num) x
      ¬ Summable (fun i => ‖(FreeSurfaceWeightedRegressions.sineInitial p).scaled i‖) ∧
      sampleField solution o () ≠ 0 ∧
      MemLp (sampleField solution o) 2 o.original ∧
      (∀ R : ℕ, E2 o (tailField solution o R) ≤
        o.fraction * (4 / (p.1.surfaceTension * (1 + (R : ℝ) ^ 2))) *
          energyBudget (FreeSurfaceWeightedRegressions.weightedPulseInput p)
            (FreeSurfaceWeightedRegressions.sineInitial p)) := by
  obtain ⟨x, nonzero⟩ := infinite_height_has_point p
  obtain ⟨solution, _, _, _⟩ := solution_exists p 0 2 (by norm_num)
    (FreeSurfaceWeightedRegressions.weightedPulseInput p) (FreeSurfaceWeightedRegressions.sineInitial p)
  let o := atom (a := 0) (b := 2) 0 (by norm_num) x
  refine ⟨x, solution, FreeSurfaceWeightedRegressions.sineInitial_not_l1 p, ?_,
    sampleField_memLp_original solution o (by norm_num), fun R => E2_tail solution o (by norm_num) R⟩
  change slopeTrace solution 0 x ≠ 0
  rwa [initial_slopeTrace]

def unweighted_state_rejected (p : Point) (z : FreeSurfaceGlobalStateSpace.State p) :
    FreeSurfaceGlobalStateSpace.State p := by
  fail_if_success exact (show State p from z)
  exact z

def unweighted_solution_rejected {Ω : Type*} [MeasurableSpace Ω] {p : Point} {a b : ℝ}
    {f : FreeSurfaceGlobalTraction.Input p a b} {initial : FreeSurfaceGlobalStateSpace.State p}
    (_solution : FreeSurfaceGlobalEvolution.Solution f initial) (o : Observation Ω a b)
    (_ordered : a < b) : ℝ := by
  fail_if_success exact ‖sampledSlope _solution o _ordered‖
  exact o.mass

end
end Navier.Semantics.FreeSurfaceWeightedObservationRegressions
