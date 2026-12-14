import Navier.Semantics.FreeSurfacePhysicalFourierWeakGradient
import Navier.Semantics.FreeSurfaceGlobalRegressions

/-! Infinite nonzero physical height data and a genuine weak trajectory with that initial state. -/

namespace Navier.Semantics.FreeSurfacePhysicalFourierRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceModeStateSpace
open FreeSurfaceGlobalStateSpace FreeSurfaceGlobalRegressions FreeSurfacePhysicalFourier
open scoped Topology ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def unitPhase : PhaseVector := EuclideanSpace.single 0 1

theorem unitPhase_norm : ‖unitPhase‖ = 1 := by simp [unitPhase]

def diagonal : Index := ⟨![1, 1], Or.inl (by decide)⟩

theorem diagonal_normalization :
    ‖heightMode diagonal unitPhase‖ ^ 2 = 1 ∧ ‖gradientL2 diagonal unitPhase‖ ^ 2 = 2 := by
  constructor
  · rw [(heightMode diagonal).norm_map, unitPhase_norm]
    norm_num
  · rw [← real_inner_self_eq_norm_sq, gradientL2_inner, if_pos rfl,
      real_inner_self_eq_norm_sq, unitPhase_norm, waveNumber_sq]
    norm_num [waveSquare, frequency, diagonal]

theorem pureHeight_norm (p : Point) (i : Index) (a : PhaseVector) :
    ‖energyState p (frequency i) 0 a‖ = ‖a‖ := by
  have h := FreeSurfaceModeStateSpace.state_norm_sq p (frequency i) (energyState p (frequency i) 0 a)
  change ‖energyState p (frequency i) 0 a‖ ^ 2 = ‖(0 : H p (frequency i))‖ ^ 2 + ‖a‖ ^ 2 at h
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  nlinarith [norm_nonneg (energyState p (frequency i) 0 a), norm_nonneg a]

def infiniteHeight (p : Point) : State p :=
  ofFamily (fun i => energyState p (frequency i) 0 (harmonic i • unitPhase)) (by
    simpa only [pureHeight_norm, norm_smul, unitPhase_norm, mul_one,
      Real.norm_eq_abs, sq_abs] using harmonic_squared_summable)

theorem infiniteHeight_coordinate_norm (p : Point) (i : Index) :
    ‖infiniteHeight p i‖ = harmonic i := by
  simp only [infiniteHeight, ofFamily_apply, pureHeight_norm, norm_smul, unitPhase_norm,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (harmonic_nonnegative i)]

theorem infiniteHeight_not_l1 (p : Point) : ¬Summable (fun i => ‖infiniteHeight p i‖) := by
  simpa only [infiniteHeight_coordinate_norm] using harmonic_not_summable

theorem infiniteHeight_physical (p : Point) (i : Index) :
    physicalHeight p (frequency i) (infiniteHeight p i) =
      ((heightScale p (frequency i))⁻¹ * harmonic i) • unitPhase := by
  change (heightScale p (frequency i))⁻¹ • (harmonic i • unitPhase) = _
  rw [smul_smul]

theorem infiniteHeight_nonzero_heights (p : Point) (n : ℕ) :
    physicalHeight p (frequency (xAxis n)) (infiniteHeight p (xAxis n)) ≠ 0 := by
  rw [infiniteHeight_physical, harmonic_xAxis]
  apply smul_ne_zero
  · exact mul_ne_zero (inv_ne_zero (heightScale_pos p (frequency (xAxis n))).ne') (by positivity)
  · apply norm_ne_zero_iff.mp
    rw [unitPhase_norm]
    norm_num

theorem infiniteHeight_field_nonzero (p : Point) : heightL2 p (infiniteHeight p) ≠ 0 := by
  intro zero
  have coefficients : heightCoefficients p (infiniteHeight p) = 0 := by
    apply heightSynthesis.injective
    change heightL2 p (infiniteHeight p) = heightSynthesis 0
    simpa only [map_zero] using zero
  have atMode := congrArg (fun z : lp (fun _ : Index => PhaseVector) 2 => z (xAxis 0)) coefficients
  simp only [heightCoefficients_apply, lp.coeFn_zero, Pi.zero_apply] at atMode
  exact infiniteHeight_nonzero_heights p 0 atMode

theorem infiniteHeight_slope_nonzero (p : Point) : slopeL2 p (infiniteHeight p) ≠ 0 := by
  intro zero
  have coefficients : slopeCoefficients p (infiniteHeight p) = 0 := by
    apply slopeSynthesis.injective
    change slopeL2 p (infiniteHeight p) = slopeSynthesis 0
    simpa only [map_zero] using zero
  have atMode := congrArg (fun z : lp (fun _ : Index => PhaseVector) 2 => z (xAxis 0)) coefficients
  simp only [slopeCoefficients_apply, lp.coeFn_zero, Pi.zero_apply] at atMode
  exact smul_ne_zero (waveNumber_pos (frequency (xAxis 0))).ne'
    (infiniteHeight_nonzero_heights p 0) atMode

theorem infinite_height_realized (p : Point) :
    (∀ n, physicalHeight p (frequency (xAxis n)) (infiniteHeight p (xAxis n)) ≠ 0) ∧
    ¬Summable (fun i => ‖infiniteHeight p i‖) ∧
    heightL2 p (infiniteHeight p) ≠ 0 ∧ slopeL2 p (infiniteHeight p) ≠ 0 ∧
    IsPeriodicWeakGradient (heightL2 p (infiniteHeight p)) (slopeL2 p (infiniteHeight p)) ∧
    (∫ z, heightL2 p (infiniteHeight p) z ∂area) = 0 ∧
    ‖slopeL2 p (infiniteHeight p)‖ ^ 2 ≤ ‖infiniteHeight p‖ ^ 2 / p.1.surfaceTension :=
  ⟨infiniteHeight_nonzero_heights p, infiniteHeight_not_l1 p, infiniteHeight_field_nonzero p,
    infiniteHeight_slope_nonzero p, slopeL2_is_weakGradient p _, heightL2_zero_mean p _,
    slopeL2_energy_bound p _⟩

def zeroInput (p : Point) : FreeSurfaceGlobalTraction.Input p 0 1 where
  normal := fun _ _ => 0
  longitudinal := fun _ _ => 0
  transverse := fun _ _ => 0
  normal_memL2 := fun _ => MemLp.zero
  longitudinal_memL2 := fun _ => MemLp.zero
  transverse_memL2 := fun _ => MemLp.zero
  budget_summable := by simp [FreeSurfaceModeTractionContinuous.tractionBudgetDensity]

theorem infinite_height_weak_evolution (p : Point) :
    ∃ solution : FreeSurfaceGlobalEvolution.Solution (zeroInput p) (infiniteHeight p),
      heightL2 p (solution.trace 0) ≠ 0 ∧ slopeL2 p (solution.trace 0) ≠ 0 ∧
      ContinuousOn (fun t => heightL2 p (solution.trace t)) (Icc 0 1) ∧
      ContinuousOn (fun t => slopeL2 p (solution.trace t)) (Icc 0 1) ∧
      ∀ t, IsPeriodicWeakGradient (heightL2 p (solution.trace t)) (slopeL2 p (solution.trace t)) := by
  obtain ⟨solution, _⟩ := FreeSurfaceGlobalEvolution.solution_exists p 0 1 (by norm_num)
    (zeroInput p) (infiniteHeight p)
  refine ⟨solution, ?_, ?_, solution_height_continuous solution,
    solution_slope_continuous solution, fun t => slopeL2_is_weakGradient p _⟩
  · rw [solution.initial_eq]
    exact infiniteHeight_field_nonzero p
  · rw [solution.initial_eq]
    exact infiniteHeight_slope_nonzero p

end
end Navier.Semantics.FreeSurfacePhysicalFourierRegressions
