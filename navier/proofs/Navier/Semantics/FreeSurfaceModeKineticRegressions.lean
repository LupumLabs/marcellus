import Navier.Semantics.FreeSurfaceModeKineticHeight
import Navier.Semantics.FreeSurfaceModeTractionRegressions

/-! Frequency/density scaling, raw-cosine normalization, conditional projection,
and the actual from-rest and exact-candidate limits of the mixed estimate. -/

namespace Navier.Semantics.FreeSurfaceModeKineticRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeTractionRegressions FreeSurfaceModeFamilyRegressions
open FreeSurfaceModeStateSpaceRegressions FreeSurfaceModeKineticTrace FreeSurfaceModeKineticStability
open FreeSurfaceModeKineticCandidate FreeSurfaceModeKineticHeight
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable section

def doubleY : Frequency := ⟨![0, 2], by
  intro zero
  have second := congrFun zero 1
  norm_num at second⟩

theorem doubleY_waveNumber : waveNumber doubleY = 2 := by
  norm_num [waveNumber, waveSquare, doubleY]

/-- Unit raw Cartesian cosine has modal phase amplitude 1/sqrt(2). -/
def rawCosine : PhaseVector := (Real.sqrt 2)⁻¹ • cosinePhase

theorem rawCosine_norm_sq : ‖rawCosine‖ ^ 2 = 1 / 2 := by
  have basis : ‖cosinePhase‖ ^ 2 = 1 := by
    norm_num [PiLp.norm_sq_eq_of_L2, cosinePhase, Fin.sum_univ_two]
  rw [rawCosine, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, basis, mul_one, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem raw_two_direction_force_bound :
    ‖normalKineticInsert nominalPoint unitX rawCosine‖ ^ 2 +
      ‖normalKineticInsert nominalPoint doubleY rawCosine‖ ^ 2 ≤ 3 / 2 := by
  have first := normalKineticInsert_norm_sq_le nominalPoint unitX rawCosine
  have second := normalKineticInsert_norm_sq_le nominalPoint doubleY rawCosine
  rw [unitX_waveNumber, rawCosine_norm_sq] at first
  rw [doubleY_waveNumber, rawCosine_norm_sq] at second
  norm_num [nominalPoint] at first second
  nlinarith [norm_nonneg (normalKineticInsert nominalPoint doubleY rawCosine)]

/-- Capture is subtracted only after the caller proves both actual mass
orthogonalities. No six-span capture value is supplied by this regression. -/
theorem raw_two_direction_projection_bound
    (v : H nominalPoint unitX) (w : H nominalPoint doubleY)
    (orthogonalX : inner ℝ (normalKineticInsert nominalPoint unitX rawCosine - v) v = 0)
    (orthogonalY : inner ℝ (normalKineticInsert nominalPoint doubleY rawCosine - w) w = 0) :
    ‖normalKineticInsert nominalPoint unitX rawCosine - v‖ ^ 2 +
      ‖normalKineticInsert nominalPoint doubleY rawCosine - w‖ ^ 2 ≤
        3 / 2 - (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have first := normal_projection_residual_norm_sq_le nominalPoint unitX rawCosine v orthogonalX
  have second := normal_projection_residual_norm_sq_le nominalPoint doubleY rawCosine w orthogonalY
  rw [unitX_waveNumber, rawCosine_norm_sq] at first
  rw [doubleY_waveNumber, rawCosine_norm_sq] at second
  norm_num [nominalPoint] at first second
  linarith

theorem nonunit_depth_and_frequency
    (v : H nonunitDepthPoint doubleY) :
    ‖normalTrace nonunitDepthPoint doubleY v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 ∧
      ‖normalTrace nonunitDepthPoint doubleY v‖ ^ 2 ≤ (201 / 50 : ℝ) * ‖v‖ ^ 2 := by
  have first := normalTrace_norm_sq_le nonunitDepthPoint doubleY v
  have second := normalTrace_depth_norm_sq_le nonunitDepthPoint doubleY v
  rw [doubleY_waveNumber] at first second
  norm_num [nonunitDepthPoint] at first second
  exact ⟨first, second⟩

/-- A constant actual normal load from rest has a quadratic physical-height
upper bound. It is not a positive signal or monotone-work assertion. -/
theorem normal_from_rest_height_upper (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    (n : PhaseVector) {u : ℝ → W p k} (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (fun _ => normalLoad p k n) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (initial : U a = 0) :
    ∀ t ∈ Icc a b, ‖physicalHeight p k (U t)‖ ≤
      (waveNumber k / p.1.density) * ‖n‖ * (t - a) ^ 2 / 2 := by
  have weakMixed : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (mixedLoad p k (fun _ => normalKineticInsert p k n) (fun _ => 0)) u) := by
    have sameLoads : (fun _ : ℝ => normalLoad p k n) =
        mixedLoad p k (fun _ => normalKineticInsert p k n) (fun _ => 0) := by
      funext x
      simp only [mixedLoad, add_zero, normalLoad_eq_kineticLoad]
    rw [← sameLoads]
    exact weak
  have derivative : ∀ t, HasDerivAt (fun _ : ℝ => (0 : W p k)) 0 t :=
    fun t => hasDerivAt_const t (0 : W p k)
  have kinematic : ∀ t : ℝ, formPhysicalHeight p k (0 : W p k) =
      normalVelocityTrace p k (formVelocity p k (0 : W p k)) := by
    intro t
    simp only [map_zero]
  have state := reference_candidate_height_polynomial p k ordered U (fun _ => 0) (fun _ => 0)
    (delta := ‖normalKineticInsert p k n‖) (A := 0) (B := 0)
    hu (memLp_const (normalKineticInsert p k n)) (memLp_const (0 : StrongDual ℝ (V p k)))
    weakMixed continuousU aeU derivative continuous_const kinematic (norm_nonneg _) le_rfl le_rfl
    (fun _ _ => by simp only [kineticResidual, map_zero, sub_zero]; exact le_rfl)
    (fun _ _ => by simp only [formResidual, map_zero, sub_zero, norm_zero, zero_mul, zero_add]; exact le_rfl)
  have root := Real.sq_sqrt (div_nonneg (waveNumber_pos k).le p.2.density.le)
  have forceBound : ‖normalKineticInsert p k n‖ ≤ Real.sqrt (waveNumber k / p.1.density) * ‖n‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, root]
    exact normalKineticInsert_norm_sq_le p k n
  intro t ht
  have bound : ‖physicalHeight p k (U t)‖ ≤ Real.sqrt (waveNumber k / p.1.density) *
      (‖normalKineticInsert p k n‖ * (t - a) ^ 2 / 2) := by
    simpa only [initial, map_zero, sub_zero, norm_zero, zero_pow, zero_mul, mul_zero,
      zero_div, add_zero, zero_add] using state t ht
  calc
    _ ≤ _ := bound
    _ ≤ Real.sqrt (waveNumber k / p.1.density) *
        ((Real.sqrt (waveNumber k / p.1.density) * ‖n‖) * (t - a) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right forceBound (sq_nonneg _)) (by norm_num))
        (Real.sqrt_nonneg _)
    _ = (Real.sqrt (waveNumber k / p.1.density)) ^ 2 * ‖n‖ * (t - a) ^ 2 / 2 := by ring
    _ = _ := by rw [root]

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (continuous : Continuous f) (a b : ℝ) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨D, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  refine (memLp_const D).mono' continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact bound x hx

/-- An exactly loaded candidate is recovered from its own initial state. A
different initial state is deliberately not covered by this zero-error control. -/
theorem exact_candidate_recovered (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {u : ℝ → W p k} (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (candidateLoad p k C dC) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    (initial : U a = stateInclusion p k (C a)) :
    EqOn U (fun t => stateInclusion p k (C t)) (Icc a b) := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hh := (candidateAcceleration p k).comp_memLp' (continuous_memL2 dC continuousDC a b)
  have hr := (candidateMomentum p k).comp_memLp' (continuous_memL2 C continuousC a b)
  have bound := reference_candidate_state_bound p k ordered U C dC hu hh hr weak continuousU aeU
    derivative continuousDC kinematic a (left_mem_Icc.mpr ordered.le)
  intro t ht
  have zeroBound : ‖U t - stateInclusion p k (C t)‖ ≤ 0 := by
    simpa [Function.comp_apply, initial, kineticResidual, formResidual] using bound t ht ht.1
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm zeroBound (norm_nonneg _)))

end
end Navier.Semantics.FreeSurfaceModeKineticRegressions
