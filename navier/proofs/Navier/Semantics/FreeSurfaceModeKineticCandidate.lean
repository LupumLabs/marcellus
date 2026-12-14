import Navier.Semantics.FreeSurfaceModeKineticStability
import Navier.Semantics.FreeSurfaceModeContinuousKinematics

/-! Residual subtraction for a smooth, exactly kinematic candidate and the
original admitted linear reference. No candidate error estimate is a premise. -/

namespace Navier.Semantics.FreeSurfaceModeKineticCandidate

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceModeKineticTrace FreeSurfaceModeKineticStability
open FreeSurfaceModeContinuousKinematics
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (continuous : Continuous f) (a b : ℝ) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  refine (memLp_const C).mono' (continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem classical_weak_identity (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    (C dC : ℝ → W p k) (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC) :
    HasWeakTimeDerivative p k a b C (fun t => formPivot p k (dC t)) := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro theta smooth _ support
  have atA : theta a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : theta b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have first : Continuous (fun t => deriv theta t • formPivot p k (C t)) :=
    (smooth.continuous_deriv (by norm_num)).smul ((formPivot p k).continuous.comp continuousC)
  have second : Continuous (fun t => theta t • formPivot p k (dC t)) :=
    smooth.continuous.smul ((formPivot p k).continuous.comp continuousDC)
  have productDerivative (t : ℝ) : HasDerivAt (fun s => theta s • formPivot p k (C s))
      (deriv theta t • formPivot p k (C t) + theta t • formPivot p k (dC t)) t := by
    have d := ((smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).smul
      ((formPivot p k).hasFDerivAt.comp_hasDerivAt t (derivative t))
    change HasDerivAt (fun s => theta s • formPivot p k (C s))
      (theta t • formPivot p k (dC t) + deriv theta t • formPivot p k (C t)) t at d
    simpa only [add_comm] using d
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc a b) => productDerivative t) ((first.add second).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (first.intervalIntegrable a b) (second.intervalIntegrable a b)] at ftc
  simp only [atA, atB, zero_smul, sub_self] at ftc
  apply eq_neg_iff_add_eq_zero.mpr
  change (∫ t in Icc a b, deriv theta t • formPivot p k (C t)) +
    (∫ t in Icc a b, theta t • formPivot p k (dC t)) = 0
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ordered.le] using ftc

def candidateAcceleration (p : Point) (k : Frequency) : W p k →L[ℝ] H p k :=
  (inclusion p k).comp (formVelocity p k)

def candidateMomentum (p : Point) (k : Frequency) : W p k →L[ℝ] StrongDual ℝ (V p k) :=
  ((InnerProductSpace.toDual ℝ (V p k)).toContinuousLinearEquiv.toContinuousLinearMap.comp (formVelocity p k) :
    W p k →L[ℝ] StrongDual ℝ (V p k)) +
    (normalLoad p k).comp (restoringWeight p k • formPhysicalHeight p k)

theorem candidateMomentum_apply (p : Point) (k : Frequency) (C : W p k) (v : V p k) :
    candidateMomentum p k C v = inner ℝ (formVelocity p k C) v +
      inner ℝ (restoringWeight p k • formPhysicalHeight p k C) (normalVelocityTrace p k v) := rfl

def candidateLoad (p : Point) (k : Frequency) (C dC : ℝ → W p k) : ℝ → StrongDual ℝ (V p k) :=
  mixedLoad p k (fun t => candidateAcceleration p k (dC t)) (fun t => candidateMomentum p k (C t))

def kineticResidual (p : Point) (k : Frequency) (h : ℝ → H p k) (dC : ℝ → W p k) : ℝ → H p k :=
  fun t => h t - candidateAcceleration p k (dC t)

def formResidual (p : Point) (k : Frequency) (r : ℝ → StrongDual ℝ (V p k))
    (C : ℝ → W p k) : ℝ → StrongDual ℝ (V p k) :=
  fun t => r t - candidateMomentum p k (C t)

theorem stateInclusion_physicalHeight (p : Point) (k : Frequency) (C : W p k) :
    physicalHeight p k (stateInclusion p k C) = formPhysicalHeight p k C := rfl

/-- Exact kinematics cancels the height-dual channel in the classical balance. -/
theorem candidate_balance (p : Point) (k : Frequency) (C dC : ℝ → W p k) (t : ℝ)
    (kinematic : formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t))) :
    formPivot p k (dC t) + coupledForm p k (C t) = momentumInsert p k (candidateLoad p k C dC t) := by
  have scale (w : W p k) : heightScale p k • formPhysicalHeight p k w = formHeightEnergy p k w := by
    change heightScale p k • ((heightScale p k)⁻¹ • formHeightEnergy p k w) = _
    rw [smul_smul, mul_inv_cancel₀ (heightScale_pos p k).ne', one_smul]
  have rate : formHeightEnergy p k (dC t) =
      energyNormalTrace p k (inclusion p k (formVelocity p k (C t))) := by
    rw [← scale, kinematic, normalVelocityTrace_inclusion]
    rfl
  have restoring (v : V p k) :
      inner ℝ (formHeightEnergy p k (C t)) (energyNormalTrace p k (inclusion p k v)) =
        inner ℝ (restoringWeight p k • formPhysicalHeight p k (C t))
          (normalTrace p k (inclusion p k v)) := by
    change inner ℝ (formHeightEnergy p k (C t))
      (heightScale p k • normalTrace p k (inclusion p k v)) =
        inner ℝ (restoringWeight p k •
          ((heightScale p k)⁻¹ • formHeightEnergy p k (C t)))
          (normalTrace p k (inclusion p k v))
    rw [inner_smul_right, real_inner_smul_left, real_inner_smul_left, ← heightScale_sq]
    field_simp [(heightScale_pos p k).ne']
  ext w
  simp only [add_apply, FreeSurfaceModeWeakEnergy.formPivot_apply, coupledForm_apply,
    state_inner, stateInclusion_velocity, stateInclusion_heightEnergy, momentumInsert_apply,
    candidateLoad, mixedLoad, candidateAcceleration, ContinuousLinearMap.comp_apply,
    kineticLoad_apply, candidateMomentum_apply, normalVelocityTrace_inclusion]
  rw [rate, restoring]
  ring

theorem reference_candidate_state_bound (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)}
    (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (mixedLoad p k h r) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t))) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - stateInclusion p k (C t)‖ ≤
        Real.sqrt (‖U s - stateInclusion p k (C s)‖ ^ 2 +
          (1 / 2 : ℝ) * ∫ x in s..t, ‖formResidual p k r C x‖ ^ 2) +
            ∫ x in s..t, ‖kineticResidual p k h dC x‖ := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have hC := continuous_memL2 C continuousC a b
  have hDC := continuous_memL2 dC continuousDC a b
  have hAcceleration := (candidateAcceleration p k).comp_memLp' hDC
  have hMomentum := (candidateMomentum p k).comp_memLp' hC
  have hLoad := mixedLoad_memL2 p k hAcceleration hMomentum
  have weakC := classical_weak_identity p k ordered C dC derivative continuousDC
  have rhs : (fun t => formPivot p k (dC t)) = evolutionRhs p k (candidateLoad p k C dC) C := by
    funext t
    have balance := candidate_balance p k C dC t (kinematic t)
    exact eq_sub_of_add_eq balance
  rw [rhs] at weakC
  have difference := FreeSurfaceModeWeakUniqueness.different_forcing_difference p k a b
    (f := mixedLoad p k h r) (g := candidateLoad p k C dC)
    (mixedLoad_memL2 p k hh hr) hLoad hu hC weak weakC
  have loads : mixedLoad p k h r - candidateLoad p k C dC =
      mixedLoad p k (kineticResidual p k h dC) (formResidual p k r C) := by
    funext t
    simp only [Pi.sub_apply, mixedLoad, candidateLoad, kineticResidual, formResidual, map_sub]
    abel
  rw [loads] at difference
  have represents : (fun t => U t - stateInclusion p k (C t)) =ᵐ[timeMeasure a b]
      fun t => stateInclusion p k ((u - C) t) := by
    filter_upwards [aeU] with t ht
    simp only [Pi.sub_apply, map_sub, ht]
  exact mixed_forcing_state_bound p k ordered (fun t => U t - stateInclusion p k (C t))
    (hu.sub hC) (hh.sub hAcceleration) (hr.sub hMomentum) difference
    (continuousU.sub ((stateInclusion p k).continuous.comp continuousC).continuousOn) represents

/-- The extra time integral controls physical height, rather than applying a
state-energy height projection at the final endpoint. -/
theorem reference_candidate_height_integral (p : Point) (k : Frequency) {a b : ℝ}
    {u : ℝ → W p k} {f : ℝ → StrongDual ℝ (V p k)}
    (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t))) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖physicalHeight p k (U t) - formPhysicalHeight p k (C t)‖ ≤
        ‖physicalHeight p k (U s) - formPhysicalHeight p k (C s)‖ +
          Real.sqrt (waveNumber k / p.1.density) *
            ∫ x in s..t, ‖velocity p k (U x) - candidateAcceleration p k (C x)‖ := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  intro s hs t ht order
  have reference := integrated_physicalHeight p k U hf hu weak continuousU aeU s hs t ht
  have candidateDerivative (x : ℝ) : HasDerivAt (fun y => formPhysicalHeight p k (C y))
      (normalTrace p k (candidateAcceleration p k (C x))) x := by
    have d := (formPhysicalHeight p k).hasFDerivAt.comp_hasDerivAt x (derivative x)
    rw [kinematic x, normalVelocityTrace_inclusion] at d
    exact d
  have candidateContinuous : Continuous (fun x => normalTrace p k (candidateAcceleration p k (C x))) :=
    (normalTrace p k).continuous.comp ((candidateAcceleration p k).continuous.comp continuousC)
  have candidate := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc s t) => candidateDerivative x) (candidateContinuous.intervalIntegrable s t)
  have velocityContinuous : ContinuousOn
      (fun x => velocity p k (U x) - candidateAcceleration p k (C x)) (Icc s t) :=
    (((velocity p k).continuous.comp_continuousOn continuousU).sub
      ((candidateAcceleration p k).continuous.comp continuousC).continuousOn).mono (Icc_subset_Icc hs.1 ht.2)
  have traceContinuous := (normalTrace p k).continuous.comp_continuousOn velocityContinuous
  have traceIntegrable := traceContinuous.intervalIntegrable_of_Icc (μ := volume) order
  have difference : physicalHeight p k (U t) - formPhysicalHeight p k (C t) =
      (physicalHeight p k (U s) - formPhysicalHeight p k (C s)) +
        ∫ x in s..t, normalTrace p k (velocity p k (U x) - candidateAcceleration p k (C x)) := by
    simp_rw [map_sub]
    have referenceIntegrable : IntervalIntegrable
        (fun x => normalTrace p k (velocity p k (U x))) volume s t :=
      (((normalTrace p k).continuous.comp_continuousOn
        ((velocity p k).continuous.comp_continuousOn continuousU)).mono
          (uIcc_subset_Icc hs ht)).intervalIntegrable
    rw [intervalIntegral.integral_sub referenceIntegrable
      (candidateContinuous.intervalIntegrable s t), candidate, ← reference]
    abel
  rw [difference]
  have integrated := intervalIntegral.integral_mono_on order
    traceIntegrable.norm
    ((velocityContinuous.norm.intervalIntegrable_of_Icc order).const_mul
      (Real.sqrt (waveNumber k / p.1.density)))
    (fun x _ => normalTrace_norm_le p k (velocity p k (U x) - candidateAcceleration p k (C x)))
  rw [intervalIntegral.integral_const_mul] at integrated
  have normIntegral :
      ‖∫ x in s..t, normalTrace p k (velocity p k (U x) - candidateAcceleration p k (C x))‖ ≤
        ∫ x in s..t, ‖normalTrace p k (velocity p k (U x) - candidateAcceleration p k (C x))‖ :=
    intervalIntegral.norm_integral_le_integral_norm order
  calc
    _ ≤ ‖physicalHeight p k (U s) - formPhysicalHeight p k (C s)‖ +
        ‖∫ x in s..t, normalTrace p k (velocity p k (U x) - candidateAcceleration p k (C x))‖ :=
      norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (normIntegral.trans integrated)

end
end Navier.Semantics.FreeSurfaceModeKineticCandidate
