import Navier.Semantics.DriftNearUniformImplicitCompactness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Passage from the actual implicit histories to the original weak slab. -/

namespace Navier.Semantics.DriftNearUniformImplicitLimit

open Filter Set MeasureTheory ContinuousLinearMap
open DriftNearUniformEnergy (prefixMeasure)
open DriftNearUniformImplicitCompactness (exists_weak_physical_subsequence source_energy_le
  affine_trace_energy_le physical_flux_pairing depthSlope)
open DriftNearUniformImplicitHistory
open DriftNearUniformImplicitTests (weak_residual_bound sourceEnergy physicalFlux
  physicalFlux_memLp stepSlope_memLp)
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSections (time_depth_measure exists_L2_sections)
open DriftNearUniformSlab (SlabL2 inclusion traceAt)
open DriftNearUniformWeakEnergy (WeakSlabSolution weakRhs)
open FreeSurfaceHilbertTimeReconstruction (finish mesh mesh_nonneg)
open FreeSurfaceHilbertTimeRegularization (timeMeasure pivot pivot_apply formPivot HasWeakTimeDerivative)
open FreeSurfaceHilbertWeakEnergy (weak_energy_representative)
open scoped ENNReal Topology ContDiff

set_option autoImplicit false

noncomputable section

variable {h κ B : ℝ} (data : Data h κ B)

/-- The actual right-state mass and original-coefficient action for one grid. -/
def residual {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r}) (θ : ℝ → ℝ) :
    StrongDual ℝ (SlabL2 h) :=
  (∫ t, deriv θ t • pivot (inclusion h data.depth) (stepState data steps t)
    ∂timeMeasure 0 (finish steps 0)) +
  (∫ t, θ t • weakRhs h data.q (physicalFlux data steps) t ∂timeMeasure 0 (finish steps 0))

variable {T : ℝ} {N : ℕ → ℕ} (schedule : (j : ℕ) → Fin (N j) → {r : ℝ // 0 < r})

/-- Compact-window continuity supplies both time oscillation bounds for
the actual original data. The initial term is zero already on each grid. -/
theorem residual_tendsto_zero (fixed : ∀ j, finish (schedule j) 0 = T)
    (meshes : Tendsto (fun j => mesh (schedule j)) atTop (𝓝 0))
    (forcing : ContinuousOn data.q (Icc 0 T))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (terminal : θ T = 0) :
    Tendsto (fun j => residual data (schedule j) θ) atTop (𝓝 0) := by
  obtain ⟨Q, qBound⟩ := isCompact_Icc.exists_bound_of_continuousOn forcing
  let E := (h / κ) * Q ^ 2 * T
  have energy (j : ℕ) : sourceEnergy data (schedule j) ≤ E := by
    have bound : ∀ t ∈ Icc 0 (finish (schedule j) 0), ‖data.q t‖ ≤ Q := by
      simpa only [fixed j] using qBound
    simpa only [E, fixed j] using source_energy_le data (schedule j) bound
  let testNorm := Real.sqrt (∫ t, ‖θ t‖ ^ 2 ∂timeMeasure 0 T)
  let M := ‖inclusion h data.depth‖ * Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeMeasure 0 T)
  let A := ‖traceAt h 0‖ * testNorm * Real.sqrt T
  let C := testNorm * Real.sqrt (E / κ)
  have aPos : 0 ≤ A := by positivity
  have cPos : 0 ≤ C := by positivity
  have mPos : 0 ≤ M := by positivity
  have weighted_mesh : Tendsto (fun j => mesh (schedule j) / 3 * E) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul] using (meshes.div_const 3).mul_const E
  have mass : Tendsto (fun j => M * Real.sqrt (mesh (schedule j) / 3 * E)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp weighted_mesh).const_mul M
  have qUniform := isCompact_Icc.uniformContinuousOn_of_continuous forcing
  have kUniform := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 T ×ˢ Icc 0 h))
    |>.uniformContinuousOn_of_continuous data.continuous.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  have denominator : 0 < 2 * (1 + A + C) := by positivity
  let omega := ε / (2 * (1 + A + C))
  have omegaPos : 0 < omega := div_pos positive denominator
  obtain ⟨δq, δqPos, qClose⟩ := Metric.uniformContinuousOn_iff.mp qUniform omega omegaPos
  obtain ⟨δK, δKPos, kClose⟩ := Metric.uniformContinuousOn_iff.mp kUniform omega omegaPos
  filter_upwards [meshes.eventually (Iio_mem_nhds δqPos),
    meshes.eventually (Iio_mem_nhds δKPos),
    mass.eventually (Iio_mem_nhds (show 0 < ε / 2 by positivity))] with j jq jk smallMass
  have forcingj : ContinuousOn data.q (Icc 0 (finish (schedule j) 0)) := by simpa only [fixed j] using forcing
  have qOscillation : ∀ s ∈ Icc 0 (finish (schedule j) 0), ∀ t ∈ Icc 0 (finish (schedule j) 0),
      dist s t ≤ mesh (schedule j) → ‖data.q s - data.q t‖ ≤ omega := by
    rw [fixed j]
    intro s hs t ht near
    rw [← dist_eq_norm]
    exact (qClose s hs t ht (near.trans_lt jq)).le
  have kOscillation : ∀ s ∈ Icc 0 (finish (schedule j) 0), ∀ t ∈ Icc 0 (finish (schedule j) 0),
      dist s t ≤ mesh (schedule j) → ∀ y ∈ Icc 0 h, ‖data.K s y - data.K t y‖ ≤ omega := by
    rw [fixed j]
    intro s hs t ht near y hy
    rw [← dist_eq_norm]
    exact (kClose (s, y) ⟨hs, hy⟩ (t, y) ⟨ht, hy⟩ (by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using near.trans_lt jk)).le
  have discrete := weak_residual_bound data (schedule j) θ smooth forcingj
    omegaPos.le omegaPos.le qOscillation kOscillation
  have terminalj : θ (finish (schedule j) 0) = 0 := by simpa only [fixed j] using terminal
  simp only [terminalj, zero_smul, sub_zero] at discrete
  change ‖residual data (schedule j) θ‖ ≤
    ‖inclusion h data.depth‖ * Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeMeasure 0 (finish (schedule j) 0)) *
      Real.sqrt (mesh (schedule j) / 3 * sourceEnergy data (schedule j)) +
    (omega * ‖traceAt h 0‖) * Real.sqrt (∫ t, ‖θ t‖ ^ 2 ∂timeMeasure 0 (finish (schedule j) 0)) *
      Real.sqrt (finish (schedule j) 0) +
    omega * Real.sqrt (∫ t, ‖θ t‖ ^ 2 ∂timeMeasure 0 (finish (schedule j) 0)) *
      Real.sqrt (sourceEnergy data (schedule j) / κ) at discrete
  rw [fixed j] at discrete
  have growMass : Real.sqrt (mesh (schedule j) / 3 * sourceEnergy data (schedule j)) ≤
      Real.sqrt (mesh (schedule j) / 3 * E) := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (energy j) (div_nonneg (mesh_nonneg _) (by norm_num)))
  have growK : Real.sqrt (sourceEnergy data (schedule j) / κ) ≤ Real.sqrt (E / κ) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (energy j) data.positive.le)
  have bounded : ‖residual data (schedule j) θ‖ ≤
      M * Real.sqrt (mesh (schedule j) / 3 * E) + omega * A + omega * C := by
    apply discrete.trans
    change M * Real.sqrt (mesh (schedule j) / 3 * sourceEnergy data (schedule j)) +
      (omega * ‖traceAt h 0‖) * testNorm * Real.sqrt T +
      (omega * testNorm) * Real.sqrt (sourceEnergy data (schedule j) / κ) ≤ _
    rw [show (omega * ‖traceAt h 0‖) * testNorm * Real.sqrt T = omega * A by dsimp only [A]; ring]
    apply add_le_add
    · exact add_le_add (mul_le_mul_of_nonneg_left growMass mPos) (le_refl _)
    · dsimp only [C]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left growK (mul_nonneg omegaPos.le (Real.sqrt_nonneg _))
  have charge : omega * A + omega * C ≤ ε / 2 := by
    have exact : omega * (1 + A + C) = ε / 2 := by
      dsimp only [omega]
      field_simp [show 1 + A + C ≠ 0 by positivity]
    nlinarith only [exact, omegaPos.le]
  rw [dist_zero_right]
  have half : M * Real.sqrt (mesh (schedule j) / 3 * E) < ε / 2 := smallMass
  linarith only [bounded, charge, half]


private theorem continuous_memLp {E : Type*} [NormedAddCommGroup E] {v : ℝ → E}
    (continuous : ContinuousOn v (Icc 0 T)) : MemLp v 2 (timeMeasure 0 T) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  refine (memLp_const C).mono' (continuous.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t inside
  exact bound t inside

private theorem weak_rhs_memLp {q : ℝ → ℝ} {F : ℝ → SlabL2 h}
    (source : MemLp q 2 (timeMeasure 0 T)) (flux : MemLp F 2 (timeMeasure 0 T)) :
    MemLp (weakRhs h q F) 2 (timeMeasure 0 T) :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight (traceAt h 0)).comp_memLp' source).sub
    ((innerSL ℝ).comp_memLp' flux)

private theorem mass_eval (depth : 0 ≤ h) {θ : ℝ → ℝ} {U : ℝ → SlabL2 h}
    (stateTime : MemLp U 2 (timeMeasure 0 T)) (test : MemLp θ 2 (timeMeasure 0 T))
    (w : SlabL2 h) :
    (∫ t, θ t • pivot (inclusion h depth) (U t) ∂timeMeasure 0 T) w =
      ∫ t, θ t * inner ℝ (U t) (inclusion h depth w) ∂timeMeasure 0 T := by
  have integrable : Integrable (fun t => θ t • pivot (inclusion h depth) (U t)) (timeMeasure 0 T) :=
    memLp_one_iff_integrable.mp (((pivot (inclusion h depth)).comp_memLp' stateTime).smul test)
  rw [integral_apply integrable]
  simp only [smul_apply, smul_eq_mul, pivot_apply]

private theorem action_eval {q θ : ℝ → ℝ} {F : ℝ → SlabL2 h}
    (source : MemLp q 2 (timeMeasure 0 T)) (flux : MemLp F 2 (timeMeasure 0 T))
    (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    (∫ t, θ t • weakRhs h q F t ∂timeMeasure 0 T) w =
      (∫ t, θ t * (q t * traceAt h 0 w) ∂timeMeasure 0 T) -
      (∫ t, θ t * inner ℝ (F t) w ∂timeMeasure 0 T) := by
  have integrable : Integrable (fun t => θ t • weakRhs h q F t) (timeMeasure 0 T) :=
    memLp_one_iff_integrable.mp ((weak_rhs_memLp source flux).smul test)
  have sourceTest : Integrable (fun t => θ t * (q t * traceAt h 0 w)) (timeMeasure 0 T) :=
    test.integrable_mul (source.mul_const _)
  have fluxPair : MemLp (fun t => inner ℝ (F t) w) 2 (timeMeasure 0 T) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm w] using
      (innerSL ℝ w).comp_memLp' flux
  have fluxTest : Integrable (fun t => θ t * inner ℝ (F t) w) (timeMeasure 0 T) :=
    test.integrable_mul fluxPair
  rw [integral_apply integrable, ← integral_sub sourceTest fluxTest]
  simp only [weakRhs, smul_apply, smul_eq_mul, sub_apply, innerSL_apply_apply, mul_sub]

/-- The signed weak identity after projecting the convergent dual residual
onto one actual bed-anchored slope test. -/
theorem tested_identity_of_pairing_limits (fixed : ∀ j, finish (schedule j) 0 = T)
    (meshes : Tendsto (fun j => mesh (schedule j)) atTop (𝓝 0))
    (forcing : ContinuousOn data.q (Icc 0 T))
    {indices : ℕ → ℕ} (increasing : StrictMono indices)
    {θ : ℝ → ℝ} (smooth : ContDiff ℝ 1 θ) (terminal : θ T = 0)
    (w : SlabL2 h) {m f : ℝ}
    (massLimit : Tendsto (fun j => ∫ t, deriv θ t *
      inner ℝ (stepState data (schedule (indices j)) t) (inclusion h data.depth w) ∂timeMeasure 0 T)
      atTop (𝓝 m))
    (fluxLimit : Tendsto (fun j => ∫ t, θ t * inner ℝ (physicalFlux data (schedule (indices j)) t) w
      ∂timeMeasure 0 T) atTop (𝓝 f)) :
    m + (∫ t, θ t * (data.q t * traceAt h 0 w) ∂timeMeasure 0 T) - f = 0 := by
  let eval : StrongDual ℝ (SlabL2 h) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have qLp := continuous_memLp forcing
  have θLp := continuous_memLp (smooth.continuous.continuousOn (s := Icc 0 T))
  have derivLp := continuous_memLp ((smooth.continuous_deriv (by norm_num)).continuousOn (s := Icc 0 T))
  have evaluation (j : ℕ) :
      eval (residual data (schedule (indices j)) θ) =
        (∫ t, deriv θ t * inner ℝ (stepState data (schedule (indices j)) t)
          (inclusion h data.depth w) ∂timeMeasure 0 T) +
        (∫ t, θ t * (data.q t * traceAt h 0 w) ∂timeMeasure 0 T) -
        (∫ t, θ t * inner ℝ (physicalFlux data (schedule (indices j)) t) w ∂timeMeasure 0 T) := by
    have stepLp : MemLp (stepState data (schedule (indices j))) 2 (timeMeasure 0 T) := by
      rw [← fixed (indices j)]
      exact (inclusion h data.depth).comp_memLp' (stepSlope_memLp data (schedule (indices j)))
    have fluxLp : MemLp (physicalFlux data (schedule (indices j))) 2 (timeMeasure 0 T) := by
      rw [← fixed (indices j)]
      exact physicalFlux_memLp data (schedule (indices j))
    unfold residual
    rw [fixed (indices j), map_add]
    change ((∫ t, deriv θ t • pivot (inclusion h data.depth) (stepState data (schedule (indices j)) t)
        ∂timeMeasure 0 T) w) +
      ((∫ t, θ t • weakRhs h data.q (physicalFlux data (schedule (indices j))) t ∂timeMeasure 0 T) w) = _
    rw [mass_eval data.depth stepLp derivLp w, action_eval qLp fluxLp θLp w, ← add_sub_assoc]
  have residualLimit := (residual_tendsto_zero data schedule fixed meshes forcing θ smooth terminal).comp
    increasing.tendsto_atTop
  have evaluated : Tendsto (fun j => eval (residual data (schedule (indices j)) θ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (eval.continuous.tendsto 0).comp residualLimit
  rw [funext evaluation] at evaluated
  exact tendsto_nhds_unique ((massLimit.add tendsto_const_nhds).sub fluxLimit) evaluated


private theorem trace_energy_of_weak_mass {U : ℝ → SlabL2 h} {v : ℕ → ℝ → SlabL2 h} {C : ℝ}
    (horizon : 0 < T) (cPos : 0 ≤ C)
    (continuous : ContinuousOn U (Icc 0 T)) (continuousApprox : ∀ j, ContinuousOn (v j) (Icc 0 T))
    (upper : ∀ j t, t ∈ Icc 0 T → ‖v j t‖ ^ 2 ≤ C * t)
    (limits : ∀ θ : ℝ → ℝ, MemLp θ 2 (timeMeasure 0 T) → ∀ w : SlabL2 h,
      Tendsto (fun j => ∫ t, θ t * inner ℝ (v j t) w ∂timeMeasure 0 T) atTop
        (𝓝 (∫ t, θ t * inner ℝ (U t) w ∂timeMeasure 0 T))) :
    ∀ t ∈ Icc 0 T, ‖U t‖ ^ 2 ≤ C * t := by
  have tested (w : SlabL2 h) : ∀ t ∈ Icc 0 T, inner ℝ (U t) w ≤ Real.sqrt (C * t) * ‖w‖ := by
    let f (t : ℝ) := inner ℝ (U t) w
    let g (t : ℝ) := Real.sqrt (C * t) * ‖w‖
    have fContinuous : ContinuousOn f (Icc 0 T) := continuous.inner continuousOn_const
    have gContinuous : ContinuousOn g (Icc 0 T) :=
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn
    have fInt := (continuous_memLp fContinuous).integrable (by norm_num)
    have gInt := (continuous_memLp gContinuous).integrable (by norm_num)
    have testedAE : f ≤ᵐ[timeMeasure 0 T] g := by
      apply ae_le_of_forall_setIntegral_le fInt gInt
      intro s measurable _
      let θ := s.indicator (fun _ : ℝ => (1 : ℝ))
      have θLp : MemLp θ 2 (timeMeasure 0 T) := (memLp_const 1).indicator measurable
      have test_identity (φ : ℝ → ℝ) :
          (∫ t, θ t * φ t ∂timeMeasure 0 T) = ∫ t in s, φ t ∂timeMeasure 0 T := by
        rw [← integral_indicator measurable]
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          by_cases member : t ∈ s <;> simp [θ, member]
      have limit := limits θ θLp w
      simp_rw [test_identity] at limit
      apply le_of_tendsto' limit
      intro j
      have approxPair : ContinuousOn (fun t => inner ℝ (v j t) w) (Icc 0 T) :=
        (continuousApprox j).inner continuousOn_const
      have approxInt := (continuous_memLp approxPair).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have point : ∀ᵐ t ∂timeMeasure 0 T, inner ℝ (v j t) w ≤ g t := by
        filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc] with t inside
        calc
          _ ≤ ‖inner ℝ (v j t) w‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
          _ ≤ ‖v j t‖ * ‖w‖ := norm_inner_le_norm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (upper j t inside)) (norm_nonneg w)
      exact integral_mono_ae approxInt.integrableOn gInt.integrableOn (ae_restrict_of_ae point)
    have positivePart : (fun t => max (f t - g t) 0) =ᵐ[timeMeasure 0 T] fun _ => (0 : ℝ) :=
      testedAE.mono fun _ fit => max_eq_right (sub_nonpos.mpr fit)
    have closed := MeasureTheory.Measure.eqOn_Icc_of_ae_eq volume horizon.ne positivePart
      ((fContinuous.sub gContinuous).sup continuousOn_const) continuousOn_const
    intro t inside
    exact sub_nonpos.mp ((le_max_left (f t - g t) 0).trans_eq (closed inside))
  intro t inside
  have normSquared := tested (U t) t inside
  rw [real_inner_self_eq_norm_sq] at normSquared
  by_cases zero : ‖U t‖ = 0
  · simpa only [zero, zero_pow (by norm_num : 2 ≠ 0)] using mul_nonneg cPos inside.1
  · have positive := lt_of_le_of_ne (norm_nonneg (U t)) (Ne.symm zero)
    have normLe : ‖U t‖ ≤ Real.sqrt (C * t) := le_of_mul_le_mul_right
      (by simpa only [pow_two] using normSquared) positive
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg cPos inside.1)).mp normLe

private theorem separated_memLp {θ : ℝ → ℝ}
    (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    MemLp (fun p : ℝ × ℝ => θ p.1 * w p.2) 2 (prefixMeasure h T) := by
  rw [← time_depth_measure]
  apply (memLp_two_iff_integrable_sq (test.1.comp_fst.mul (Lp.memLp w).1.comp_snd)).mpr
  change Integrable (fun p : ℝ × ℝ => (θ p.1 * w p.2) ^ 2) _
  simpa only [mul_pow] using test.integrable_sq.mul_prod (Lp.memLp w).integrable_sq

private theorem section_pairing {F : ℝ × ℝ → ℝ} {v : ℝ → SlabL2 h}
    (member : MemLp F 2 (prefixMeasure h T))
    (contact : ∀ᵐ t ∂timeMeasure 0 T, ⇑(v t) =ᵐ[depthMeasure h] fun y => F (t, y))
    {θ : ℝ → ℝ} (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    (∫ t, θ t * inner ℝ (v t) w ∂timeMeasure 0 T) =
      ∫ p, (θ p.1 * w p.2) * F p ∂prefixMeasure h T := by
  have product : Integrable (fun p : ℝ × ℝ => (θ p.1 * w p.2) * F p) (prefixMeasure h T) :=
    (separated_memLp test w).integrable_mul member
  rw [← time_depth_measure] at product ⊢
  rw [integral_prod _ product]
  apply integral_congr_ae
  filter_upwards [contact] with t actual
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [actual] with y fit
  simp only [RCLike.inner_apply, conj_trivial, fit, mul_assoc]

private theorem anchored_pairing (depth : 0 ≤ h) {F : ℝ × ℝ → ℝ} {v U : ℝ → SlabL2 h}
    (member : MemLp F 2 (prefixMeasure h T))
    (contact : ∀ᵐ t ∂timeMeasure 0 T, ⇑(v t) =ᵐ[depthMeasure h] fun y => F (t, y))
    (anchored : U =ᵐ[timeMeasure 0 T] fun t => inclusion h depth (v t))
    {θ : ℝ → ℝ} (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    (∫ t, θ t * inner ℝ (U t) w ∂timeMeasure 0 T) =
      ∫ p, (θ p.1 * ((inclusion h depth).adjoint w) p.2) * F p ∂prefixMeasure h T := by
  rw [← section_pairing member contact test ((inclusion h depth).adjoint w)]
  apply integral_congr_ae
  filter_upwards [anchored] with t actual
  rw [actual, (inclusion h depth).adjoint_inner_right]

private theorem original_coefficient_memLp (T : ℝ) :
    MemLp (Function.uncurry data.K) ∞ (prefixMeasure h T) := by
  refine memLp_top_of_bound data.continuous.aestronglyMeasurable B (Eventually.of_forall fun p => ?_)
  rw [Function.uncurry, Real.norm_of_nonneg (data.positive.le.trans (data.band p.1 p.2).1)]
  exact (data.band p.1 p.2).2

/-- Retain the actual closed trace and its affine-history mass pairing on the same subsequence. -/
theorem exists_weak_slab_from_histories_with_mass (horizon : 0 < T)
    (fixed : ∀ j, finish (schedule j) 0 = T)
    (meshes : Tendsto (fun j => mesh (schedule j)) atTop (𝓝 0))
    (forcing : ContinuousOn data.q (Icc 0 T)) :
    ∃ (U Uy : ℝ → ℝ → ℝ)
      (solution : WeakSlabSolution h T data.depth U Uy data.K data.q) (indices : ℕ → ℕ),
      solution.stateTrace 0 = 0 ∧
      (∀ Q : ℝ, (∀ t ∈ Icc 0 T, ‖data.q t‖ ≤ Q) →
        ∀ t ∈ Icc 0 T, ‖solution.stateTrace t‖ ^ 2 ≤ (h / κ) * Q ^ 2 * t) ∧
      StrictMono indices ∧
      ∀ θ : ℝ → ℝ, MemLp θ 2 (timeMeasure 0 T) → ∀ w : SlabL2 h,
        Tendsto (fun j => ∫ t, θ t * inner ℝ (affine data (schedule (indices j)) t) w ∂timeMeasure 0 T)
          atTop (𝓝 (∫ t, θ t * inner ℝ (solution.stateTrace t) w ∂timeMeasure 0 T)) := by
  obtain ⟨u, indices, increasing, tests, massTests⟩ :=
    exists_weak_physical_subsequence data schedule fixed meshes forcing
  let F (p : ℝ × ℝ) := data.K p.1 p.2 * u p
  let I := inclusion h data.depth
  have coefficient := original_coefficient_memLp data T
  have fluxPhysical : MemLp F 2 (prefixMeasure h T) := (Lp.memLp u).mul' coefficient
  obtain ⟨slope, slopeTime, slopeContact⟩ := exists_L2_sections (Lp.memLp u)
  obtain ⟨flux, fluxTime, fluxContact⟩ := exists_L2_sections fluxPhysical
  have qTime := continuous_memLp forcing
  have fluxTests {θ : ℝ → ℝ} (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
      Tendsto (fun j => ∫ t, θ t * inner ℝ (physicalFlux data (schedule (indices j)) t) w ∂timeMeasure 0 T)
        atTop (𝓝 (∫ p, (θ p.1 * w p.2) * F p ∂prefixMeasure h T)) := by
    let ψ (p : ℝ × ℝ) := θ p.1 * w p.2
    have ψLp : MemLp ψ 2 (prefixMeasure h T) := separated_memLp test w
    have testRep (V : ℝ × ℝ → ℝ) :
        (∫ p, V p * ψLp.toLp ψ p ∂prefixMeasure h T) = ∫ p, ψ p * V p ∂prefixMeasure h T := by
      apply integral_congr_ae
      filter_upwards [ψLp.coeFn_toLp] with p actual
      rw [actual, mul_comm]
    have history (j : ℕ) :
        (∫ p, (data.K p.1 p.2 * depthSlope data (schedule (indices j)) p.1 p.2) *
          ψLp.toLp ψ p ∂prefixMeasure h T) =
        ∫ t, θ t * inner ℝ (physicalFlux data (schedule (indices j)) t) w ∂timeMeasure 0 T := by
      rw [testRep]
      have testLocal : MemLp θ 2 (timeMeasure 0 (finish (schedule (indices j)) 0)) := by
        rwa [fixed (indices j)]
      simpa only [ψ, fixed (indices j)] using
        (physical_flux_pairing data (schedule (indices j)) testLocal w).symm
    simpa only [history, testRep F, F, ψ] using (tests (ψLp.toLp ψ)).2
  have equation : HasWeakTimeDerivative I 0 T slope (weakRhs h data.q flux) := by
    intro θ smooth _ support
    have cOne : ContDiff ℝ 1 θ := smooth.of_le (by norm_num)
    have terminal : θ T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl T) (support ht).2)
    have θLp := continuous_memLp (cOne.continuous.continuousOn (s := Icc 0 T))
    have derivLp := continuous_memLp ((cOne.continuous_deriv (by norm_num)).continuousOn (s := Icc 0 T))
    apply ContinuousLinearMap.ext
    intro w
    have equation := tested_identity_of_pairing_limits data schedule fixed meshes forcing increasing cOne
      terminal w (massTests (deriv θ) derivLp (I w)).1 (fluxTests θLp w)
    change (∫ t, deriv θ t • pivot I (I (slope t)) ∂timeMeasure 0 T) w =
      (-(∫ t, θ t • weakRhs h data.q flux t ∂timeMeasure 0 T)) w
    have stateTime : MemLp (fun t => I (slope t)) 2 (timeMeasure 0 T) := I.comp_memLp' slopeTime
    have anchorSelf : (fun t => I (slope t)) =ᵐ[timeMeasure 0 T] fun t => inclusion h data.depth (slope t) :=
      EventuallyEq.rfl
    rw [neg_apply, mass_eval data.depth stateTime derivLp w, action_eval qTime fluxTime θLp w]
    rw [anchored_pairing data.depth (Lp.memLp u) slopeContact anchorSelf derivLp (I w),
      section_pairing fluxPhysical fluxContact θLp w]
    linarith only [equation]
  obtain ⟨trace, traceContinuous, anchored, _, _⟩ := weak_energy_representative I horizon
    slopeTime (weak_rhs_memLp qTime fluxTime) equation
  have decodedMass (θ : ℝ → ℝ) (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
      Tendsto (fun j => ∫ t, θ t * inner ℝ (affine data (schedule (indices j)) t) w ∂timeMeasure 0 T)
        atTop (𝓝 (∫ t, θ t * inner ℝ (trace t) w ∂timeMeasure 0 T)) := by
    rw [anchored_pairing data.depth (Lp.memLp u) slopeContact anchored test w]
    exact (massTests θ test w).2
  have traceBound (Q : ℝ) (qBound : ∀ t ∈ Icc 0 T, ‖data.q t‖ ≤ Q) :
      ∀ t ∈ Icc 0 T, ‖trace t‖ ^ 2 ≤ (h / κ) * Q ^ 2 * t := by
    refine trace_energy_of_weak_mass horizon (mul_nonneg (div_nonneg data.depth data.positive.le) (sq_nonneg _))
      traceContinuous (fun j => (affine_continuous data (schedule (indices j))).continuousOn) ?_ decodedMass
    intro j t ht
    have onGrid : t ∈ Icc 0 (finish (schedule (indices j)) 0) := by simpa only [fixed (indices j)] using ht
    apply affine_trace_energy_le data (schedule (indices j)) _ onGrid
    simpa only [fixed (indices j)] using qBound
  have rest : trace 0 = 0 := by
    obtain ⟨Q, qBound⟩ := isCompact_Icc.exists_bound_of_continuousOn forcing
    have atZero := traceBound Q qBound 0 ⟨le_rfl, horizon.le⟩
    rw [mul_zero] at atZero
    apply norm_eq_zero.mp
    nlinarith only [atZero, norm_nonneg (trace 0)]
  let result : WeakSlabSolution h T data.depth (fun t y => trace t y) (fun t y => u (t, y)) data.K data.q := {
    stateTrace := trace
    slope := slope
    flux := flux
    stateContinuous := traceContinuous
    stateFromSlope := anchored
    originalProfile := fun _ _ => EventuallyEq.rfl
    originalSlope := slopeContact
    originalFlux := fluxContact
    timeForcing := qTime
    timeSlope := slopeTime
    timeFlux := fluxTime
    spaceTimeSlope := Lp.memLp u
    coefficient := coefficient
    weak := equation
  }
  exact ⟨_, _, result, indices, rest, traceBound, increasing, decodedMass⟩

/-- The actual implicit histories yield a weak solution with the same
coefficient, forcing, bed anchoring and from-rest trace in physical time. -/
theorem exists_weak_slab_from_histories (horizon : 0 < T)
    (fixed : ∀ j, finish (schedule j) 0 = T)
    (meshes : Tendsto (fun j => mesh (schedule j)) atTop (𝓝 0))
    (forcing : ContinuousOn data.q (Icc 0 T)) :
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T data.depth U Uy data.K data.q),
      solution.stateTrace 0 = 0 ∧
      ∀ Q : ℝ, (∀ t ∈ Icc 0 T, ‖data.q t‖ ≤ Q) →
        ∀ t ∈ Icc 0 T, ‖solution.stateTrace t‖ ^ 2 ≤ (h / κ) * Q ^ 2 * t := by
  obtain ⟨U, Uy, solution, _, rest, bound, _, _⟩ :=
    exists_weak_slab_from_histories_with_mass data schedule horizon fixed meshes forcing
  exact ⟨U, Uy, solution, rest, bound⟩

/-- The equal physical grids retain the same trace and its measured affine mass. -/
theorem exists_weak_slab_with_mass (horizon : 0 < T) (forcing : ContinuousOn data.q (Icc 0 T)) :
    ∃ (widths : (j : ℕ) → Fin (j + 1) → {r : ℝ // 0 < r}) (U Uy : ℝ → ℝ → ℝ)
      (solution : WeakSlabSolution h T data.depth U Uy data.K data.q) (indices : ℕ → ℕ),
      (∀ j, finish (widths j) 0 = T) ∧ solution.stateTrace 0 = 0 ∧
      (∀ Q : ℝ, (∀ t ∈ Icc 0 T, ‖data.q t‖ ≤ Q) →
        ∀ t ∈ Icc 0 T, ‖solution.stateTrace t‖ ^ 2 ≤ (h / κ) * Q ^ 2 * t) ∧
      StrictMono indices ∧
      ∀ θ : ℝ → ℝ, MemLp θ 2 (timeMeasure 0 T) → ∀ w : SlabL2 h,
        Tendsto (fun j => ∫ t, θ t * inner ℝ (affine data (widths (indices j)) t) w ∂timeMeasure 0 T)
          atTop (𝓝 (∫ t, θ t * inner ℝ (solution.stateTrace t) w ∂timeMeasure 0 T)) := by
  let widths (j : ℕ) (_ : Fin (j + 1)) : {r : ℝ // 0 < r} :=
    ⟨T / ((j : ℝ) + 1), div_pos horizon (by positivity)⟩
  have fixed (j : ℕ) : finish (widths j) 0 = T := by
    change 0 + (∑ _ : Fin (j + 1), T / ((j : ℝ) + 1)) = T
    simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  have exactMesh (j : ℕ) : mesh (widths j) = T / ((j : ℝ) + 1) := by
    have inhabited : (Finset.univ : Finset (Fin (j + 1))).Nonempty :=
      ⟨⟨0, Nat.succ_pos j⟩, Finset.mem_univ _⟩
    rw [mesh, dif_pos inhabited]
    exact Finset.sup'_const inhabited _
  have meshes : Tendsto (fun j => mesh (widths j)) atTop (𝓝 0) := by
    simpa only [exactMesh, mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  obtain ⟨U, Uy, solution, indices, rest, bound, increasing, mass⟩ :=
    exists_weak_slab_from_histories_with_mass data widths horizon fixed meshes forcing
  exact ⟨widths, U, Uy, solution, indices, fixed, rest, bound, increasing, mass⟩

/-- Equal steps supply a vanishing-mesh sequence on the exact original
window. No grid-sequence premise is needed for this existence theorem. -/
theorem exists_weak_slab (horizon : 0 < T) (forcing : ContinuousOn data.q (Icc 0 T)) :
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T data.depth U Uy data.K data.q),
      solution.stateTrace 0 = 0 ∧
      ∀ Q : ℝ, (∀ t ∈ Icc 0 T, ‖data.q t‖ ≤ Q) →
        ∀ t ∈ Icc 0 T, ‖solution.stateTrace t‖ ^ 2 ≤ (h / κ) * Q ^ 2 * t := by
  obtain ⟨_, U, Uy, solution, _, _, rest, bound, _, _⟩ :=
    exists_weak_slab_with_mass data horizon forcing
  exact ⟨U, Uy, solution, rest, bound⟩

end
end Navier.Semantics.DriftNearUniformImplicitLimit

/-- info: 'Navier.Semantics.DriftNearUniformImplicitLimit.residual_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitLimit.residual_tendsto_zero

/-- info: 'Navier.Semantics.DriftNearUniformImplicitLimit.tested_identity_of_pairing_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitLimit.tested_identity_of_pairing_limits

/-- info: 'Navier.Semantics.DriftNearUniformImplicitLimit.exists_weak_slab_from_histories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitLimit.exists_weak_slab_from_histories

/-- info: 'Navier.Semantics.DriftNearUniformImplicitLimit.exists_weak_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitLimit.exists_weak_slab

/-- info: 'Navier.Semantics.DriftNearUniformImplicitLimit.exists_weak_slab_from_histories_with_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitLimit.exists_weak_slab_from_histories_with_mass

/-- info: 'Navier.Semantics.DriftNearUniformImplicitLimit.exists_weak_slab_with_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitLimit.exists_weak_slab_with_mass
