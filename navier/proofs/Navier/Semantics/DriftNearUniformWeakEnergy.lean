import Navier.Semantics.DriftNearUniformSlab
import Navier.Semantics.DriftNearUniformEnergy
import Navier.Semantics.FreeSurfaceHilbertWeakEnergy

/-! The compact-test weak equations in the physical mixed-boundary energy
space supply the relative energy identity on the original time traces. -/

namespace Navier.Semantics.DriftNearUniformWeakEnergy

open Set Filter MeasureTheory
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformEnergy
open DriftNearUniformSlab (SlabL2 inclusion traceAt)
open FreeSurfaceHilbertTimeRegularization (timeMeasure formPivot HasWeakTimeDerivative)
open FreeSurfaceHilbertWeakEnergy (weak_energy_representative)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false

noncomputable section

/-- Weak action on an anchored test slope. The inward conormal at the
surface is the negative of the prescribed flux. -/
def weakRhs (h : ℝ) (q : ℝ → ℝ) (F : ℝ → SlabL2 h) (t : ℝ) :
    StrongDual ℝ (SlabL2 h) :=
  q t • traceAt h 0 - innerSL ℝ (F t)

/-- A weak solution with the energy-class slope, actual diffusive flux
and a continuous L² time trace of the same physical velocity. -/
structure WeakSlabSolution (h T : ℝ) (depth : 0 ≤ h) (U Uy K : ℝ → ℝ → ℝ) (q : ℝ → ℝ) where
  stateTrace : ℝ → SlabL2 h
  slope : ℝ → SlabL2 h
  flux : ℝ → SlabL2 h
  stateContinuous : ContinuousOn stateTrace (Icc 0 T)
  stateFromSlope : stateTrace =ᵐ[timeMeasure 0 T] fun t => inclusion h depth (slope t)
  originalProfile : ∀ t ∈ Icc 0 T, ⇑(stateTrace t) =ᵐ[depthMeasure h] U t
  originalSlope : ∀ᵐ t ∂timeMeasure 0 T, ⇑(slope t) =ᵐ[depthMeasure h] Uy t
  originalFlux : ∀ᵐ t ∂timeMeasure 0 T, ⇑(flux t) =ᵐ[depthMeasure h] fun y => K t y * Uy t y
  /-- The original surface source belongs to the compact time-test space. -/
  timeForcing : MemLp q 2 (timeMeasure 0 T)
  timeSlope : MemLp slope 2 (timeMeasure 0 T)
  timeFlux : MemLp flux 2 (timeMeasure 0 T)
  spaceTimeSlope : MemLp (Function.uncurry Uy) 2 (prefixMeasure h T)
  coefficient : MemLp (Function.uncurry K) ∞ (prefixMeasure h T)
  weak : HasWeakTimeDerivative (inclusion h depth) 0 T slope (weakRhs h q flux)

private theorem weakRhs_memLp {h T : ℝ} {q : ℝ → ℝ} {F : ℝ → SlabL2 h}
    (forcing : MemLp q 2 (timeMeasure 0 T)) (flux : MemLp F 2 (timeMeasure 0 T)) :
    MemLp (weakRhs h q F) 2 (timeMeasure 0 T) := by
  exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (traceAt h 0)).comp_memLp' forcing).sub
    ((innerSL ℝ).comp_memLp' flux)

private theorem continuousOn_memLp {T : ℝ} {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (timeMeasure 0 T) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem weighted_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → E} (member : MemLp f 2 μ)
    {θ : ℝ → ℝ} (test : MemLp θ 2 μ) : Integrable (fun t => θ t • f t) μ :=
  memLp_one_iff_integrable.mp (show MemLp (fun t => θ t • f t) 1 μ from member.smul test)

private theorem weak_sub {h T : ℝ} (I : SlabL2 h →L[ℝ] SlabL2 h)
    {u v : ℝ → SlabL2 h} {g k : ℝ → StrongDual ℝ (SlabL2 h)}
    (hu : MemLp u 2 (timeMeasure 0 T)) (hv : MemLp v 2 (timeMeasure 0 T))
    (hg : MemLp g 2 (timeMeasure 0 T)) (hk : MemLp k 2 (timeMeasure 0 T))
    (weakU : HasWeakTimeDerivative I 0 T u g) (weakV : HasWeakTimeDerivative I 0 T v k) :
    HasWeakTimeDerivative I 0 T (u - v) (g - k) := by
  intro θ smooth compact support
  have hθ := continuousOn_memLp smooth.continuous.continuousOn (T := T)
  have hdθ := continuousOn_memLp (smooth.continuous_deriv (by norm_num)).continuousOn (T := T)
  have mass := integral_sub (weighted_integrable ((formPivot I).comp_memLp' hu) hdθ)
    (weighted_integrable ((formPivot I).comp_memLp' hv) hdθ)
  have action := integral_sub (weighted_integrable hg hθ) (weighted_integrable hk hθ)
  simp only [Function.comp_def] at mass
  simp_rw [Pi.sub_apply, map_sub, smul_sub]
  rw [mass, action, weakU θ smooth compact support, weakV θ smooth compact support]
  abel

section Relative

variable {h T : ℝ} {depth : 0 ≤ h} {V U Vy Uy K₁ K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
variable (approx : WeakSlabSolution h T depth V Vy K₁ q)
  (target : WeakSlabSolution h T depth U Uy K q)

include approx target

theorem gradient_error_memLp :
    MemLp (errorGradient Vy Uy) 2 (prefixMeasure h T) :=
  approx.spaceTimeSlope.sub target.spaceTimeSlope

private theorem traceDifference_coe {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⇑(approx.stateTrace t - target.stateTrace t) =ᵐ[depthMeasure h] (V t - U t) := by
  filter_upwards [Lp.coeFn_sub (approx.stateTrace t) (target.stateTrace t),
    approx.originalProfile t ht, target.originalProfile t ht] with y difference a b
  rw [difference]
  simp only [Pi.sub_apply, a, b]

private theorem profileDifference_memLp {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (V t - U t) 2 (depthMeasure h) :=
  (Lp.memLp (approx.stateTrace t - target.stateTrace t)).ae_eq (traceDifference_coe approx target ht)

private theorem errorEnergy_eq_trace {t : ℝ} (ht : t ∈ Icc 0 T) :
    errorEnergy h V U t = ‖approx.stateTrace t - target.stateTrace t‖ ^ 2 := by
  have member := profileDifference_memLp approx target ht
  have same : member.toLp (V t - U t) = approx.stateTrace t - target.stateTrace t :=
    Lp.ext (member.coeFn_toLp.trans (traceDifference_coe approx target ht).symm)
  rw [errorEnergy_eq_norm_sq member, ← Lp.norm_toLp _ member, same]

private theorem action_eq_work :
    ∀ᵐ t ∂timeMeasure 0 T,
      (weakRhs h q approx.flux - weakRhs h q target.flux) t (approx.slope t - target.slope t) =
      -(∫ y, (K₁ t y * Vy t y - K t y * Uy t y) * (Vy t y - Uy t y) ∂depthMeasure h) := by
  filter_upwards [approx.originalSlope, target.originalSlope, approx.originalFlux, target.originalFlux]
    with t apSlope tarSlope apFlux tarFlux
  let f := approx.flux t - target.flux t
  let d := approx.slope t - target.slope t
  have rhs : (weakRhs h q approx.flux - weakRhs h q target.flux) t d = -inner ℝ f d := by
    simp only [Pi.sub_apply, weakRhs, sub_apply, smul_apply, smul_eq_mul]
    change q t * traceAt h 0 d - inner ℝ (approx.flux t) d -
      (q t * traceAt h 0 d - inner ℝ (target.flux t) d) =
      -inner ℝ (approx.flux t - target.flux t) d
    rw [inner_sub_left]
    ring
  rw [rhs, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (approx.flux t) (target.flux t),
    Lp.coeFn_sub (approx.slope t) (target.slope t), apSlope, tarSlope, apFlux, tarFlux]
    with y fluxDifference slopeDifference s₁ s₂ f₁ f₂
  change inner ℝ (f y) (d y) = _
  simp only [Pi.sub_apply] at fluxDifference slopeDifference
  simp only [f, d, fluxDifference, slopeDifference, s₁, s₂, f₁, f₂, RCLike.inner_apply, conj_trivial]
  ring

/-- The two actual weak equations with a common prescribed flux imply the
relative energy balance at all physical times, with the original profiles,
the target's depth derivative, and the actual surface error trace. -/
theorem relative_energy_of_weak_slabs (horizon : 0 < T)
    (forcing : MemLp q 2 (timeMeasure 0 T)) :
    RelativeEnergyOn h T V U Vy Uy K₁ K q q
      (fun t => traceAt h 0 (approx.slope t - target.slope t)) := by
  let I := inclusion h depth
  let slopeDifference := approx.slope - target.slope
  let rhs := weakRhs h q approx.flux - weakRhs h q target.flux
  let originalDifference := approx.stateTrace - target.stateTrace
  have approxRhs := weakRhs_memLp forcing approx.timeFlux
  have targetRhs := weakRhs_memLp forcing target.timeFlux
  have weak : HasWeakTimeDerivative I 0 T slopeDifference rhs :=
    weak_sub I approx.timeSlope target.timeSlope approxRhs targetRhs approx.weak target.weak
  obtain ⟨trace, _, _, energy, unique⟩ := weak_energy_representative I horizon
    (approx.timeSlope.sub target.timeSlope) (approxRhs.sub targetRhs) weak
  have originalTrace : originalDifference =ᵐ[timeMeasure 0 T] fun t => I (slopeDifference t) := by
    filter_upwards [approx.stateFromSlope, target.stateFromSlope] with t a b
    simp only [originalDifference, slopeDifference, I, Pi.sub_apply, map_sub, a, b]
  have exactTrace : EqOn originalDifference trace (Icc 0 T) :=
    unique originalDifference (approx.stateContinuous.sub target.stateContinuous) originalTrace
  refine ⟨fun _ ht => profileDifference_memLp approx target ht, ?_⟩
  intro t ht
  have atZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, horizon.le⟩
  have identity := energy 0 atZero t ht
  rw [← exactTrace ht, ← exactTrace atZero] at identity
  change ‖approx.stateTrace t - target.stateTrace t‖ ^ 2 -
    ‖approx.stateTrace 0 - target.stateTrace 0‖ ^ 2 = 2 * ∫ s in (0 : ℝ)..t, rhs s (slopeDifference s) at identity
  rw [← errorEnergy_eq_trace approx target ht, ← errorEnergy_eq_trace approx target atZero] at identity
  let work (p : ℝ × ℝ) := (K₁ p.1 p.2 * Vy p.1 p.2 - K p.1 p.2 * Uy p.1 p.2) * errorGradient Vy Uy p
  have gradLp := gradient_error_memLp approx target
  have f₁ : MemLp (fun p : ℝ × ℝ => K₁ p.1 p.2 * Vy p.1 p.2) 2 (prefixMeasure h T) :=
    approx.spaceTimeSlope.mul' approx.coefficient
  have f₂ : MemLp (fun p : ℝ × ℝ => K p.1 p.2 * Uy p.1 p.2) 2 (prefixMeasure h T) :=
    target.spaceTimeSlope.mul' target.coefficient
  have workFull : Integrable work (prefixMeasure h T) := (f₁.sub f₂).integrable_mul gradLp
  have restrict : prefixMeasure h t ≤ prefixMeasure h T :=
    Measure.restrict_mono_set _ (prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl)
  have workPrefix := workFull.mono_measure restrict
  have fubini : (∫ p, work p ∂prefixMeasure h t) =
      ∫ s in (0 : ℝ)..t, ∫ y, work (s, y) ∂depthMeasure h := by
    simpa only [intervalIntegral.integral_of_le depth, ← integral_Icc_eq_integral_Ioc] using
      prefix_integral_eq_iterated depth ht.1 workPrefix
  have action : (∫ s in (0 : ℝ)..t, rhs s (slopeDifference s)) =
      -(∫ p, work p ∂prefixMeasure h t) := by
    rw [fubini, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    have subinterval : Ioc (0 : ℝ) t ⊆ Icc 0 T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    exact ae_mono (Measure.restrict_mono_set _ subinterval) (action_eq_work approx target)
  have diffusion : Integrable (fun p : ℝ × ℝ => K₁ p.1 p.2 * errorGradient Vy Uy p ^ 2)
      (prefixMeasure h t) :=
    (gradLp.mono_measure restrict).integrable_sq.mul_of_top_right (approx.coefficient.mono_measure restrict)
  have mLp : MemLp (mismatch K₁ K Uy) 2 (prefixMeasure h T) :=
    target.spaceTimeSlope.mul' (approx.coefficient.sub target.coefficient)
  have cross : Integrable (fun p => mismatch K₁ K Uy p * errorGradient Vy Uy p) (prefixMeasure h t) :=
    (mLp.mono_measure restrict).integrable_mul (gradLp.mono_measure restrict)
  have split : (∫ p, work p ∂prefixMeasure h t) =
      (∫ p, K₁ p.1 p.2 * errorGradient Vy Uy p ^ 2 ∂prefixMeasure h t) +
        ∫ p, mismatch K₁ K Uy p * errorGradient Vy Uy p ∂prefixMeasure h t := by
    rw [← integral_add diffusion cross]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by unfold work errorGradient mismatch; ring
  rw [action, split] at identity
  simp only [sub_self, zero_mul, intervalIntegral.integral_zero, add_zero]
  linarith only [identity]

end Relative

/-- A family of actual weak slab solutions with the same original flux and
initial state supplies the timewise strong L² approximation directly. -/
theorem strong_of_weak_slabs {h T κ B : ℝ} {depth : 0 ≤ h}
    {V Vy Kₙ : ℕ → ℝ → ℝ → ℝ} {U Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (horizon : 0 < T) (positive : 0 < κ)
    (forcing : MemLp q 2 (timeMeasure 0 T))
    (approx : ∀ n, WeakSlabSolution h T depth (V n) (Vy n) (Kₙ n) q)
    (target : WeakSlabSolution h T depth U Uy K q)
    (initial : ∀ n, V n 0 =ᵐ[depthMeasure h] U 0)
    (elliptic : ∀ n, ∀ᵐ p ∂prefixMeasure h T, κ ≤ Kₙ n p.1 p.2)
    (bounds : ∀ n, ∀ᵐ p ∂prefixMeasure h T, ‖Kₙ n p.1 p.2‖ ≤ B)
    (coefficients : ∀ᵐ p ∂prefixMeasure h T, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2))) :
    ∀ t ∈ Icc 0 T, Tendsto (fun n => eLpNorm (V n t - U t) 2 (depthMeasure h)) atTop (𝓝 0) :=
  strong_at_all_prefixes positive initial
    (fun n => relative_energy_of_weak_slabs (approx n) target horizon forcing)
    elliptic (fun n => gradient_error_memLp (approx n) target)
    (fun n => (approx n).coefficient.1) target.coefficient.1 bounds coefficients target.spaceTimeSlope

end
end Navier.Semantics.DriftNearUniformWeakEnergy

/-- info: 'Navier.Semantics.DriftNearUniformWeakEnergy.gradient_error_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakEnergy.gradient_error_memLp

/-- info: 'Navier.Semantics.DriftNearUniformWeakEnergy.relative_energy_of_weak_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakEnergy.relative_energy_of_weak_slabs

/-- info: 'Navier.Semantics.DriftNearUniformWeakEnergy.strong_of_weak_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakEnergy.strong_of_weak_slabs
