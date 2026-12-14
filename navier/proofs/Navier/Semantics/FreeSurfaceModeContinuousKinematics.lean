import Navier.Semantics.FreeSurfaceModeTractionContinuous

/-! Integrated physical kinematics for the continuous modal energy trace. -/

namespace Navier.Semantics.FreeSurfaceModeContinuousKinematics

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTractionContinuous
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem timeMeasure_mono {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B) :
    timeMeasure a b ≤ timeMeasure A B :=
  Measure.restrict_mono_set volume (Icc_subset_Icc left right)

theorem memL2_localize {E : Type*} [NormedAddCommGroup E] {A a b B : ℝ}
    (left : A ≤ a) (right : b ≤ B) {f : ℝ → E} (hf : MemLp f 2 (timeMeasure A B)) :
    MemLp f 2 (timeMeasure a b) := hf.mono_measure (timeMeasure_mono left right)

theorem ae_localize {E : Type*} {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B)
    {f g : ℝ → E} (same : f =ᵐ[timeMeasure A B] g) : f =ᵐ[timeMeasure a b] g :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc left right) same

private theorem test_zero_outside {a b : ℝ} {θ : ℝ → ℝ}
    (support : tsupport θ ⊆ Ioo a b) {t : ℝ} (outside : t ∉ Icc a b) :
    θ t = 0 ∧ deriv θ t = 0 := by
  have notSupport : t ∉ tsupport θ := fun h => outside (Ioo_subset_Icc_self (support h))
  refine ⟨?_, deriv_of_notMem_tsupport notSupport⟩
  by_contra nonzero
  exact notSupport (subset_tsupport θ nonzero)

private theorem integral_localize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B) (f : ℝ → E)
    (zeroOutside : ∀ t ∉ Icc a b, f t = 0) :
    (∫ t, f t ∂timeMeasure A B) = ∫ t, f t ∂timeMeasure a b :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc left right) (fun t h => zeroOutside t h.2)

/-- The original compact-test equation restricts to every closed subinterval. -/
theorem weak_derivative_localize (p : Point) (k : Frequency) {A a b B : ℝ}
    (left : A ≤ a) (right : b ≤ B)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (weak : HasWeakTimeDerivative p k A B u g) : HasWeakTimeDerivative p k a b u g := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b u g).mpr
  intro θ smooth compact support
  have outerSupport : tsupport θ ⊆ Ioo A B := fun _ h =>
    ⟨left.trans_lt (support h).1, (support h).2.trans_le right⟩
  have first := integral_localize left right (fun t => deriv θ t • formPivot p k (u t))
    (fun t ht => by rw [(test_zero_outside support ht).2, zero_smul])
  have second := integral_localize left right (fun t => θ t • g t)
    (fun t ht => by rw [(test_zero_outside support ht).1, zero_smul])
  rw [← first, ← second]
  exact (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k A B u g).mp weak
    θ smooth compact outerSupport

theorem pivot_height_test (p : Point) (k : Frequency) (x : X p k) (z : PhaseVector) :
    pivot p k x (energyForm p k 0 z) = inner ℝ (heightEnergy p k x) z := by
  simp only [pivot_apply, state_inner, stateInclusion_velocity, formVelocity_energyForm,
    map_zero, inner_zero_right, stateInclusion_heightEnergy, formHeightEnergy_energyForm,
    zero_add]

/-- A pure height test removes every momentum load, including both physical shears. -/
theorem evolutionRhs_height_test (p : Point) (k : Frequency)
    (f : ℝ → StrongDual ℝ (V p k)) (u : ℝ → W p k) (r : ℝ) (z : PhaseVector) :
    evolutionRhs p k f u r (energyForm p k 0 z) =
      inner ℝ (energyNormalTrace p k (inclusion p k (formVelocity p k (u r)))) z := by
  simp only [evolutionRhs, sub_apply, momentumInsert_apply, formVelocity_energyForm,
    map_zero, coupledForm_apply, inner_zero_right, formHeightEnergy_energyForm,
    zero_add, zero_sub, neg_neg]

private theorem integrated_heightEnergy_ordered (p : Point) (k : Frequency)
    {a b s t : ℝ} {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (U : ℝ → X p k) (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s < t) :
    heightEnergy p k (U t) - heightEnergy p k (U s) =
      ∫ r in s..t, energyNormalTrace p k (velocity p k (U r)) := by
  have subset := Icc_subset_Icc hs.1 ht.2
  have localU := memL2_localize hs.1 ht.2 hu
  have localG := memL2_localize hs.1 ht.2 (FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hf hu)
  have localAE := ae_localize hs.1 ht.2 aeU
  have boundary := FreeSurfaceModeWeakTraceFormula.boundary_formula p k order localU localG
    (weak_derivative_localize p k hs.1 ht.2 weak) U (continuousU.mono subset) localAE
    (fun _ => 1) contDiff_const
  simp only [deriv_const, zero_smul, integral_zero, one_smul, zero_add] at boundary
  have traceContinuous := (energyNormalTrace p k).continuous.comp_continuousOn
    ((velocity p k).continuous.comp_continuousOn (continuousU.mono subset))
  have traceIntegrable : IntegrableOn
      (fun r => energyNormalTrace p k (velocity p k (U r))) (Icc s t) volume :=
    traceContinuous.integrableOn_Icc
  apply ext_inner_right ℝ
  intro z
  have tested := congrArg (fun ell : StrongDual ℝ (W p k) => ell (energyForm p k 0 z)) boundary
  rw [ContinuousLinearMap.integral_apply (localG.integrable (by norm_num)), sub_apply,
    pivot_height_test, pivot_height_test] at tested
  simp_rw [evolutionRhs_height_test] at tested
  have sameIntegrals : (∫ r, inner ℝ (energyNormalTrace p k
      (inclusion p k (formVelocity p k (u r)))) z ∂timeMeasure s t) =
      ∫ r, inner ℝ (energyNormalTrace p k (velocity p k (U r))) z ∂timeMeasure s t := by
    apply integral_congr_ae
    filter_upwards [localAE] with r hr
    rw [hr, stateInclusion_velocity]
  rw [sameIntegrals] at tested
  rw [inner_sub_left]
  rw [← tested]
  change (∫ r in Icc s t, inner ℝ (energyNormalTrace p k (velocity p k (U r))) z) = _
  rw [intervalIntegral.integral_of_le order.le, ← integral_Icc_eq_integral_Ioc]
  simpa only [real_inner_comm] using integral_inner traceIntegrable z

/-- Height is the signed integral of the normal trace of the continuous velocity.
Both endpoints use the energy trace, with no evaluation of the raw form history. -/
theorem integrated_heightEnergy (p : Point) (k : Frequency)
    {a b : ℝ} {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (U : ℝ → X p k) (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      heightEnergy p k (U t) - heightEnergy p k (U s) =
        ∫ r in s..t, energyNormalTrace p k (velocity p k (U r)) := by
  intro s hs t ht
  rcases lt_trichotomy s t with order | rfl | order
  · exact integrated_heightEnergy_ordered p k U hf hu weak continuousU aeU hs ht order
  · simp only [sub_self, intervalIntegral.integral_same]
  · have reversed := integrated_heightEnergy_ordered p k U hf hu weak continuousU aeU ht hs order
    rw [intervalIntegral.integral_symm, ← reversed, neg_sub]

/-- Physical height obeys kinematics for every admitted depth/frequency and signed interval. -/
theorem integrated_physicalHeight (p : Point) (k : Frequency)
    {a b : ℝ} {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (U : ℝ → X p k) (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      physicalHeight p k (U t) - physicalHeight p k (U s) =
        ∫ r in s..t, normalTrace p k (velocity p k (U r)) := by
  intro s hs t ht
  have height := integrated_heightEnergy p k U hf hu weak continuousU aeU s hs t ht
  simp only [energyNormalTrace_apply, intervalIntegral.integral_smul] at height
  have scaled := congrArg (fun z : PhaseVector => (heightScale p k)⁻¹ • z) height
  simpa only [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt (heightScale_pos p k)), one_smul,
    physicalHeight, smul_apply] using scaled

theorem physical_traction_integrated_height (p : Point) (k : Frequency)
    {a b : ℝ} {n l t : ℝ → PhaseVector} {u : ℝ → W p k} (U : ℝ → X p k)
    (hn : MemLp n 2 (timeMeasure a b)) (hl : MemLp l 2 (timeMeasure a b))
    (ht : MemLp t 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (physicalLoad p k n l t) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) :
    ∀ s ∈ Icc a b, ∀ r ∈ Icc a b,
      physicalHeight p k (U r) - physicalHeight p k (U s) =
        ∫ x in s..r, normalTrace p k (velocity p k (U x)) :=
  integrated_physicalHeight p k U (physicalLoad_memL2 p k hn hl ht) hu weak continuousU aeU

/-- The height has the normal velocity as derivative within the closed time interval,
including its one-sided endpoints. This uses only the continuous kinetic trace. -/
theorem physicalHeight_hasDerivWithinAt (p : Point) (k : Frequency)
    {a b : ℝ} (ordered : a < b) {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (U : ℝ → X p k) (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (r : ℝ) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun s => physicalHeight p k (U s))
      (normalTrace p k (velocity p k (U r))) (Icc a b) r := by
  letI : Fact (r ∈ Icc a b) := ⟨hr⟩
  have continuousTrace := (normalTrace p k).continuous.comp_continuousOn
    ((velocity p k).continuous.comp_continuousOn continuousU)
  have integrable : IntervalIntegrable (fun s => normalTrace p k (velocity p k (U s))) volume a r := by
    apply ContinuousOn.intervalIntegrable
    exact continuousTrace.mono (uIcc_subset_Icc ⟨le_rfl, ordered.le⟩ hr)
  have derivative := intervalIntegral.integral_hasDerivWithinAt_right integrable
    (s := Icc a b) (t := Icc a b)
    (continuousTrace.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
    (continuousTrace r hr)
  have sumDerivative := derivative.const_add (physicalHeight p k (U a))
  apply sumDerivative.congr_of_mem _ hr
  intro s hs
  exact (sub_eq_iff_eq_add.mp
    (integrated_physicalHeight p k U hf hu weak continuousU aeU a ⟨le_rfl, ordered.le⟩ s hs)).trans
      (add_comm _ _)

end
end Navier.Semantics.FreeSurfaceModeContinuousKinematics
