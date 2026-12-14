import Navier.Semantics.FreeSurfaceWeakEnergy

/-! Mass pairing, traces and actual weak-history regression cases. -/

namespace Navier.Semantics.FreeSurfaceWeakEnergyRegressions

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace
open FreeSurfaceTimeRegularization FreeSurfaceWeakEnergy FreeSurfaceCellCertificate FreeSurfacePhysical
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem mass_gram_uses_actual_height_weight (p : Point) (v w : V p) (eta xi : PhaseVector) :
    formPivot p (encodeForm p v eta) (encodeForm p w xi) =
      inner ℝ (inclusion p v) (inclusion p w) + kappa p.1 * inner ℝ eta xi := by
  rw [formPivot_apply, stateInclusion_encodeForm, stateInclusion_encodeForm, encodeState_inner]

theorem affine_derivative_has_factor_two_mass_gram (p : Point) (v0 v1 : W p) (t : ℝ) :
    HasDerivAt (fun s => ‖stateInclusion p (v0 + s • v1)‖ ^ 2)
      (2 * (inner ℝ (stateInclusion p v1) (stateInclusion p v0) +
        t * ‖stateInclusion p v1‖ ^ 2)) t := by
  have affine : HasDerivAt (fun s : ℝ => v0 + s • v1) v1 t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v1).const_add v0
  have derivative := classical_energy_derivative p (fun s => v0 + s • v1) v1 (formPivot p v1) t affine rfl
  have evaluation : formPivot p v1 (v0 + t • v1) =
      inner ℝ (stateInclusion p v1) (stateInclusion p v0) + t * ‖stateInclusion p v1‖ ^ 2 := by
    rw [formPivot_apply, map_add, map_smul, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [evaluation] at derivative
  exact derivative

theorem affine_interval_identity_is_oriented (p : Point) {a b s t : ℝ}
    (v0 v1 : W p) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖stateInclusion p (v0 + t • v1)‖ ^ 2 - ‖stateInclusion p (v0 + s • v1)‖ ^ 2 =
      2 * ∫ x in s..t, formPivot p v1 (v0 + x • v1) := by
  apply classical_energy_identity p (fun x => v0 + x • v1) (fun _ => v1)
    (fun _ => formPivot p v1) ?_ continuousOn_const (fun _ _ => rfl) hs ht
  intro x _
  simpa only [one_smul, id_eq] using ((hasDerivAt_id x).smul_const v1).const_add v0

theorem trace_estimate_uses_both_graph_norms (p : Point) {a b t : ℝ} (hab : a < b)
    (v dv : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (derivative : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (continuousDual : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot p (dv x) = g x) (ht : t ∈ Icc a b) :
    ‖stateInclusion p (v t)‖ ^ 2 ≤
      ((b - a)⁻¹ + 1) * (∫ x in Icc a b, ‖v x‖ ^ 2) + ∫ x in Icc a b, ‖g x‖ ^ 2 :=
  classical_interval_trace_bound p hab v dv g derivative continuousDual graph ht

theorem zero_weak_time_derivative (p : Point) (a b : ℝ) :
    HasWeakTimeDerivative p a b (fun _ => 0) (fun _ => 0) := by
  intro theta _ _ _
  simp

theorem constant_weak_time_derivative (p : Point) {a b : ℝ} (hab : a < b) (v : W p) :
    HasWeakTimeDerivative p a b (fun _ => v) (fun _ => 0) := by
  intro theta smooth _ support
  have atA : theta a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : theta b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc a b) => (smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    ((smooth.continuous_deriv (by norm_num)).intervalIntegrable a b)
  have derivativeIntegral : (∫ t, deriv theta t ∂timeMeasure a b) = 0 := by
    rw [timeMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      ftc, atA, atB, sub_self]
  rw [integral_smul_const, derivativeIntegral, zero_smul]
  simp

theorem constant_history_has_actual_weak_representative (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      EqOn U (fun _ => stateInclusion p v) (Icc a b) := by
  obtain ⟨U, continuousU, _, _, unique⟩ := weak_energy_representative p hab
    (memLp_const v) (memLp_const (0 : StrongDual ℝ (W p))) (constant_weak_time_derivative p hab v)
  exact ⟨U, continuousU, (unique (fun _ => stateInclusion p v) continuousOn_const (ae_of_all _ (fun _ => rfl))).symm⟩

theorem zero_history_has_zero_continuous_trace (p : Point) {a b : ℝ} (hab : a < b) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧ EqOn U 0 (Icc a b) := by
  obtain ⟨U, continuousU, _, _, unique⟩ := weak_energy_representative p hab
    (memLp_const (0 : W p)) (memLp_const (0 : StrongDual ℝ (W p))) (zero_weak_time_derivative p a b)
  refine ⟨U, continuousU, ?_⟩
  have zeroRep : (0 : ℝ → X p) =ᵐ[timeMeasure a b] fun t => stateInclusion p (0 : W p) := by
    exact ae_of_all _ (fun _ => (map_zero (stateInclusion p)).symm)
  exact (unique 0 continuousOn_const zeroRep).symm

def endpointEdit (p : Point) (a : ℝ) (v : W p) : ℝ → W p := Function.update (fun _ => 0) a v

theorem endpointEdit_ae_zero (p : Point) (a b : ℝ) (v : W p) :
    endpointEdit p a v =ᵐ[timeMeasure a b] 0 := by
  change endpointEdit p a v =ᵐ[volume.restrict (Icc a b)] 0
  filter_upwards [ae_restrict_of_ae (volume.ae_ne a)] with t ht
  exact Function.update_of_ne ht _ _

theorem null_endpoint_edit_preserves_actual_weak_trace (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p) :
    endpointEdit p a v a = v ∧
      ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (endpointEdit p a v t)) ∧
        EqOn U 0 (Icc a b) := by
  have aeZero := endpointEdit_ae_zero p a b v
  have hu : MemLp (endpointEdit p a v) 2 (timeMeasure a b) := MemLp.zero.ae_eq aeZero.symm
  have weak := HasWeakTimeDerivative.congr p (zero_weak_time_derivative p a b) aeZero.symm
    (Filter.EventuallyEq.rfl : (fun _ : ℝ => (0 : StrongDual ℝ (W p))) =ᵐ[timeMeasure a b] _)
  obtain ⟨U, continuousU, aeU, _, unique⟩ := weak_energy_representative p hab hu
    (memLp_const (0 : StrongDual ℝ (W p))) weak
  have zeroRep : (0 : ℝ → X p) =ᵐ[timeMeasure a b]
      fun t => stateInclusion p (endpointEdit p a v t) := by
    filter_upwards [aeZero] with t ht
    change 0 = stateInclusion p (endpointEdit p a v t)
    change endpointEdit p a v t = 0 at ht
    rw [ht, map_zero]
  exact ⟨Function.update_self _ _ _, U, continuousU, aeU, (unique 0 continuousOn_const zeroRep).symm⟩

theorem continuous_representatives_agree_at_both_endpoints (p : Point) {a b : ℝ}
    (hab : a < b) (u : ℝ → W p) (U V : ℝ → X p)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) : U a = V a ∧ U b = V b := by
  have same := continuous_representative_unique p hab u U V hU hV aeU aeV
  exact ⟨same ⟨le_rfl, hab.le⟩, same ⟨hab.le, le_rfl⟩⟩

theorem endpoint_energy_accepts_arbitrary_X_initial_value (p : Point) {a b : ℝ}
    (hab : a < b) {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g) (initial : X p) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (U a = initial → ∀ t ∈ Icc a b, ‖U t‖ ^ 2 = ‖initial‖ ^ 2 +
        2 * ∫ x in a..t, g x (u x)) := by
  obtain ⟨U, continuousU, aeU, energy, _⟩ := weak_energy_representative p hab hu hg weak
  refine ⟨U, continuousU, aeU, ?_⟩
  intro atA t ht
  have identity := energy a ⟨le_rfl, hab.le⟩ t ht
  rw [atA] at identity
  linarith

theorem dual_action_L1_membership_is_derived (p : Point) {a b : ℝ}
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b)) :
    Integrable (fun t => g t (u t)) (timeMeasure a b) :=
  dual_action_integrable p _ u g hu hg

def interiorStep (p : Point) (c : ℝ) (v : W p) (t : ℝ) : W p := if t ≤ c then 0 else v

theorem interiorStep_memL2 (p : Point) (a b c : ℝ) (v : W p) :
    MemLp (interiorStep p c v) 2 (timeMeasure a b) := by
  have measurable : AEStronglyMeasurable (interiorStep p c v) (timeMeasure a b) := by
    change AEStronglyMeasurable ((Iic c).piecewise (fun _ => (0 : W p)) (fun _ => v)) _
    exact AEStronglyMeasurable.piecewise measurableSet_Iic aestronglyMeasurable_const aestronglyMeasurable_const
  apply MemLp.of_bound measurable ‖v‖
  apply ae_of_all
  intro t
  by_cases ht : t ≤ c
  · simpa only [interiorStep, if_pos ht, norm_zero] using norm_nonneg v
  · simp only [interiorStep, if_neg ht, le_rfl]

theorem interior_step_classical_derivative_is_zero_ae (p : Point) (a b c : ℝ) (v : W p) :
    ∀ᵐ t ∂(timeMeasure a b), HasDerivAt (interiorStep p c v) 0 t := by
  change ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (interiorStep p c v) 0 t
  filter_upwards [ae_restrict_of_ae (volume.ae_ne c)] with t ht
  rcases lt_or_gt_of_ne ht with before | after
  · apply (hasDerivAt_const t (0 : W p)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds before] with s hs
    simp only [interiorStep, if_pos hs.le]
  · apply (hasDerivAt_const t v).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds after] with s hs
    simp only [interiorStep, if_neg (not_le_of_gt hs)]

theorem interior_step_has_distributional_defect (p : Point) {a b c : ℝ}
    (before : a < c) (after : c < b) (v : W p) (nonzero : v ≠ 0) :
    ¬HasWeakTimeDerivative p a b (interiorStep p c v) (fun _ => 0) := by
  intro weak
  obtain ⟨U, continuousU, aeU, _, _⟩ := weak_energy_representative p (before.trans after)
    (interiorStep_memL2 p a b c v) (memLp_const (0 : StrongDual ℝ (W p))) weak
  change U =ᵐ[volume.restrict (Icc a b)] fun t => stateInclusion p (interiorStep p c v t) at aeU
  have leftSubset : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl after.le
  have rightSubset : Icc c b ⊆ Icc a b := Icc_subset_Icc before.le le_rfl
  have leftAE : U =ᵐ[volume.restrict (Icc a c)] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset leftSubset aeU,
      ae_restrict_mem measurableSet_Icc] with t h ht
    simpa only [interiorStep, if_pos ht.2, map_zero] using h
  have rightAE : U =ᵐ[volume.restrict (Icc c b)] fun _ => stateInclusion p v := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset rightSubset aeU,
      ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne c)] with t h ht ne
    have strict : c < t := lt_of_le_of_ne ht.1 ne.symm
    simpa only [interiorStep, if_neg (not_le_of_gt strict)] using h
  have leftEq := Measure.eqOn_Icc_of_ae_eq volume before.ne leftAE (continuousU.mono leftSubset) continuousOn_const
  have rightEq := Measure.eqOn_Icc_of_ae_eq volume after.ne rightAE (continuousU.mono rightSubset) continuousOn_const
  have atLeft := leftEq ⟨before.le, le_rfl⟩
  have atRight := rightEq ⟨le_rfl, after.le⟩
  apply nonzero
  apply stateInclusion_injective p
  rw [map_zero]
  exact atRight.symm.trans atLeft

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (p : Point) (v w : W p),
    formPivot p v w = inner ℝ (stateInclusion p v) (stateInclusion p w) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.formPivot_apply

example : ∀ (p : Point) (v : W p),
    ‖formPivot p v‖ ≤ ‖v‖ :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.formPivot_norm_le

example : ∀ (p : Point) (r : StrongDual ℝ (W p)) (v : W p),
    2 * |r v| ≤ ‖v‖ ^ 2 + ‖r‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_young

example : ∀ (p : Point) (v : ℝ → W p) (v' : W p)
    (g : StrongDual ℝ (W p)) (t : ℝ) (hv : HasDerivAt v v' t)
    (hg : formPivot p v' = g),
    HasDerivAt (fun s => ‖stateInclusion p (v s)‖ ^ 2) (2 * g (v t)) t :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.classical_energy_derivative

example : ∀ (p : Point) {a b s t : ℝ}
    (v dv : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hg : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot p (dv x) = g x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b),
    ‖stateInclusion p (v t)‖ ^ 2 - ‖stateInclusion p (v s)‖ ^ 2 =
      2 * ∫ x in s..t, g x (v x) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.classical_energy_identity

example : ∀ (p : Point) {a b s t : ℝ}
    (v dv : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hg : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot p (dv x) = g x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b),
    |‖stateInclusion p (v t)‖ ^ 2 - ‖stateInclusion p (v s)‖ ^ 2| ≤
      ∫ x in Icc a b, (‖v x‖ ^ 2 + ‖g x‖ ^ 2) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.classical_energy_variation_bound

example : ∀ (p : Point) {a b t : ℝ} (hab : a < b)
    (v dv : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hg : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot p (dv x) = g x) (ht : t ∈ Icc a b),
    ‖stateInclusion p (v t)‖ ^ 2 ≤
      ((b - a)⁻¹ + 1) * (∫ x in Icc a b, ‖v x‖ ^ 2) +
        ∫ x in Icc a b, ‖g x‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.classical_interval_trace_bound

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (U V : ℝ → X p)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)),
    EqOn U V (Icc a b) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.continuous_representative_unique

example : ∀ (p : Point),
    StrongDual ℝ (W p) →L[ℝ] W p →L[ℝ] ℝ :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.dualEvaluation

example : ∀ (p : Point) (μ : Measure ℝ)
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ),
    MemLp (fun t => g t (u t)) 1 μ :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_memL1

example : ∀ (p : Point) (μ : Measure ℝ)
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ),
    Integrable (fun t => g t (u t)) μ :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_integrable

example : ∀ (p : Point) (μ : Measure ℝ)
    (v : ℕ → ℝ → W p) (h : ℕ → ℝ → StrongDual ℝ (W p))
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (hv : ∀ n, MemLp (v n) 2 μ) (hh : ∀ n, MemLp (h n) 2 μ)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (cv : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0))
    (ch : Tendsto (fun n => eLpNorm (h n - g) 2 μ) atTop (𝓝 0)),
    Tendsto (fun n => eLpNorm (fun t => h n t (v n t) - g t (u t)) 1 μ) atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_L1_tendsto

example : ∀ {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (f : ℝ → ℝ),
    (∫ x in s..t, f x) = (∫ x in Ioc s t, f x ∂timeMeasure a b) -
      ∫ x in Ioc t s, f x ∂timeMeasure a b :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.interval_integral_restrict

example : ∀ {a b s t : ℝ}
    (f : ℕ → ℝ → ℝ) (f0 : ℝ → ℝ)
    (hf : ∀ n, MemLp (f n) 1 (timeMeasure a b))
    (hf0 : MemLp f0 1 (timeMeasure a b))
    (converges : Tendsto (fun n => eLpNorm (f n - f0) 1 (timeMeasure a b)) atTop (𝓝 0))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b),
    Tendsto (fun n => ∫ x in s..t, f n x) atTop (𝓝 (∫ x in s..t, f0 x)) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.interval_integral_tendsto_of_L1

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (v dv : ℕ → ℝ → W p) (h : ℕ → ℝ → StrongDual ℝ (W p))
    (derivative : ∀ n t, t ∈ Icc a b → HasDerivAt (v n) (dv n t) t)
    (continuousDual : ∀ n, ContinuousOn (h n) (Icc a b))
    (graph : ∀ n t, t ∈ Icc a b → formPivot p (dv n t) = h n t)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hh : ∀ n, MemLp (h n) 2 (timeMeasure a b))
    (cv : CauchySeq (fun n => (hv n).toLp (v n)))
    (ch : CauchySeq (fun n => (hh n).toLp (h n))),
    UniformCauchySeqOn (fun n t => stateInclusion p (v n t)) atTop (Icc a b) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.graph_uniformCauchy_of_L2Cauchy

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (v dv : ℕ → ℝ → W p) (h : ℕ → ℝ → StrongDual ℝ (W p))
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (derivative : ∀ n t, t ∈ Icc a b → HasDerivAt (v n) (dv n t) t)
    (continuousDual : ∀ n, ContinuousOn (h n) (Icc a b))
    (graph : ∀ n t, t ∈ Icc a b → formPivot p (dv n t) = h n t)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hh : ∀ n, MemLp (h n) 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (cv : Tendsto (fun n => eLpNorm (v n - u) 2 (timeMeasure a b)) atTop (𝓝 0))
    (ch : Tendsto (fun n => eLpNorm (h n - g) 2 (timeMeasure a b)) atTop (𝓝 0)),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      TendstoUniformlyOn (fun n t => stateInclusion p (v n t)) U atTop (Icc a b) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.uniform_limit_of_graph_approximation

example : ∀ (p : Point) {a b : ℝ}
    (v : ℕ → ℝ → W p) (u : ℝ → W p) (U : ℝ → X p)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b))
    (cv : Tendsto (fun n => eLpNorm (v n - u) 2 (timeMeasure a b)) atTop (𝓝 0))
    (uniform : TendstoUniformlyOn (fun n t => stateInclusion p (v n t)) U atTop (Icc a b)),
    U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.uniform_limit_ae_of_L2

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (v dv : ℕ → ℝ → W p) (h : ℕ → ℝ → StrongDual ℝ (W p))
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (derivative : ∀ n t, t ∈ Icc a b → HasDerivAt (v n) (dv n t) t)
    (continuousDual : ∀ n, ContinuousOn (h n) (Icc a b))
    (graph : ∀ n t, t ∈ Icc a b → formPivot p (dv n t) = h n t)
    (hv : ∀ n, MemLp (v n) 2 (timeMeasure a b))
    (hh : ∀ n, MemLp (h n) 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (cv : Tendsto (fun n => eLpNorm (v n - u) 2 (timeMeasure a b)) atTop (𝓝 0))
    (ch : Tendsto (fun n => eLpNorm (h n - g) 2 (timeMeasure a b)) atTop (𝓝 0)),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, g x (u x)) ∧
      (∀ V : ℝ → X p, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn V U (Icc a b)) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.energy_representative_of_graph_approximation

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, g x (u x)) ∧
      (∀ V : ℝ → X p, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn V U (Icc a b)) :=
  @Navier.Semantics.FreeSurfaceWeakEnergy.weak_energy_representative

example : ∀ (p : Point) (v w : V p) (eta xi : PhaseVector),
    formPivot p (encodeForm p v eta) (encodeForm p w xi) =
      inner ℝ (inclusion p v) (inclusion p w) + kappa p.1 * inner ℝ eta xi :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.mass_gram_uses_actual_height_weight

example : ∀ (p : Point) (v0 v1 : W p) (t : ℝ),
    HasDerivAt (fun s => ‖stateInclusion p (v0 + s • v1)‖ ^ 2)
      (2 * (inner ℝ (stateInclusion p v1) (stateInclusion p v0) +
        t * ‖stateInclusion p v1‖ ^ 2)) t :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.affine_derivative_has_factor_two_mass_gram

example : ∀ (p : Point) {a b s t : ℝ}
    (v0 v1 : W p) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b),
    ‖stateInclusion p (v0 + t • v1)‖ ^ 2 - ‖stateInclusion p (v0 + s • v1)‖ ^ 2 =
      2 * ∫ x in s..t, formPivot p v1 (v0 + x • v1) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.affine_interval_identity_is_oriented

example : ∀ (p : Point) {a b t : ℝ} (hab : a < b)
    (v dv : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (derivative : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (continuousDual : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot p (dv x) = g x) (ht : t ∈ Icc a b),
    ‖stateInclusion p (v t)‖ ^ 2 ≤
      ((b - a)⁻¹ + 1) * (∫ x in Icc a b, ‖v x‖ ^ 2) + ∫ x in Icc a b, ‖g x‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.trace_estimate_uses_both_graph_norms

example : ∀ (p : Point) (a b : ℝ),
    HasWeakTimeDerivative p a b (fun _ => 0) (fun _ => 0) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.zero_weak_time_derivative

example : ∀ (p : Point) {a b : ℝ} (hab : a < b) (v : W p),
    HasWeakTimeDerivative p a b (fun _ => v) (fun _ => 0) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.constant_weak_time_derivative

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      EqOn U (fun _ => stateInclusion p v) (Icc a b) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.constant_history_has_actual_weak_representative

example : ∀ (p : Point) {a b : ℝ} (hab : a < b),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧ EqOn U 0 (Icc a b) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.zero_history_has_zero_continuous_trace

example : ∀ (p : Point) (a : ℝ) (v : W p),
    ℝ → W p :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.endpointEdit

example : ∀ (p : Point) (a b : ℝ) (v : W p),
    endpointEdit p a v =ᵐ[timeMeasure a b] 0 :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.endpointEdit_ae_zero

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p),
    endpointEdit p a v a = v ∧
      ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (endpointEdit p a v t)) ∧
        EqOn U 0 (Icc a b) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.null_endpoint_edit_preserves_actual_weak_trace

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (u : ℝ → W p) (U V : ℝ → X p)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)),
    U a = V a ∧ U b = V b :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.continuous_representatives_agree_at_both_endpoints

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g) (initial : X p),
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (U a = initial → ∀ t ∈ Icc a b, ‖U t‖ ^ 2 = ‖initial‖ ^ 2 +
        2 * ∫ x in a..t, g x (u x)) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.endpoint_energy_accepts_arbitrary_X_initial_value

example : ∀ (p : Point) {a b : ℝ}
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b)),
    Integrable (fun t => g t (u t)) (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.dual_action_L1_membership_is_derived

example : ∀ (p : Point) (c : ℝ) (v : W p) (t : ℝ),
    W p :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interiorStep

example : ∀ (p : Point) (a b c : ℝ) (v : W p),
    MemLp (interiorStep p c v) 2 (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interiorStep_memL2

example : ∀ (p : Point) (a b c : ℝ) (v : W p),
    ∀ᵐ t ∂(timeMeasure a b), HasDerivAt (interiorStep p c v) 0 t :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interior_step_classical_derivative_is_zero_ae

example : ∀ (p : Point) {a b c : ℝ}
    (before : a < c) (after : c < b) (v : W p) (nonzero : v ≠ 0),
    ¬HasWeakTimeDerivative p a b (interiorStep p c v) (fun _ => 0) :=
  @Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interior_step_has_distributional_defect

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceWeakEnergyRegressions

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.formPivot_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.formPivot_apply

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.formPivot_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.formPivot_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_young

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.classical_energy_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.classical_energy_derivative

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.classical_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.classical_energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.classical_energy_variation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.classical_energy_variation_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.classical_interval_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.classical_interval_trace_bound

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.continuous_representative_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.continuous_representative_unique

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.dualEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.dualEvaluation

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_memL1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_memL1

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_integrable

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_L1_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.dual_action_L1_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.interval_integral_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.interval_integral_restrict

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.interval_integral_tendsto_of_L1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.interval_integral_tendsto_of_L1

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.graph_uniformCauchy_of_L2Cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.graph_uniformCauchy_of_L2Cauchy

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.uniform_limit_of_graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.uniform_limit_of_graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.uniform_limit_ae_of_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.uniform_limit_ae_of_L2

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.energy_representative_of_graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.energy_representative_of_graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergy.weak_energy_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergy.weak_energy_representative

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.mass_gram_uses_actual_height_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.mass_gram_uses_actual_height_weight

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.affine_derivative_has_factor_two_mass_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.affine_derivative_has_factor_two_mass_gram

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.affine_interval_identity_is_oriented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.affine_interval_identity_is_oriented

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.trace_estimate_uses_both_graph_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.trace_estimate_uses_both_graph_norms

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.zero_weak_time_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.zero_weak_time_derivative

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.constant_weak_time_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.constant_weak_time_derivative

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.constant_history_has_actual_weak_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.constant_history_has_actual_weak_representative

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.zero_history_has_zero_continuous_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.zero_history_has_zero_continuous_trace

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.endpointEdit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.endpointEdit

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.endpointEdit_ae_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.endpointEdit_ae_zero

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.null_endpoint_edit_preserves_actual_weak_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.null_endpoint_edit_preserves_actual_weak_trace

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.continuous_representatives_agree_at_both_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.continuous_representatives_agree_at_both_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.endpoint_energy_accepts_arbitrary_X_initial_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.endpoint_energy_accepts_arbitrary_X_initial_value

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.dual_action_L1_membership_is_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.dual_action_L1_membership_is_derived

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interiorStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interiorStep

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interiorStep_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interiorStep_memL2

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interior_step_classical_derivative_is_zero_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interior_step_classical_derivative_is_zero_ae

/-- info: 'Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interior_step_has_distributional_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakEnergyRegressions.interior_step_has_distributional_defect
