import Navier.Semantics.FreeSurfaceWeakLocalization
import Navier.Semantics.FreeSurfaceWeakEnergyRegressions
import Navier.Semantics.FreeSurfaceTimeRegularizationRegressions

/-! Affine histories, touching intervals and the obstruction to false gluing. -/

namespace Navier.Semantics.FreeSurfaceWeakLocalizationRegressions

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceHilbert FreeSurfaceStateSpace
  FreeSurfaceTimeRegularization FreeSurfaceWeakEnergy FreeSurfaceWeakEnergyRegressions
  FreeSurfaceTimeRegularizationRegressions FreeSurfaceWeakLocalization
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (memLp_const C).mono' (hf.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

theorem affine_touching_restrictions (p : Point) {A c B : ℝ} (before : A < c) (after : c < B) (v : W p) :
    HasWeakTimeDerivative p A c (fun t => t • v) (fun _ => formPivot p v) ∧
      HasWeakTimeDerivative p c B (fun t => t • v) (fun _ => formPivot p v) ∧
      ∃ U : ℝ → X p, ContinuousOn U (Icc A B) ∧
        EqOn U (fun t => stateInclusion p (t • v)) (Icc A B) ∧
        (∀ L R : ℝ → X p, ContinuousOn L (Icc A c) → ContinuousOn R (Icc c B) →
          (L =ᵐ[timeMeasure A c] fun t => stateInclusion p (t • v)) →
          (R =ᵐ[timeMeasure c B] fun t => stateInclusion p (t • v)) → L c = R c) := by
  have hu := continuous_memL2 (show ContinuousOn (fun t : ℝ => t • v) (Icc A B) by fun_prop)
  have hg : MemLp (fun _ : ℝ => formPivot p v) 2 (timeMeasure A B) := memLp_const _
  have weak := affine_form_history_has_actual_weak_derivative p (before.trans after) v
  have left := (localize p le_rfl after.le hu hg weak).2.2
  have right := (localize p before.le le_rfl hu hg weak).2.2
  obtain ⟨U, continuousU, _, _, _, unique⟩ := global_common_reference p (before.trans after) hu hg weak
  have agrees := (unique (fun t => stateInclusion p (t • v)) (by fun_prop) Filter.EventuallyEq.rfl).symm
  exact ⟨left, right, U, continuousU, agrees, fun L R hL hR aeL aeR =>
    adjacent_trace_values p before after hu hg weak L R hL hR aeL aeR⟩

theorem nonzero_affine_has_one_actual_trace (p : Point) (v : W p) (nonzero : v ≠ 0) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc (0 : ℝ) 2) ∧ U 0 = 0 ∧
      U 1 = stateInclusion p v ∧ U 2 = (2 : ℝ) • stateInclusion p v ∧ U 1 ≠ 0 ∧
      ‖U 2‖ ^ 2 - ‖U 0‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..2, formPivot p v (x • v) := by
  have hu := continuous_memL2 (show ContinuousOn (fun t : ℝ => t • v) (Icc (0 : ℝ) 2) by fun_prop)
  have hg : MemLp (fun _ : ℝ => formPivot p v) 2 (timeMeasure 0 2) := memLp_const _
  have weak := affine_form_history_has_actual_weak_derivative p (by norm_num : (0 : ℝ) < 2) v
  obtain ⟨U, continuousU, _, energy, _, unique⟩ := global_common_reference p (by norm_num : (0 : ℝ) < 2) hu hg weak
  have same := (unique (fun t => stateInclusion p (t • v)) (by fun_prop) Filter.EventuallyEq.rfl).symm
  have zero := same ⟨le_rfl, by norm_num⟩
  have one := same (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 2)
  have two := same ⟨by norm_num, le_rfl⟩
  dsimp only at zero one two
  simp only [zero_smul, map_zero] at zero
  simp only [one_smul] at one
  rw [map_smul] at two
  refine ⟨U, continuousU, zero, one, two, ?_, energy 0 ⟨le_rfl, by norm_num⟩ 2 ⟨by norm_num, le_rfl⟩⟩
  rw [one]
  intro vanished
  apply nonzero
  apply stateInclusion_injective p
  simpa only [map_zero] using vanished

theorem signed_height_affine_is_nonvacuous (p : Point) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc (0 : ℝ) 2) ∧ U 0 = 0 ∧
      U 1 = stateInclusion p (energyForm p 0 (WithLp.toLp 2 ![(1 : ℝ), -1])) ∧
      U 1 ≠ 0 ∧ ‖U 2‖ ^ 2 - ‖U 0‖ ^ 2 = 8 := by
  let z : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), -1]
  let v : W p := energyForm p 0 z
  have nonzero : v ≠ 0 := by
    intro equal
    have coordinate := congrArg (fun w => formHeightEnergy p w 0) equal
    norm_num [v, z, formHeightEnergy_energyForm] at coordinate
  obtain ⟨U, continuousU, zero, one, two, nonzeroU, _⟩ := nonzero_affine_has_one_actual_trace p v nonzero
  have normSq : ‖stateInclusion p v‖ ^ 2 = 2 := by
    rw [state_norm_sq, stateInclusion_velocity, stateInclusion_heightEnergy]
    simp only [v, formVelocity_energyForm, formHeightEnergy_energyForm, map_zero, norm_zero]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [z]
  refine ⟨U, continuousU, zero, one, nonzeroU, ?_⟩
  calc
    ‖U 2‖ ^ 2 - ‖U 0‖ ^ 2 = (2 * ‖stateInclusion p v‖) ^ 2 := by
      rw [two, zero, norm_smul]
      norm_num
    _ = 8 := by nlinarith [normSq]

theorem local_rhs_null_edit_keeps_original_identity (p : Point) {A a b B c : ℝ}
    (ordered : A < B) (left : A ≤ a) (right : b ≤ B) (v : W p) (edited : StrongDual ℝ (W p)) :
    MemLp (Function.update (fun _ : ℝ => formPivot p v) c edited) 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b (fun t => t • v)
        (Function.update (fun _ : ℝ => formPivot p v) c edited) := by
  have hu := continuous_memL2 (show ContinuousOn (fun t : ℝ => t • v) (Icc A B) by fun_prop)
  have hg : MemLp (fun _ : ℝ => formPivot p v) 2 (timeMeasure A B) := memLp_const _
  have aligned : (fun _ : ℝ => formPivot p v) =ᵐ[timeMeasure a b]
      Function.update (fun _ : ℝ => formPivot p v) c edited := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne c)] with t ht
    simp only [Function.update_of_ne ht]
  have result := localize_congr p left right hu hg
    (affine_form_history_has_actual_weak_derivative p ordered v) Filter.EventuallyEq.rfl aligned
  exact result.2

theorem null_edit_uses_the_same_zero_trace (p : Point) {A c B : ℝ}
    (before : A < c) (after : c < B) (v : W p) : endpointEdit p c v c = v ∧
      HasWeakTimeDerivative p A c (endpointEdit p c v) (fun _ => 0) ∧
      HasWeakTimeDerivative p c B (endpointEdit p c v) (fun _ => 0) ∧
      ∃ U : ℝ → X p, ContinuousOn U (Icc A B) ∧ EqOn U 0 (Icc A B) ∧ U c = 0 := by
  have globalAE : endpointEdit p c v =ᵐ[timeMeasure A B] 0 := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne c)] with t ht
    simp only [endpointEdit, Function.update_of_ne ht, Pi.zero_apply]
  have hu : MemLp (endpointEdit p c v) 2 (timeMeasure A B) := MemLp.zero.ae_eq globalAE.symm
  have hg : MemLp (fun _ : ℝ => (0 : StrongDual ℝ (W p))) 2 (timeMeasure A B) := memLp_const _
  have weak := HasWeakTimeDerivative.congr p (zero_weak_time_derivative p A B) globalAE.symm
    (Filter.EventuallyEq.rfl : (fun _ : ℝ => (0 : StrongDual ℝ (W p))) =ᵐ[timeMeasure A B] _)
  have left := (localize_congr p le_rfl after.le (MemLp.zero : MemLp (0 : ℝ → W p) 2 (timeMeasure A B))
    hg (zero_weak_time_derivative p A B) (ae_localize le_rfl after.le globalAE.symm) Filter.EventuallyEq.rfl).2.2
  have right := (localize p before.le le_rfl hu hg weak).2.2
  obtain ⟨U, continuousU, _, _, _, unique⟩ := global_common_reference p (before.trans after) hu hg weak
  have zeroRep : (0 : ℝ → X p) =ᵐ[timeMeasure A B] fun t => stateInclusion p (endpointEdit p c v t) := by
    filter_upwards [globalAE] with t ht
    change 0 = stateInclusion p (endpointEdit p c v t)
    change endpointEdit p c v t = 0 at ht
    rw [ht, map_zero]
  have same := (unique 0 continuousOn_const zeroRep).symm
  exact ⟨Function.update_self _ _ _, left, right, U, continuousU, same, same ⟨before.le, after.le⟩⟩

theorem unrelated_local_histories_do_not_glue (p : Point) {A c B : ℝ}
    (before : A < c) (after : c < B) (v : W p) (nonzero : v ≠ 0) :
    MemLp (interiorStep p c v) 2 (timeMeasure A B) ∧
      HasWeakTimeDerivative p A c (interiorStep p c v) (fun _ => 0) ∧
      HasWeakTimeDerivative p c B (interiorStep p c v) (fun _ => 0) ∧
      (0 : X p) ≠ stateInclusion p v ∧
      ¬HasWeakTimeDerivative p A B (interiorStep p c v) (fun _ => 0) := by
  have leftAE : (fun _ : ℝ => (0 : W p)) =ᵐ[timeMeasure A c] interiorStep p c v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [interiorStep, if_pos ht.2]
  have rightAE : (fun _ : ℝ => v) =ᵐ[timeMeasure c B] interiorStep p c v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne c)] with t ht ne
    have strict : c < t := lt_of_le_of_ne ht.1 ne.symm
    simp only [interiorStep, if_neg (not_le_of_gt strict)]
  have left := HasWeakTimeDerivative.congr p (zero_weak_time_derivative p A c) leftAE Filter.EventuallyEq.rfl
  have right := HasWeakTimeDerivative.congr p (constant_weak_time_derivative p after v) rightAE Filter.EventuallyEq.rfl
  refine ⟨interiorStep_memL2 p A B c v, left, right, ?_, interior_step_has_distributional_defect p before after v nonzero⟩
  intro equal
  apply nonzero
  apply stateInclusion_injective p
  simpa only [map_zero] using equal.symm

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B),
    timeMeasure a b ≤ timeMeasure A B :=
  @Navier.Semantics.FreeSurfaceWeakLocalization.timeMeasure_mono

example : ∀ {E : Type*} [NormedAddCommGroup E] {A a b B : ℝ}
    (left : A ≤ a) (right : b ≤ B) {f : ℝ → E} (hf : MemLp f 2 (timeMeasure A B)),
    MemLp f 2 (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceWeakLocalization.memL2_localize

example : ∀ {E : Type*} {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B)
    {f g : ℝ → E} (same : f =ᵐ[timeMeasure A B] g),
    f =ᵐ[timeMeasure a b] g :=
  @Navier.Semantics.FreeSurfaceWeakLocalization.ae_localize

example : ∀ (p : Point) {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (weak : HasWeakTimeDerivative p A B u g),
    HasWeakTimeDerivative p a b u g :=
  @Navier.Semantics.FreeSurfaceWeakLocalization.weak_derivative_localize

example : ∀ (p : Point) {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure A B)) (hg : MemLp g 2 (timeMeasure A B))
    (weak : HasWeakTimeDerivative p A B u g),
    MemLp u 2 (timeMeasure a b) ∧ MemLp g 2 (timeMeasure a b) ∧ HasWeakTimeDerivative p a b u g :=
  @Navier.Semantics.FreeSurfaceWeakLocalization.localize

example : ∀ (p : Point) {A a b B : ℝ} (left : A ≤ a) (right : b ≤ B)
    {u v : ℝ → W p} {g h : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure A B)) (hg : MemLp g 2 (timeMeasure A B))
    (weak : HasWeakTimeDerivative p A B u g)
    (uv : u =ᵐ[timeMeasure a b] v) (gh : g =ᵐ[timeMeasure a b] h),
    MemLp v 2 (timeMeasure a b) ∧ MemLp h 2 (timeMeasure a b) ∧ HasWeakTimeDerivative p a b v h :=
  @Navier.Semantics.FreeSurfaceWeakLocalization.localize_congr

example : ∀ (p : Point) {A B : ℝ} (ordered : A < B)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure A B)) (hg : MemLp g 2 (timeMeasure A B))
    (weak : HasWeakTimeDerivative p A B u g),
    ∃ U : ℝ → X p, ContinuousOn U (Icc A B) ∧
      (U =ᵐ[timeMeasure A B] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc A B, ∀ t ∈ Icc A B,
        ‖U t‖ ^ 2 - ‖U s‖ ^ 2 = 2 * ∫ x in s..t, g x (u x)) ∧
      (∀ a b : ℝ, A ≤ a → a < b → b ≤ B →
        ∀ h : ℝ → StrongDual ℝ (W p), (g =ᵐ[timeMeasure a b] h) →
          MemLp u 2 (timeMeasure a b) ∧ MemLp h 2 (timeMeasure a b) ∧
            HasWeakTimeDerivative p a b u h ∧ ContinuousOn U (Icc a b) ∧
            (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
            (∀ V : ℝ → X p, ContinuousOn V (Icc a b) →
              (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn V U (Icc a b))) ∧
      (∀ V : ℝ → X p, ContinuousOn V (Icc A B) →
        (V =ᵐ[timeMeasure A B] fun t => stateInclusion p (u t)) → EqOn V U (Icc A B)) :=
  @Navier.Semantics.FreeSurfaceWeakLocalization.global_common_reference

example : ∀ (p : Point) {A c B : ℝ} (before : A < c) (after : c < B)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure A B)) (hg : MemLp g 2 (timeMeasure A B))
    (weak : HasWeakTimeDerivative p A B u g) (leftTrace rightTrace : ℝ → X p)
    (leftContinuous : ContinuousOn leftTrace (Icc A c))
    (rightContinuous : ContinuousOn rightTrace (Icc c B))
    (leftAE : leftTrace =ᵐ[timeMeasure A c] fun t => stateInclusion p (u t))
    (rightAE : rightTrace =ᵐ[timeMeasure c B] fun t => stateInclusion p (u t)),
    leftTrace c = rightTrace c :=
  @Navier.Semantics.FreeSurfaceWeakLocalization.adjacent_trace_values

example : ∀ (p : Point) {A c B : ℝ} (before : A < c) (after : c < B) (v : W p),
    HasWeakTimeDerivative p A c (fun t => t • v) (fun _ => formPivot p v) ∧
      HasWeakTimeDerivative p c B (fun t => t • v) (fun _ => formPivot p v) ∧
      ∃ U : ℝ → X p, ContinuousOn U (Icc A B) ∧
        EqOn U (fun t => stateInclusion p (t • v)) (Icc A B) ∧
        (∀ L R : ℝ → X p, ContinuousOn L (Icc A c) → ContinuousOn R (Icc c B) →
          (L =ᵐ[timeMeasure A c] fun t => stateInclusion p (t • v)) →
          (R =ᵐ[timeMeasure c B] fun t => stateInclusion p (t • v)) → L c = R c) :=
  @Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.affine_touching_restrictions

example : ∀ (p : Point) (v : W p) (nonzero : v ≠ 0),
    ∃ U : ℝ → X p, ContinuousOn U (Icc (0 : ℝ) 2) ∧ U 0 = 0 ∧
      U 1 = stateInclusion p v ∧ U 2 = (2 : ℝ) • stateInclusion p v ∧ U 1 ≠ 0 ∧
      ‖U 2‖ ^ 2 - ‖U 0‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..2, formPivot p v (x • v) :=
  @Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.nonzero_affine_has_one_actual_trace

example : ∀ (p : Point),
    ∃ U : ℝ → X p, ContinuousOn U (Icc (0 : ℝ) 2) ∧ U 0 = 0 ∧
      U 1 = stateInclusion p (energyForm p 0 (WithLp.toLp 2 ![(1 : ℝ), -1])) ∧
      U 1 ≠ 0 ∧ ‖U 2‖ ^ 2 - ‖U 0‖ ^ 2 = 8 :=
  @Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.signed_height_affine_is_nonvacuous

example : ∀ (p : Point) {A a b B c : ℝ}
    (ordered : A < B) (left : A ≤ a) (right : b ≤ B) (v : W p) (edited : StrongDual ℝ (W p)),
    MemLp (Function.update (fun _ : ℝ => formPivot p v) c edited) 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b (fun t => t • v)
        (Function.update (fun _ : ℝ => formPivot p v) c edited) :=
  @Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.local_rhs_null_edit_keeps_original_identity

example : ∀ (p : Point) {A c B : ℝ}
    (before : A < c) (after : c < B) (v : W p),
    endpointEdit p c v c = v ∧
      HasWeakTimeDerivative p A c (endpointEdit p c v) (fun _ => 0) ∧
      HasWeakTimeDerivative p c B (endpointEdit p c v) (fun _ => 0) ∧
      ∃ U : ℝ → X p, ContinuousOn U (Icc A B) ∧ EqOn U 0 (Icc A B) ∧ U c = 0 :=
  @Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.null_edit_uses_the_same_zero_trace

example : ∀ (p : Point) {A c B : ℝ}
    (before : A < c) (after : c < B) (v : W p) (nonzero : v ≠ 0),
    MemLp (interiorStep p c v) 2 (timeMeasure A B) ∧
      HasWeakTimeDerivative p A c (interiorStep p c v) (fun _ => 0) ∧
      HasWeakTimeDerivative p c B (interiorStep p c v) (fun _ => 0) ∧
      (0 : X p) ≠ stateInclusion p v ∧
      ¬HasWeakTimeDerivative p A B (interiorStep p c v) (fun _ => 0) :=
  @Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.unrelated_local_histories_do_not_glue

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceWeakLocalizationRegressions

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalization.timeMeasure_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalization.timeMeasure_mono

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalization.memL2_localize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalization.memL2_localize

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalization.ae_localize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalization.ae_localize

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalization.weak_derivative_localize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalization.weak_derivative_localize

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalization.localize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalization.localize

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalization.localize_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalization.localize_congr

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalization.global_common_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalization.global_common_reference

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalization.adjacent_trace_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalization.adjacent_trace_values

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.affine_touching_restrictions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.affine_touching_restrictions

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.nonzero_affine_has_one_actual_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.nonzero_affine_has_one_actual_trace

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.signed_height_affine_is_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.signed_height_affine_is_nonvacuous

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.local_rhs_null_edit_keeps_original_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.local_rhs_null_edit_keeps_original_identity

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.null_edit_uses_the_same_zero_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.null_edit_uses_the_same_zero_trace

/-- info: 'Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.unrelated_local_histories_do_not_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakLocalizationRegressions.unrelated_local_histories_do_not_glue
