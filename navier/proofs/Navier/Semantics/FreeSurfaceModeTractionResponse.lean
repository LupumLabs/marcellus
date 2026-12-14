import Navier.Semantics.FreeSurfaceModeContinuousKinematics

/-! Response to prescribed traction from the zero joint state.
The work is evaluated on the admitted form history, never on a detecting test. -/

namespace Navier.Semantics.FreeSurfaceModeTractionResponse

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTraction FreeSurfaceModeTractionContinuous FreeSurfaceModeContinuousKinematics
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem intervalIntegral_congr_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s t : ℝ} {f g : ℝ → E} (same : f =ᵐ[timeMeasure a b] g)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ r in s..t, f r) = ∫ r in s..t, g r := by
  apply intervalIntegral.integral_congr_ae_restrict
  exact ae_restrict_of_ae_restrict_of_subset
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) same

private theorem intervalIntegral_eq_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (order : a ≤ b) (f : ℝ → E) :
    (∫ r in a..b, f r) = ∫ r, f r ∂timeMeasure a b := by
  rw [timeMeasure, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le order]

/-- From zero joint initial state, zero accumulated actual work forces the whole
continuous state and its raw form representative to vanish on the interval. -/
theorem zero_work_rigidity (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (U : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (initial : U a = 0)
    (zeroWork : (∫ r in a..b, f r (formVelocity p k (u r))) = 0) :
    EqOn U (fun _ => 0) (Icc a b) ∧ (u =ᵐ[timeMeasure a b] fun _ => 0) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ordered.le⟩
  have hb : b ∈ Icc a b := ⟨ordered.le, le_rfl⟩
  have energy := FreeSurfaceModeWeakUniqueness.solution_energy_identity p k ordered U
    hf hu weak continuousU aeU
  have last := energy a ha b hb
  rw [initial, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, zeroWork, mul_zero] at last
  have nonnegative := intervalIntegral.integral_nonneg_of_forall (μ := volume) ordered.le
    (fun r => sq_nonneg ‖formVelocity p k (u r)‖)
  have zeroDissipation : (∫ r in a..b, ‖formVelocity p k (u r)‖ ^ 2) = 0 := by
    nlinarith [sq_nonneg ‖U b‖]
  have zeroSquare : (fun r => ‖formVelocity p k (u r)‖ ^ 2) =ᵐ[timeMeasure a b] fun _ => 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg ‖formVelocity p k (u r)‖)
      (FreeSurfaceModeWeakEnergy.dissipation_integrable p k hu)).mp
    rw [← intervalIntegral_eq_time ordered.le, zeroDissipation]
  have zeroVelocity : (fun r => formVelocity p k (u r)) =ᵐ[timeMeasure a b] fun _ => 0 := by
    filter_upwards [zeroSquare] with r hr
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (formVelocity p k (u r))]
  have rawWork : (fun r => f r (formVelocity p k (u r))) =ᵐ[timeMeasure a b] fun _ => 0 := by
    filter_upwards [zeroVelocity] with r hr
    rw [hr, map_zero]
  have zeroState : EqOn U (fun _ => 0) (Icc a b) := by
    intro r hr
    have prefixWork := intervalIntegral_congr_time rawWork ha hr
    rw [intervalIntegral.integral_zero] at prefixWork
    have prefixIdentity := energy a ha r hr
    rw [initial, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, prefixWork, mul_zero] at prefixIdentity
    have prefixNonnegative := intervalIntegral.integral_nonneg_of_forall (μ := volume) hr.1
      (fun x => sq_nonneg ‖formVelocity p k (u x)‖)
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (U r)]
  refine ⟨zeroState, ?_⟩
  filter_upwards [aeU, ae_restrict_mem measurableSet_Icc] with r hr member
  apply stateInclusion_injective p k
  rw [← hr, zeroState member, map_zero]

/-- Null changes to the prescribed load cannot create a response from rest. -/
theorem ae_zero_load_from_rest (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (U : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (initial : U a = 0) (zeroLoad : f =ᵐ[timeMeasure a b] fun _ => 0) :
    EqOn U (fun _ => 0) (Icc a b) ∧ (u =ᵐ[timeMeasure a b] fun _ => 0) := by
  have workAE : (fun r => f r (formVelocity p k (u r))) =ᵐ[timeMeasure a b] fun _ => 0 := by
    filter_upwards [zeroLoad] with r hr
    simp only [hr, zero_apply]
  have zeroWork := intervalIntegral_congr_time workAE ⟨le_rfl, ordered.le⟩ ⟨ordered.le, le_rfl⟩
  rw [intervalIntegral.integral_zero] at zeroWork
  exact zero_work_rigidity p k ordered U hf hu weak continuousU aeU initial zeroWork

/-- A zero-work trajectory from rest cannot have a nonzero time-integrated load
on any velocity test. The temporal test is the existing boundary formula's constant one. -/
theorem integrated_load_eq_zero_of_zero_work (p : Point) (k : Frequency) {a b : ℝ}
    (ordered : a < b) {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (U : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (initial : U a = 0)
    (zeroWork : (∫ r in a..b, f r (formVelocity p k (u r))) = 0) :
    ∀ v : V p k, (∫ r in a..b, f r v) = 0 := by
  obtain ⟨zeroState, zeroRaw⟩ := zero_work_rigidity p k ordered U hf hu weak continuousU aeU initial zeroWork
  have hg := FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hf hu
  have boundary := FreeSurfaceModeWeakTraceFormula.boundary_formula p k ordered hu hg weak
    U continuousU aeU (fun _ => 1) contDiff_const
  simp only [deriv_const, zero_smul, integral_zero, one_smul, zero_add,
    zeroState ⟨ordered.le, le_rfl⟩, zeroState ⟨le_rfl, ordered.le⟩, map_zero, sub_zero] at boundary
  intro v
  have tested := congrArg (fun ell : StrongDual ℝ (W p k) => ell (energyForm p k v 0)) boundary
  rw [ContinuousLinearMap.integral_apply (hg.integrable (by norm_num))] at tested
  have same : (fun r => evolutionRhs p k f u r (energyForm p k v 0)) =ᵐ[timeMeasure a b]
      fun r => f r v := by
    filter_upwards [zeroRaw] with r hr
    simp only [evolutionRhs, hr, map_zero, sub_zero, momentumInsert_apply, formVelocity_energyForm]
  rw [integral_congr_ae same] at tested
  rw [intervalIntegral_eq_time ordered.le]
  exact tested

/-- Detection concerns only the prescribed load. Strict positivity is concluded
for work on the actual admitted history, with no supplied nontrivial response. -/
theorem work_pos_of_integrated_load_ne_zero (p : Point) (k : Frequency) {a b : ℝ}
    (ordered : a < b) {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (U : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (initial : U a = 0)
    (detect : ∃ v : V p k, (∫ r in a..b, f r v) ≠ 0) :
    0 < ∫ r in a..b, f r (formVelocity p k (u r)) := by
  have energy := FreeSurfaceModeWeakUniqueness.solution_energy_identity p k ordered U
    hf hu weak continuousU aeU a ⟨le_rfl, ordered.le⟩ b ⟨ordered.le, le_rfl⟩
  rw [initial, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at energy
  have dissipation := intervalIntegral.integral_nonneg_of_forall (μ := volume) ordered.le
    (fun r => sq_nonneg ‖formVelocity p k (u r)‖)
  have nonnegative : 0 ≤ ∫ r in a..b, f r (formVelocity p k (u r)) := by
    nlinarith [sq_nonneg ‖U b‖]
  by_contra notPositive
  have zeroWork := le_antisymm (le_of_not_gt notPositive) nonnegative
  obtain ⟨v, nonzero⟩ := detect
  exact nonzero (integrated_load_eq_zero_of_zero_work p k ordered U hf hu weak continuousU aeU
    initial zeroWork v)

/-- An a.e. constant normal traction pairs exactly with physical height change.
Endpoints use the continuous state; raw form values are used only under the integral. -/
theorem constant_normal_work_eq_height (p : Point) (k : Frequency) {a b : ℝ}
    {n : ℝ → PhaseVector} {u : ℝ → W p k} (U : ℝ → X p k) (q : PhaseVector)
    (hn : MemLp n 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (physicalLoad p k n (fun _ => 0) (fun _ => 0)) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (constant : n =ᵐ[timeMeasure a b] fun _ => q) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (∫ r in s..t, physicalWork p k n (fun _ => 0) (fun _ => 0) u r) =
        inner ℝ q (physicalHeight p k (U t) - physicalHeight p k (U s)) := by
  intro s hs t ht
  have height := physical_traction_integrated_height p k U hn (memLp_const _) (memLp_const _)
    hu weak continuousU aeU s hs t ht
  have same : (fun r => physicalWork p k n (fun _ => 0) (fun _ => 0) u r) =ᵐ[timeMeasure a b]
      fun r => inner ℝ q (normalTrace p k (velocity p k (U r))) := by
    filter_upwards [constant, aeU] with r hnR huR
    simp only [physicalWork, hnR, inner_zero_left, add_zero, huR, stateInclusion_velocity,
      normalVelocityTrace_inclusion]
  rw [intervalIntegral_congr_time same hs ht, height]
  have traceIntegrable : IntervalIntegrable
      (fun r => normalTrace p k (velocity p k (U r))) volume s t :=
    (((normalTrace p k).continuous.comp_continuousOn
      ((velocity p k).continuous.comp_continuousOn continuousU)).mono
        (uIcc_subset_Icc hs ht)).intervalIntegrable
  exact (innerSL ℝ q).intervalIntegral_comp_comm traceIntegrable

end
end Navier.Semantics.FreeSurfaceModeTractionResponse
