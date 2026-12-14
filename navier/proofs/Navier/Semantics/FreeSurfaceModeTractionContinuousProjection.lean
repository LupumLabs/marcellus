import Navier.Semantics.FreeSurfaceModeContinuousKinematics
import Navier.Semantics.FreeSurfaceModeTractionEvolution

/-! Longitudinal projection of the original continuous weak solution.
Physical normal and longitudinal tractions are preserved; transverse traction is erased. -/

namespace Navier.Semantics.FreeSurfaceModeTractionContinuousProjection

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeWeakUniqueness FreeSurfaceModeTraction
open FreeSurfaceModeTractionContinuous FreeSurfaceModeTractionEvolution
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Bounded pullback on the joint form dual used by the time equation. -/
def longitudinalDualPullback (p : Point) (k : Frequency) :
    StrongDual ℝ (W p k) →L[ℝ] StrongDual ℝ (W p k) :=
  (ContinuousLinearMap.compL ℝ (W p k) (W p k) ℝ).flip (stateFormLongitudinal p k)

theorem longitudinalDualPullback_apply (p : Point) (k : Frequency)
    (g : StrongDual ℝ (W p k)) (w : W p k) :
    longitudinalDualPullback p k g w = g (stateFormLongitudinal p k w) := rfl

theorem formPivot_longitudinal (p : Point) (k : Frequency) (w : W p k) :
    formPivot p k (stateFormLongitudinal p k w) =
      longitudinalDualPullback p k (formPivot p k w) := by
  ext q
  change pivot p k (stateInclusion p k (stateFormLongitudinal p k w)) q =
    pivot p k (stateInclusion p k w) (stateFormLongitudinal p k q)
  rw [stateInclusion_longitudinal, pivot_longitudinal]

theorem evolutionRhs_longitudinal (p : Point) (k : Frequency)
    (f : ℝ → StrongDual ℝ (V p k)) (u : ℝ → W p k) (r : ℝ) :
    evolutionRhs p k (fun s => longitudinalLoadPullback p k (f s))
      (fun s => stateFormLongitudinal p k (u s)) r =
        longitudinalDualPullback p k (evolutionRhs p k f u r) := by
  ext q
  simp only [evolutionRhs, sub_apply, longitudinalDualPullback_apply,
    momentumInsert_longitudinal, coupledForm_longitudinal]

private theorem continuousOn_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (memLp_const C).mono' (hf.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem weighted_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ)
    {θ : ℝ → ℝ} (hθ : MemLp θ 2 μ) : Integrable (fun t => θ t • f t) μ :=
  memLp_one_iff_integrable.mp (show MemLp (fun t => θ t • f t) 1 μ from hf.smul hθ)

/-- The projection transports the compact-test equation through a bounded dual map. -/
theorem weak_derivative_longitudinal (p : Point) (k : Frequency) {a b : ℝ}
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g) :
    HasWeakTimeDerivative p k a b (fun r => stateFormLongitudinal p k (u r))
      (fun r => longitudinalDualPullback p k (g r)) := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro θ smooth compact support
  have hθ : MemLp θ 2 (timeMeasure a b) := continuousOn_memL2 smooth.continuous.continuousOn
  have hdθ : MemLp (deriv θ) 2 (timeMeasure a b) :=
    continuousOn_memL2 (smooth.continuous_deriv (by norm_num)).continuousOn
  have massIntegrable := weighted_integrable ((formPivot p k).comp_memLp' hu) hdθ
  have dualIntegrable := weighted_integrable hg hθ
  simp only [Function.comp_def] at massIntegrable
  have original := (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mp weak
    θ smooth compact support
  have mapped := congrArg (longitudinalDualPullback p k) original
  rw [map_neg, ← (longitudinalDualPullback p k).integral_comp_comm massIntegrable,
    ← (longitudinalDualPullback p k).integral_comp_comm dualIntegrable] at mapped
  simpa only [map_smul, formPivot_longitudinal] using mapped

theorem projected_memL2 (p : Point) (k : Frequency) {a b : ℝ} {u : ℝ → W p k}
    (hu : MemLp u 2 (timeMeasure a b)) :
    MemLp (fun r => stateFormLongitudinal p k (u r)) 2 (timeMeasure a b) :=
  (stateFormLongitudinal p k).comp_memLp' hu

theorem projected_load_memL2 (p : Point) (k : Frequency) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p k)} (hf : MemLp f 2 (timeMeasure a b)) :
    MemLp (fun r => longitudinalLoadPullback p k (f r)) 2 (timeMeasure a b) :=
  (longitudinalLoadPullback p k).comp_memLp' hf

theorem projected_continuous (p : Point) (k : Frequency) {a b : ℝ} {U : ℝ → X p k}
    (continuousU : ContinuousOn U (Icc a b)) :
    ContinuousOn (fun r => stateLongitudinal p k (U r)) (Icc a b) :=
  (stateLongitudinal p k).continuous.comp_continuousOn continuousU

theorem projected_ae (p : Point) (k : Frequency) {a b : ℝ} {u : ℝ → W p k}
    {U : ℝ → X p k}
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) :
    (fun r => stateLongitudinal p k (U r)) =ᵐ[timeMeasure a b]
      fun r => stateInclusion p k (stateFormLongitudinal p k (u r)) := by
  filter_upwards [aeU] with r hr
  rw [hr, stateInclusion_longitudinal]

/-- The projected raw history and continuous trace solve the projected actual load. -/
theorem projected_weak_solution (p : Point) (k : Frequency) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u)) :
    HasWeakTimeDerivative p k a b (fun r => stateFormLongitudinal p k (u r))
      (evolutionRhs p k (fun r => longitudinalLoadPullback p k (f r))
        (fun r => stateFormLongitudinal p k (u r))) := by
  have projected := weak_derivative_longitudinal p k hu
    (FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hf hu) weak
  simpa only [← evolutionRhs_longitudinal] using projected

/-- Equality is pointwise for projected energy states and a.e. for raw form histories.
Only the projected loads need agree a.e.; the original loads may differ. -/
theorem longitudinal_solution_unique (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p k)} {u v : ℝ → W p k} (U Z : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (weakZ : HasWeakTimeDerivative p k a b v (evolutionRhs p k g v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousZ : ContinuousOn Z (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (aeZ : Z =ᵐ[timeMeasure a b] fun r => stateInclusion p k (v r))
    (initial : stateLongitudinal p k (U a) = stateLongitudinal p k (Z a))
    (loads : (fun r => longitudinalLoadPullback p k (f r)) =ᵐ[timeMeasure a b]
      fun r => longitudinalLoadPullback p k (g r)) :
    EqOn (fun r => stateLongitudinal p k (U r)) (fun r => stateLongitudinal p k (Z r)) (Icc a b) ∧
      ((fun r => stateFormLongitudinal p k (u r)) =ᵐ[timeMeasure a b]
        fun r => stateFormLongitudinal p k (v r)) := by
  have projectedU := projected_weak_solution p k hf hu weakU
  have projectedZ := projected_weak_solution p k hg hv weakZ
  have rhsEqual : evolutionRhs p k (fun r => longitudinalLoadPullback p k (g r))
      (fun r => stateFormLongitudinal p k (v r)) =ᵐ[timeMeasure a b]
        evolutionRhs p k (fun r => longitudinalLoadPullback p k (f r))
          (fun r => stateFormLongitudinal p k (v r)) := by
    filter_upwards [loads] with r hr
    simp only [evolutionRhs, hr]
  have projectedZ' := projectedZ.congr (stateInclusion p k) ae_eq_rfl rhsEqual
  exact ⟨same_initial_unique p k ordered _ _ (projected_load_memL2 p k hf)
      (projected_memL2 p k hu) (projected_memL2 p k hv) projectedU projectedZ'
      (projected_continuous p k continuousU) (projected_continuous p k continuousZ)
      (projected_ae p k aeU) (projected_ae p k aeZ) initial,
    same_initial_raw_ae p k ordered _ _ (projected_load_memL2 p k hf)
      (projected_memL2 p k hu) (projected_memL2 p k hv) projectedU projectedZ'
      (projected_continuous p k continuousU) (projected_continuous p k continuousZ)
      (projected_ae p k aeU) (projected_ae p k aeZ) initial⟩

theorem longitudinal_energy_height_unique (p : Point) (k : Frequency) {a b : ℝ}
    {U Z : ℝ → X p k}
    (same : EqOn (fun r => stateLongitudinal p k (U r))
      (fun r => stateLongitudinal p k (Z r)) (Icc a b)) :
    (∀ r ∈ Icc a b, ‖stateLongitudinal p k (U r)‖ ^ 2 = ‖stateLongitudinal p k (Z r)‖ ^ 2) ∧
      EqOn (fun r => physicalHeight p k (U r)) (fun r => physicalHeight p k (Z r)) (Icc a b) := by
  refine ⟨fun r hr => congrArg (fun x : X p k => ‖x‖ ^ 2) (same hr), ?_⟩
  intro r hr
  simpa only [stateLongitudinal_physicalHeight] using congrArg (physicalHeight p k) (same hr)

theorem physicalLoad_longitudinal (p : Point) (k : Frequency) (n l t : ℝ → PhaseVector) (r : ℝ) :
    longitudinalLoadPullback p k (physicalLoad p k n l t r) =
      physicalLoad p k n l (fun _ => 0) r :=
  longitudinalLoadPullback_tractionLoad p k (n r) (l r) (t r)

/-- Arbitrary temporal transverse input does not change the longitudinal solution or surface. -/
theorem transverse_surface_independence (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {n l t s : ℝ → PhaseVector} {u v : ℝ → W p k} (U Z : ℝ → X p k)
    (hn : MemLp n 2 (timeMeasure a b)) (hl : MemLp l 2 (timeMeasure a b))
    (ht : MemLp t 2 (timeMeasure a b)) (hs : MemLp s 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k (physicalLoad p k n l t) u))
    (weakZ : HasWeakTimeDerivative p k a b v (evolutionRhs p k (physicalLoad p k n l s) v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousZ : ContinuousOn Z (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (aeZ : Z =ᵐ[timeMeasure a b] fun r => stateInclusion p k (v r))
    (initial : stateLongitudinal p k (U a) = stateLongitudinal p k (Z a)) :
    EqOn (fun r => stateLongitudinal p k (U r)) (fun r => stateLongitudinal p k (Z r)) (Icc a b) ∧
      (∀ r ∈ Icc a b, ‖stateLongitudinal p k (U r)‖ ^ 2 = ‖stateLongitudinal p k (Z r)‖ ^ 2) ∧
      EqOn (fun r => physicalHeight p k (U r)) (fun r => physicalHeight p k (Z r)) (Icc a b) ∧
      ((fun r => stateFormLongitudinal p k (u r)) =ᵐ[timeMeasure a b]
        fun r => stateFormLongitudinal p k (v r)) := by
  have loads : (fun r => longitudinalLoadPullback p k (physicalLoad p k n l t r)) =ᵐ[timeMeasure a b]
      fun r => longitudinalLoadPullback p k (physicalLoad p k n l s r) :=
    ae_of_all _ (fun r => by
      dsimp only
      rw [physicalLoad_longitudinal, physicalLoad_longitudinal])
  obtain ⟨same, raw⟩ := longitudinal_solution_unique p k ordered U Z
    (physicalLoad_memL2 p k hn hl ht) (physicalLoad_memL2 p k hn hl hs)
    hu hv weakU weakZ continuousU continuousZ aeU aeZ initial loads
  obtain ⟨energy, height⟩ := longitudinal_energy_height_unique p k same
  exact ⟨same, energy, height, raw⟩

private theorem constant_form_weak (p : Point) (k : Frequency) {a b : ℝ}
    (ordered : a < b) (w : W p k) :
    HasWeakTimeDerivative p k a b (fun _ => w) (fun _ => 0) := by
  intro θ smooth _ support
  have atA : θ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : θ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc a b) => (smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    ((smooth.continuous_deriv (by norm_num)).intervalIntegrable a b)
  have integral : (∫ r, deriv θ r ∂timeMeasure a b) = 0 := by
    rw [timeMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ordered.le,
      ftc, atA, atB, sub_self]
  rw [integral_smul_const, integral, zero_smul]
  simp

theorem zero_solution_weak (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b) :
    HasWeakTimeDerivative p k a b (fun _ => 0)
      (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) (fun _ => 0)) (fun _ => 0)) := by
  have rhs : evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) (fun _ => 0))
      (fun _ => 0) = fun _ => 0 := by
    funext r
    simp only [evolutionRhs, physicalLoad, tractionLoad, map_zero, add_zero, sub_zero]
  rw [rhs]
  exact constant_form_weak p k ordered 0

/-- Pure transverse forcing has zero surface, while the transverse energy remains unrestricted. -/
theorem pure_transverse_zero_surface (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {t : ℝ → PhaseVector} {u : ℝ → W p k} (U : ℝ → X p k)
    (ht : MemLp t 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) t) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (initial : stateLongitudinal p k (U a) = 0) :
    (∀ r ∈ Icc a b, stateLongitudinal p k (U r) = 0) ∧
      (∀ r ∈ Icc a b, physicalHeight p k (U r) = 0) ∧
      ((fun r => stateFormLongitudinal p k (u r)) =ᵐ[timeMeasure a b] fun _ => 0) := by
  obtain ⟨same, _, height, raw⟩ := transverse_surface_independence p k ordered U (fun _ => 0)
    (memLp_const _) (memLp_const _) ht (memLp_const _) hu (memLp_const _) weak
    (zero_solution_weak p k ordered) continuousU continuousOn_const aeU
    (ae_of_all _ (fun _ => (map_zero _).symm)) (by simpa only [map_zero] using initial)
  exact ⟨fun r hr => by simpa only [map_zero] using same hr,
    fun r hr => by simpa only [map_zero] using height hr,
    by simpa only [map_zero] using raw⟩

theorem pressure_equilibrium_weak (p : Point) (k : Frequency) {a b : ℝ}
    (ordered : a < b) (n : PhaseVector) :
    HasWeakTimeDerivative p k a b (fun _ => pressureForm p k n)
      (evolutionRhs p k (physicalLoad p k (fun _ => n) (fun _ => 0) (fun _ => 0))
        (fun _ => pressureForm p k n)) := by
  have rhs : evolutionRhs p k (physicalLoad p k (fun _ => n) (fun _ => 0) (fun _ => 0))
      (fun _ => pressureForm p k n) = fun _ => 0 := by
    funext r
    simp only [evolutionRhs, physicalLoad, tractionLoad, map_zero, add_zero,
      pressureForm_balance, sub_self]
  rw [rhs]
  exact constant_form_weak p k ordered (pressureForm p k n)

theorem pressureState_longitudinal (p : Point) (k : Frequency) (n : PhaseVector) :
    stateLongitudinal p k (pressureState p k n) = pressureState p k n := by
  rw [pressureState, stateLongitudinal_encodeState, map_zero]

/-- Arbitrary L2 transverse tractions and transverse initial energy preserve pressure height. -/
theorem pressure_equilibrium_transverse_robust (p : Point) (k : Frequency) {a b : ℝ}
    (ordered : a < b) (n : PhaseVector) {t : ℝ → PhaseVector} {u : ℝ → W p k}
    (U : ℝ → X p k) (ht : MemLp t 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u
      (evolutionRhs p k (physicalLoad p k (fun _ => n) (fun _ => 0) t) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r))
    (initial : stateLongitudinal p k (U a) = pressureState p k n) :
    (∀ r ∈ Icc a b, stateLongitudinal p k (U r) = pressureState p k n) ∧
      (∀ r ∈ Icc a b, physicalHeight p k (U r) = pressureHeight p k n) ∧
      ((fun r => stateFormLongitudinal p k (u r)) =ᵐ[timeMeasure a b]
        fun _ => stateFormLongitudinal p k (pressureForm p k n)) := by
  obtain ⟨same, _, height, raw⟩ := transverse_surface_independence p k ordered U
    (fun _ => pressureState p k n) (memLp_const _) (memLp_const _) ht (memLp_const _)
    hu (memLp_const _) weak (pressure_equilibrium_weak p k ordered n)
    continuousU continuousOn_const aeU
    (ae_of_all _ (fun _ => (pressureForm_inclusion p k n).symm))
    (initial.trans (pressureState_longitudinal p k n).symm)
  exact ⟨fun r hr => (same hr).trans (pressureState_longitudinal p k n),
    fun r hr => (height hr).trans (pressureState_physicalHeight p k n), raw⟩

end
end Navier.Semantics.FreeSurfaceModeTractionContinuousProjection
