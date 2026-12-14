import Navier.Semantics.FreeSurfaceModeWeakSolution

/-! Contraction and uniqueness for original weak histories with the same momentum load. -/

namespace Navier.Semantics.FreeSurfaceModeWeakUniqueness

open Set Filter MeasureTheory FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Any continuous trace of the actual weak equation has the physical energy identity. -/
theorem solution_energy_identity (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (U : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖U t‖ ^ 2 - ‖U s‖ ^ 2 + 2 * ∫ x in s..t, ‖formVelocity p k (u x)‖ ^ 2 =
        2 * ∫ x in s..t, f x (formVelocity p k (u x)) := by
  obtain ⟨D, _, _, energy, unique⟩ :=
    FreeSurfaceModeWeakEnergy.forced_weak_energy_representative p k ordered hf hu weak
  have same := unique U continuousU aeU
  intro s hs t ht
  have identity := energy s hs t ht
  simpa only [stateNormSq, ← physical_state_norm_sq, ← same ht, ← same hs] using identity

private theorem intervalIntegrable_of_time {E : Type*} [NormedAddCommGroup E]
    {a b s t : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  change IntegrableOn f (Icc a b) at hf
  exact hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))

/-- The physical work estimate controls state and velocity dissipation together. -/
theorem energy_dissipation_bound (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (U : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t‖ ^ 2 + (∫ x in s..t, ‖formVelocity p k (u x)‖ ^ 2) ≤
        ‖U s‖ ^ 2 + ∫ x in s..t, ‖f x‖ ^ 2 := by
  intro s hs t ht order
  have energy := solution_energy_identity p k ordered U hf hu weak continuousU aeU s hs t ht
  have work := intervalIntegrable_of_time
    (FreeSurfaceModeWeakEnergy.forcing_work_integrable p k hf hu) hs ht
  have dissipation := intervalIntegrable_of_time
    (FreeSurfaceModeWeakEnergy.dissipation_integrable p k hu) hs ht
  have force := intervalIntegrable_of_time (hf.integrable_norm_pow (by norm_num)) hs ht
  have young (x : ℝ) : 2 * f x (formVelocity p k (u x)) ≤
      ‖f x‖ ^ 2 + ‖formVelocity p k (u x)‖ ^ 2 := by
    have absolute := FreeSurfaceHilbertWeakEnergy.dual_action_young (f x) (formVelocity p k (u x))
    have signed := mul_le_mul_of_nonneg_left (le_abs_self (f x (formVelocity p k (u x))))
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have compared := intervalIntegral.integral_mono_on order (work.const_mul 2)
    (force.add dissipation) (fun x _ => young x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add force dissipation] at compared
  linarith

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

/-- Subtraction is derived from the two original compact-test identities. -/
theorem weak_derivative_sub (p : Point) (k : Frequency) (a b : ℝ)
    {u v : ℝ → W p k} {g h : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (hg : MemLp g 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u g) (weakV : HasWeakTimeDerivative p k a b v h) :
    HasWeakTimeDerivative p k a b (u - v) (g - h) := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro θ smooth compact support
  have hθ : MemLp θ 2 (timeMeasure a b) := continuousOn_memL2 smooth.continuous.continuousOn
  have hdθ : MemLp (deriv θ) 2 (timeMeasure a b) :=
    continuousOn_memL2 (smooth.continuous_deriv (by norm_num)).continuousOn
  have massSub := integral_sub (weighted_integrable ((formPivot p k).comp_memLp' hu) hdθ)
    (weighted_integrable ((formPivot p k).comp_memLp' hv) hdθ)
  have dualSub := integral_sub (weighted_integrable hg hθ) (weighted_integrable hh hθ)
  simp only [Function.comp_def] at massSub
  simp_rw [Pi.sub_apply, map_sub, smul_sub]
  rw [massSub, dualSub, (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mp weakU θ smooth compact support, (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mp weakV θ smooth compact support]
  abel

theorem same_forcing_difference (p : Point) (k : Frequency) (a b : ℝ)
    {f : ℝ → StrongDual ℝ (V p k)} {u v : ℝ → W p k}
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (weakV : HasWeakTimeDerivative p k a b v (evolutionRhs p k f v)) :
    HasWeakTimeDerivative p k a b (u - v) (fun t => -coupledForm p k ((u - v) t)) := by
  have difference := weak_derivative_sub p k a b hu hv
    (evolutionRhs_memL2 p k hf hu) (evolutionRhs_memL2 p k hf hv) weakU weakV
  have same : evolutionRhs p k f u - evolutionRhs p k f v =
      fun t => -coupledForm p k ((u - v) t) := by
    funext t
    simp only [Pi.sub_apply, evolutionRhs, map_sub]
    abel
  rwa [same] at difference

/-- The prescribed continuous traces contract at every pair of ordered times. -/
theorem same_forcing_contraction (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {u v : ℝ → W p k} (U V : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (weakV : HasWeakTimeDerivative p k a b v (evolutionRhs p k f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p k (v t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖U t - V t‖ ≤ ‖U s - V s‖ := by
  have weak := same_forcing_difference p k a b hf hu hv weakU weakV
  have zeroWeak : HasWeakTimeDerivative p k a b (u - v)
      (FreeSurfaceModeWeakEnergy.evolutionRhs p k (fun _ => 0) (u - v)) := by
    have zeroRhs : FreeSurfaceModeWeakEnergy.evolutionRhs p k (fun _ => 0) (u - v) =
        (fun t => -coupledForm p k ((u - v) t)) := by
      funext t
      simp only [FreeSurfaceModeWeakEnergy.evolutionRhs, map_zero, zero_sub]
    rw [zeroRhs]
    exact weak
  obtain ⟨D, continuousD, aeD, energy, unique⟩ :=
    FreeSurfaceModeWeakEnergy.forced_weak_energy_representative p k ordered
      (memLp_const (0 : StrongDual ℝ (FreeSurfaceModeFamily.V p k))) (hu.sub hv) zeroWeak
  have differenceAE : (U - V) =ᵐ[timeMeasure a b] fun t => stateInclusion p k ((u - v) t) := by
    filter_upwards [aeU, aeV] with t htU htV
    simp only [Pi.sub_apply, map_sub, htU, htV]
  have same := unique (U - V) (continuousU.sub continuousV) differenceAE
  intro s hs t ht timeOrder
  have identity := energy s hs t ht
  simp only [zero_apply, intervalIntegral.integral_zero, mul_zero,
    stateNormSq, ← physical_state_norm_sq] at identity
  rw [← same ht, ← same hs] at identity
  have nonnegative := intervalIntegral.integral_nonneg_of_forall (μ := volume) timeOrder
    (fun x => sq_nonneg ‖formVelocity p k ((u - v) x)‖)
  change ‖U t - V t‖ ≤ ‖U s - V s‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖U t - V t‖ ^ 2 - ‖U s - V s‖ ^ 2 + _ = 0 at identity
  linarith

theorem same_initial_unique (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {u v : ℝ → W p k} (U V : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (weakV : HasWeakTimeDerivative p k a b v (evolutionRhs p k f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p k (v t))
    (initial : U a = V a) : EqOn U V (Icc a b) := by
  have contraction := same_forcing_contraction p k ordered U V hf hu hv weakU weakV
    continuousU continuousV aeU aeV
  intro t ht
  have bound := contraction a ⟨le_rfl, ordered.le⟩ t ht ht.1
  rw [initial, sub_self, norm_zero] at bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))

theorem same_initial_raw_ae (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {u v : ℝ → W p k} (U V : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (weakV : HasWeakTimeDerivative p k a b v (evolutionRhs p k f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p k (v t))
    (initial : U a = V a) : u =ᵐ[timeMeasure a b] v := by
  have same := same_initial_unique p k ordered U V hf hu hv weakU weakV continuousU continuousV aeU aeV initial
  filter_upwards [aeU, aeV, ae_restrict_mem measurableSet_Icc] with t htU htV member
  apply stateInclusion_injective p k
  rw [← htU, ← htV, same member]

theorem weak_solution_exists_unique (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p k) :
    ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p k a b u (evolutionRhs p k f u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧ U a = initial ∧
      ∀ (v : ℝ → W p k) (V : ℝ → X p k), MemLp v 2 (timeMeasure a b) →
        HasWeakTimeDerivative p k a b v (evolutionRhs p k f v) → ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p k (v t)) → V a = initial →
        EqOn V U (Icc a b) ∧ (v =ᵐ[timeMeasure a b] u) := by
  obtain ⟨u, U, hu, weakU, continuousU, aeU, atInitial⟩ :=
    weak_solution_exists p k a b ordered f hf initial
  refine ⟨u, U, hu, weakU, continuousU, aeU, atInitial, ?_⟩
  intro v V hv weakV continuousV aeV initialV
  have initialEqual : V a = U a := initialV.trans atInitial.symm
  exact ⟨same_initial_unique p k ordered V U hf hv hu weakV weakU continuousV continuousU aeV aeU initialEqual,
    same_initial_raw_ae p k ordered V U hf hv hu weakV weakU continuousV continuousU aeV aeU initialEqual⟩

/-- Different loads are subtracted in their actual joint form-dual space. -/
theorem different_forcing_difference (p : Point) (k : Frequency) (a b : ℝ)
    {f g : ℝ → StrongDual ℝ (V p k)} {u v : ℝ → W p k}
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (weakV : HasWeakTimeDerivative p k a b v (evolutionRhs p k g v)) :
    HasWeakTimeDerivative p k a b (u - v) (evolutionRhs p k (f - g) (u - v)) := by
  have difference := weak_derivative_sub p k a b hu hv
    (evolutionRhs_memL2 p k hf hu) (evolutionRhs_memL2 p k hg hv) weakU weakV
  have rhs : evolutionRhs p k f u - evolutionRhs p k g v =
      evolutionRhs p k (f - g) (u - v) := by
    funext t
    simp only [Pi.sub_apply, evolutionRhs, map_sub]
    abel
  rwa [rhs] at difference

/-- Continuous dependence controls both the energy trace and velocity dissipation. -/
theorem load_comparison_dissipation (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p k)} {u v : ℝ → W p k} (U Z : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u))
    (weakV : HasWeakTimeDerivative p k a b v (evolutionRhs p k g v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousZ : ContinuousOn Z (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (aeZ : Z =ᵐ[timeMeasure a b] fun t => stateInclusion p k (v t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - Z t‖ ^ 2 + (∫ x in s..t, ‖formVelocity p k ((u - v) x)‖ ^ 2) ≤
        ‖U s - Z s‖ ^ 2 + ∫ x in s..t, ‖(f - g) x‖ ^ 2 := by
  have weak := different_forcing_difference p k a b hf hg hu hv weakU weakV
  have differenceAE : (U - Z) =ᵐ[timeMeasure a b] fun t => stateInclusion p k ((u - v) t) := by
    filter_upwards [aeU, aeZ] with t htU htZ
    simp only [Pi.sub_apply, map_sub, htU, htZ]
  exact energy_dissipation_bound p k ordered (U - Z) (hf.sub hg) (hu.sub hv) weak
    (continuousU.sub continuousZ) differenceAE

end

end Navier.Semantics.FreeSurfaceModeWeakUniqueness
