import Navier.Semantics.FreeSurfaceEvolutionWeakSolution
import Navier.Semantics.FreeSurfaceWeakStability

/-! Contraction and uniqueness for original weak histories with the same momentum load. -/

namespace Navier.Semantics.FreeSurfaceEvolutionUniqueness

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace
  FreeSurfaceTimeRegularization FreeSurfaceEvolutionWeakSolution
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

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
theorem weak_derivative_sub (p : Point) (a b : ℝ)
    {u v : ℝ → W p} {g h : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (hg : MemLp g 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u g) (weakV : HasWeakTimeDerivative p a b v h) :
    HasWeakTimeDerivative p a b (u - v) (g - h) := by
  intro θ smooth compact support
  have hθ : MemLp θ 2 (timeMeasure a b) := continuousOn_memL2 smooth.continuous.continuousOn
  have hdθ : MemLp (deriv θ) 2 (timeMeasure a b) :=
    continuousOn_memL2 (smooth.continuous_deriv (by norm_num)).continuousOn
  have massSub := integral_sub (weighted_integrable ((formPivot p).comp_memLp' hu) hdθ)
    (weighted_integrable ((formPivot p).comp_memLp' hv) hdθ)
  have dualSub := integral_sub (weighted_integrable hg hθ) (weighted_integrable hh hθ)
  simp only [Function.comp_def] at massSub
  simp_rw [Pi.sub_apply, map_sub, smul_sub]
  rw [massSub, dualSub, weakU θ smooth compact support, weakV θ smooth compact support]
  abel

theorem same_forcing_difference (p : Point) (a b : ℝ)
    {f : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p}
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p f v)) :
    HasWeakTimeDerivative p a b (u - v) (fun t => -coupledForm p ((u - v) t)) := by
  have difference := weak_derivative_sub p a b hu hv
    (evolutionRhs_memL2 p hf hu) (evolutionRhs_memL2 p hf hv) weakU weakV
  have same : evolutionRhs p f u - evolutionRhs p f v =
      fun t => -coupledForm p ((u - v) t) := by
    funext t
    simp only [Pi.sub_apply, evolutionRhs, map_sub]
    abel
  rwa [same] at difference

/-- The prescribed continuous traces contract at every pair of ordered times. -/
theorem same_forcing_contraction (p : Point) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖U t - V t‖ ≤ ‖U s - V s‖ := by
  have weak := same_forcing_difference p a b hf hu hv weakU weakV
  obtain ⟨D, continuousD, aeD, contraction, _⟩ :=
    FreeSurfaceWeakStability.homogeneous_contraction p ordered (u - v) (hu.sub hv) weak
  have differenceAE : (U - V) =ᵐ[timeMeasure a b] fun t => stateInclusion p ((u - v) t) := by
    filter_upwards [aeU, aeV] with t htU htV
    simp only [Pi.sub_apply, map_sub, htU, htV]
  have same := FreeSurfaceWeakEnergy.continuous_representative_unique p ordered (u - v)
    (U - V) D (continuousU.sub continuousV) continuousD differenceAE aeD
  intro s hs t ht timeOrder
  have estimate := contraction s hs t ht timeOrder
  rw [← same ht, ← same hs] at estimate
  exact estimate

theorem same_initial_unique (p : Point) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t))
    (initial : U a = V a) : EqOn U V (Icc a b) := by
  have contraction := same_forcing_contraction p ordered U V hf hu hv weakU weakV
    continuousU continuousV aeU aeV
  intro t ht
  have bound := contraction a ⟨le_rfl, ordered.le⟩ t ht ht.1
  rw [initial, sub_self, norm_zero] at bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))

theorem same_initial_raw_ae (p : Point) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t))
    (initial : U a = V a) : u =ᵐ[timeMeasure a b] v := by
  have same := same_initial_unique p ordered U V hf hu hv weakU weakV continuousU continuousV aeU aeV initial
  filter_upwards [aeU, aeV, ae_restrict_mem measurableSet_Icc] with t htU htV member
  apply stateInclusion_injective p
  rw [← htU, ← htV, same member]

theorem weak_solution_exists_unique (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p) :
    ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial ∧
      ∀ (v : ℝ → W p) (V : ℝ → X p), MemLp v 2 (timeMeasure a b) →
        HasWeakTimeDerivative p a b v (evolutionRhs p f v) → ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) → V a = initial →
        EqOn V U (Icc a b) ∧ (v =ᵐ[timeMeasure a b] u) := by
  obtain ⟨u, U, hu, weakU, continuousU, aeU, atInitial⟩ :=
    weak_solution_exists p a b ordered f hf initial
  refine ⟨u, U, hu, weakU, continuousU, aeU, atInitial, ?_⟩
  intro v V hv weakV continuousV aeV initialV
  have initialEqual : V a = U a := initialV.trans atInitial.symm
  exact ⟨same_initial_unique p ordered V U hf hv hu weakV weakU continuousV continuousU aeV aeU initialEqual,
    same_initial_raw_ae p ordered V U hf hv hu weakV weakU continuousV continuousU aeV aeU initialEqual⟩

end

end Navier.Semantics.FreeSurfaceEvolutionUniqueness
