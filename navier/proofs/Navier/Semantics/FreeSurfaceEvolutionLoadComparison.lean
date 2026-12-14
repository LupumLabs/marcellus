import Navier.Semantics.FreeSurfaceEvolutionUniqueness

/-! Load dependence in the fixed physical V-dual norm, from original weak equations. -/

namespace Navier.Semantics.FreeSurfaceEvolutionLoadComparison

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace
  FreeSurfaceTimeRegularization FreeSurfaceEvolutionWeakSolution
  FreeSurfaceEvolutionUniqueness FreeSurfaceWeakStability
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- The load difference remains one joint V-dual vector; no triangle estimate is used. -/
theorem different_forcing_difference (p : Point) (a b : ℝ)
    {f g : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p}
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p g v)) :
    HasWeakTimeDerivative p a b (u - v)
      (coupledDerivative p (u - v) (f - g) (fun _ => 0)) := by
  have difference := weak_derivative_sub p a b hu hv
    (evolutionRhs_memL2 p hf hu) (evolutionRhs_memL2 p hg hv) weakU weakV
  have same : evolutionRhs p f u - evolutionRhs p g v =
      coupledDerivative p (u - v) (f - g) (fun _ => 0) := by
    funext t
    simp only [Pi.sub_apply, evolutionRhs, coupledDerivative, map_sub, map_zero, sub_zero]
    abel
  rwa [same] at difference

/-- Continuous traces obey the squared estimate on every ordered subinterval. -/
theorem load_comparison_sq (p : Point) {a b : ℝ} (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p g v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - V t‖ ^ 2 ≤ ‖U s - V s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖(f - g) x‖ ^ 2 := by
  have weak := different_forcing_difference p a b hf hg hu hv weakU weakV
  obtain ⟨D, continuousD, aeD, bound, _⟩ := pure_momentum_stability p ordered
    (u - v) (f - g) (hu.sub hv) (hf.sub hg) weak
  have differenceAE : (U - V) =ᵐ[timeMeasure a b] fun t => stateInclusion p ((u - v) t) := by
    filter_upwards [aeU, aeV] with t htU htV
    simp only [Pi.sub_apply, map_sub, htU, htV]
  have same := FreeSurfaceWeakEnergy.continuous_representative_unique p ordered (u - v)
    (U - V) D (continuousU.sub continuousV) continuousD differenceAE aeD
  intro s hs t ht timeOrder
  have estimate := bound s hs t ht timeOrder
  rw [← same ht, ← same hs] at estimate
  exact estimate

theorem load_comparison (p : Point) {a b : ℝ} (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p g v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - V t‖ ≤ Real.sqrt (‖U s - V s‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ x in s..t, ‖(f - g) x‖ ^ 2) := by
  intro s hs t ht timeOrder
  exact Real.le_sqrt_of_sq_le
    (load_comparison_sq p ordered U V hf hg hu hv weakU weakV continuousU continuousV aeU aeV
      s hs t ht timeOrder)

theorem weak_solutions_load_comparison_exists (p : Point) (a b : ℝ) (ordered : a < b)
    (f g : ℝ → StrongDual ℝ (V p))
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (initialU initialV : X p) :
    ∃ (u v : ℝ → W p) (U V : ℝ → X p),
      MemLp u 2 (timeMeasure a b) ∧ MemLp v 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      HasWeakTimeDerivative p a b v (evolutionRhs p g v) ∧
      ContinuousOn U (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧
      U a = initialU ∧ V a = initialV ∧
      ∀ t ∈ Icc a b, ‖U t - V t‖ ≤ Real.sqrt (‖initialU - initialV‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ x in a..t, ‖(f - g) x‖ ^ 2) := by
  obtain ⟨u, U, hu, weakU, continuousU, aeU, atU⟩ := weak_solution_exists p a b ordered f hf initialU
  obtain ⟨v, V, hv, weakV, continuousV, aeV, atV⟩ := weak_solution_exists p a b ordered g hg initialV
  refine ⟨u, v, U, V, hu, hv, weakU, weakV, continuousU, continuousV, aeU, aeV, atU, atV, ?_⟩
  intro t ht
  simpa only [atU, atV] using
    load_comparison p ordered U V hf hg hu hv weakU weakV continuousU continuousV aeU aeV
      a ⟨le_rfl, ordered.le⟩ t ht ht.1

end

end Navier.Semantics.FreeSurfaceEvolutionLoadComparison
