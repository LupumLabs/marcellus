import Navier.Semantics.FreeSurfaceEvolutionLoadComparison
import Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions

/-! Equal loads, null edits, a signed physical load and unrestricted initial states. -/

namespace Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions

open Set Filter MeasureTheory FreeSurfacePhysical FreeSurfaceCellCertificate
  FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceTimeRegularization
  FreeSurfaceSourceReconstruction FreeSurfaceEvolutionResolventRegressions
  FreeSurfaceEvolutionWeakSolution FreeSurfaceEvolutionLoadComparison FreeSurfaceWeakStability
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem same_load_reduces_to_contraction (p : Point) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖U t - V t‖ ≤ ‖U s - V s‖ := by
  intro s hs t ht timeOrder
  have bound := load_comparison_sq p ordered U V hf hf hu hv weakU weakV
    continuousU continuousV aeU aeV s hs t ht timeOrder
  simp only [sub_self, Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    intervalIntegral.integral_zero, mul_zero, add_zero] at bound
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp bound

theorem null_endpoint_load_edit_preserves_trace (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initial : X p) (edited : StrongDual ℝ (V p)) (changed : edited ≠ f a) :
    let g := Function.update f a edited
    MemLp g 2 (timeMeasure a b) ∧ g ≠ f ∧
      (∀ s t : ℝ, ∫ x in s..t, ‖(f - g) x‖ ^ 2 = 0) ∧
      ∃ (u v : ℝ → W p) (U V : ℝ → X p),
        MemLp u 2 (timeMeasure a b) ∧ MemLp v 2 (timeMeasure a b) ∧
        HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
        HasWeakTimeDerivative p a b v (evolutionRhs p g v) ∧
        ContinuousOn U (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧
        U a = initial ∧ V a = initial ∧ EqOn U V (Icc a b) ∧ (u =ᵐ[timeMeasure a b] v) := by
  classical
  intro g
  have same : g =ᵐ[volume] f := by
    filter_upwards [volume.ae_ne a] with t different
    exact Function.update_of_ne different _ _
  have hg : MemLp g 2 (timeMeasure a b) := hf.ae_eq (ae_restrict_of_ae same.symm)
  have mismatch : (fun x => ‖(f - g) x‖ ^ 2) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [same] with t ht
    simp only [Pi.sub_apply, ht, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have zeroMismatch (s t : ℝ) : ∫ x in s..t, ‖(f - g) x‖ ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae mismatch),
      intervalIntegral.integral_zero]
  have different : g ≠ f := by
    intro equal
    have atA := congrFun equal a
    exact changed (by simpa only [g, Function.update_self] using atA)
  obtain ⟨u, v, U, V, hu, hv, weakU, weakV, continuousU, continuousV, aeU, aeV,
    atU, atV, bound⟩ := weak_solutions_load_comparison_exists p a b ordered f g hf hg initial initial
  have traces : EqOn U V (Icc a b) := by
    intro t ht
    have estimate := bound t ht
    rw [zeroMismatch, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, add_zero, Real.sqrt_zero] at estimate
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm estimate (norm_nonneg _)))
  have histories : u =ᵐ[timeMeasure a b] v := by
    filter_upwards [aeU, aeV, ae_restrict_mem measurableSet_Icc] with t htU htV member
    apply stateInclusion_injective p
    rw [← htU, ← htV, traces member]
  exact ⟨hg, different, zeroMismatch, u, v, U, V, hu, hv, weakU, weakV, continuousU,
    continuousV, aeU, aeV, atU, atV, traces, histories⟩

theorem signed_load_compared_with_zero (p : Point) (a b : ℝ) (ordered : a < b) :
    let load := normalForceDual p (kappa p.1 • signedHeight)
    let initial := encodeState p 0 signedHeight
    load ≠ 0 ∧ ∃ (v : ℝ → W p) (V : ℝ → X p),
      MemLp v 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b v (evolutionRhs p (fun _ => 0) v) ∧
      ContinuousOn V (Icc a b) ∧
      (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧ V a = initial ∧
      ∀ t ∈ Icc a b, ‖initial - V t‖ ^ 2 ≤ (1 / 2 : ℝ) * ((t - a) * ‖load‖ ^ 2) := by
  intro load initial
  obtain ⟨v, V, hv, weakV, continuousV, aeV, atV⟩ :=
    weak_solution_exists p a b ordered (fun _ => 0) (memLp_const _) initial
  have weakU := (FreeSurfaceEvolutionWeakSolutionRegressions.signed_equilibrium_original_equation
    p a b ordered).2.1
  have aeU : (fun _ : ℝ => initial) =ᵐ[timeMeasure a b]
      fun _ => stateInclusion p (encodeForm p 0 signedHeight) := by
    apply ae_of_all
    intro _
    dsimp only [initial]
    rw [stateInclusion_encodeForm, map_zero]
  have bound := load_comparison_sq p ordered (fun _ => initial) V
    (memLp_const load) (memLp_const 0) (memLp_const (encodeForm p 0 signedHeight)) hv
    weakU weakV continuousOn_const continuousV aeU aeV
  refine ⟨(signed_joint_physical_load_is_nonzero p).1, v, V, hv, weakV, continuousV, aeV, atV, ?_⟩
  intro t ht
  have estimate := bound a ⟨le_rfl, ordered.le⟩ t ht ht.1
  simpa only [Pi.sub_apply, sub_zero, atV, sub_self, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_add, intervalIntegral.integral_const, smul_eq_mul] using estimate

theorem nonrange_initial_load_comparison (p : Point) (a b : ℝ) (ordered : a < b)
    (f g : ℝ → StrongDual ℝ (V p))
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b)) :
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∃ (u v : ℝ → W p) (U V : ℝ → X p),
        MemLp u 2 (timeMeasure a b) ∧ MemLp v 2 (timeMeasure a b) ∧
        HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
        HasWeakTimeDerivative p a b v (evolutionRhs p g v) ∧
        ContinuousOn U (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧
        U a = initial ∧ V a = initial ∧
        ∀ t ∈ Icc a b, ‖U t - V t‖ ≤ Real.sqrt ((1 / 2 : ℝ) * ∫ x in a..t, ‖(f - g) x‖ ^ 2) := by
  have proper := stateInclusion_not_surjective p
  simp only [Function.Surjective, not_forall, not_exists] at proper
  obtain ⟨initial, outside⟩ := proper
  obtain ⟨u, v, U, V, hu, hv, weakU, weakV, continuousU, continuousV, aeU, aeV,
    atU, atV, bound⟩ := weak_solutions_load_comparison_exists p a b ordered f g hf hg initial initial
  refine ⟨initial, outside, u, v, U, V, hu, hv, weakU, weakV, continuousU,
    continuousV, aeU, aeV, atU, atV, ?_⟩
  intro t ht
  simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] using bound t ht

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (p : Point) (a b : ℝ)
    {f g : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p}
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p g v)),
    HasWeakTimeDerivative p a b (u - v)
      (coupledDerivative p (u - v) (f - g) (fun _ => 0)) :=
  @Navier.Semantics.FreeSurfaceEvolutionLoadComparison.different_forcing_difference

example : ∀ (p : Point) {a b : ℝ} (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p g v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)),
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - V t‖ ^ 2 ≤ ‖U s - V s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖(f - g) x‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionLoadComparison.load_comparison_sq

example : ∀ (p : Point) {a b : ℝ} (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p g v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)),
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - V t‖ ≤ Real.sqrt (‖U s - V s‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ x in s..t, ‖(f - g) x‖ ^ 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionLoadComparison.load_comparison

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f g : ℝ → StrongDual ℝ (V p))
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (initialU initialV : X p),
    ∃ (u v : ℝ → W p) (U V : ℝ → X p),
      MemLp u 2 (timeMeasure a b) ∧ MemLp v 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      HasWeakTimeDerivative p a b v (evolutionRhs p g v) ∧
      ContinuousOn U (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧
      U a = initialU ∧ V a = initialV ∧
      ∀ t ∈ Icc a b, ‖U t - V t‖ ≤ Real.sqrt (‖initialU - initialV‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ x in a..t, ‖(f - g) x‖ ^ 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionLoadComparison.weak_solutions_load_comparison_exists

example : ∀ (p : Point) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)),
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖U t - V t‖ ≤ ‖U s - V s‖ :=
  @Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.same_load_reduces_to_contraction

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initial : X p) (edited : StrongDual ℝ (V p)) (changed : edited ≠ f a),
    let g := Function.update f a edited
    MemLp g 2 (timeMeasure a b) ∧ g ≠ f ∧
      (∀ s t : ℝ, ∫ x in s..t, ‖(f - g) x‖ ^ 2 = 0) ∧
      ∃ (u v : ℝ → W p) (U V : ℝ → X p),
        MemLp u 2 (timeMeasure a b) ∧ MemLp v 2 (timeMeasure a b) ∧
        HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
        HasWeakTimeDerivative p a b v (evolutionRhs p g v) ∧
        ContinuousOn U (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧
        U a = initial ∧ V a = initial ∧ EqOn U V (Icc a b) ∧ (u =ᵐ[timeMeasure a b] v) :=
  @Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.null_endpoint_load_edit_preserves_trace

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b),
    let load := normalForceDual p (kappa p.1 • signedHeight)
    let initial := encodeState p 0 signedHeight
    load ≠ 0 ∧ ∃ (v : ℝ → W p) (V : ℝ → X p),
      MemLp v 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b v (evolutionRhs p (fun _ => 0) v) ∧
      ContinuousOn V (Icc a b) ∧
      (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧ V a = initial ∧
      ∀ t ∈ Icc a b, ‖initial - V t‖ ^ 2 ≤ (1 / 2 : ℝ) * ((t - a) * ‖load‖ ^ 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.signed_load_compared_with_zero

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f g : ℝ → StrongDual ℝ (V p))
    (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b)),
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∃ (u v : ℝ → W p) (U V : ℝ → X p),
        MemLp u 2 (timeMeasure a b) ∧ MemLp v 2 (timeMeasure a b) ∧
        HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
        HasWeakTimeDerivative p a b v (evolutionRhs p g v) ∧
        ContinuousOn U (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧
        U a = initial ∧ V a = initial ∧
        ∀ t ∈ Icc a b, ‖U t - V t‖ ≤ Real.sqrt ((1 / 2 : ℝ) * ∫ x in a..t, ‖(f - g) x‖ ^ 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.nonrange_initial_load_comparison

end PublicStatementGuards

end

end Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionLoadComparison.different_forcing_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionLoadComparison.different_forcing_difference

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionLoadComparison.load_comparison_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionLoadComparison.load_comparison_sq

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionLoadComparison.load_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionLoadComparison.load_comparison

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionLoadComparison.weak_solutions_load_comparison_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionLoadComparison.weak_solutions_load_comparison_exists

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.same_load_reduces_to_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.same_load_reduces_to_contraction

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.null_endpoint_load_edit_preserves_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.null_endpoint_load_edit_preserves_trace

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.signed_load_compared_with_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.signed_load_compared_with_zero

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.nonrange_initial_load_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionLoadComparisonRegressions.nonrange_initial_load_comparison
