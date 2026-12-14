import Navier.Semantics.FreeSurfaceEvolutionWeakSolution
import Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions
import Navier.Semantics.FreeSurfaceWeakEnergyRegressions

/-! Unrestricted mass data, physical loads, rough forcing and null edits. -/

namespace Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions

open Set Filter MeasureTheory FreeSurfacePhysical FreeSurfaceCellCertificate
  FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceTimeRegularization
  FreeSurfaceSourceReconstruction FreeSurfaceEvolutionResolventRegressions
  FreeSurfaceEvolutionForcingAverages FreeSurfaceEvolutionForcingAveragesRegressions
  FreeSurfaceEvolutionWeakSolution
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem arbitrary_initial_outside_form_range (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) :
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
        HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
        ContinuousOn U (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial := by
  have proper := stateInclusion_not_surjective p
  simp only [Function.Surjective, not_forall, not_exists] at proper
  obtain ⟨initial, outside⟩ := proper
  exact ⟨initial, outside, weak_solution_exists p a b ordered f hf initial⟩

theorem zero_data_zero_history (p : Point) (a b : ℝ) :
    MemLp (fun _ : ℝ => (0 : W p)) 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b (fun _ => 0)
        (evolutionRhs p (fun _ => 0) (fun _ => 0)) ∧
      ContinuousOn (fun _ : ℝ => (0 : X p)) (Icc a b) ∧
      ((fun _ : ℝ => (0 : X p)) =ᵐ[timeMeasure a b]
        fun _ => stateInclusion p 0) := by
  refine ⟨memLp_const 0, ?_, continuousOn_const, ?_⟩
  · have graph : evolutionRhs p (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
      funext t
      simp only [evolutionRhs, map_zero, sub_zero]
    rw [graph]
    exact FreeSurfaceWeakEnergyRegressions.zero_weak_time_derivative p a b
  · exact ae_of_all _ (fun _ => (map_zero _).symm)

theorem signed_equilibrium_original_equation (p : Point) (a b : ℝ) (ordered : a < b) :
    let eta := signedHeight
    let load := normalForceDual p (kappa p.1 • eta)
    load ≠ 0 ∧
      HasWeakTimeDerivative p a b (fun _ => encodeForm p 0 eta)
        (evolutionRhs p (fun _ => load) (fun _ => encodeForm p 0 eta)) ∧
      (∀ t : ℝ, evolutionRhs p (fun _ => load) (fun _ => encodeForm p 0 eta) t = 0) ∧
      stateInclusion p (encodeForm p 0 eta) = encodeState p 0 eta := by
  intro eta load
  have graph (t : ℝ) : evolutionRhs p (fun _ => load) (fun _ => encodeForm p 0 eta) t = 0 := by
    rw [evolutionRhs, physical_surface_equilibrium]
    exact sub_self _
  refine ⟨(signed_joint_physical_load_is_nonzero p).1, ?_, graph, ?_⟩
  · have graphEq : evolutionRhs p (fun _ => load) (fun _ => encodeForm p 0 eta) = fun _ => 0 := funext graph
    rw [graphEq]
    exact FreeSurfaceWeakEnergyRegressions.constant_weak_time_derivative p ordered (encodeForm p 0 eta)
  · rw [stateInclusion_encodeForm, map_zero]

theorem signed_equilibrium_existence_call (p : Point) (a b : ℝ) (ordered : a < b) :
    ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u
        (evolutionRhs p (fun _ => normalForceDual p (kappa p.1 • signedHeight)) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      U a = encodeState p 0 signedHeight :=
  weak_solution_exists p a b ordered _ (memLp_const _) _

theorem discontinuous_nonconstant_forcing_has_solution (p : Point) (initial : X p) :
    let load := normalForceDual p (kappa p.1 • signedHeight)
    let f : ℝ → StrongDual ℝ (V p) := (Ioc (0 : ℝ) 1).indicator (fun _ => load)
    MemLp f 2 (timeMeasure 0 2) ∧ f 1 ≠ f (3 / 2) ∧
      ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure 0 2) ∧
        HasWeakTimeDerivative p 0 2 u (evolutionRhs p f u) ∧
        ContinuousOn U (Icc 0 2) ∧
        (U =ᵐ[timeMeasure 0 2] fun t => stateInclusion p (u t)) ∧ U 0 = initial := by
  intro load f
  obtain ⟨member, _, atOne, atThreeHalves⟩ := discontinuous_indicator_load_is_admitted_to_averaging p load
  refine ⟨member, ?_, weak_solution_exists p 0 2 (by norm_num) f member initial⟩
  dsimp only [f]
  rw [atOne, atThreeHalves]
  exact (signed_joint_physical_load_is_nonzero p).1

theorem null_endpoint_force_edit_keeps_same_solution (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initial : X p) (edited : StrongDual ℝ (V p)) :
    ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p (Function.update f a edited) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial := by
  classical
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial⟩ :=
    weak_solution_exists p a b ordered f hf initial
  have same : evolutionRhs p f u =ᵐ[timeMeasure a b]
      evolutionRhs p (Function.update f a edited) u := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne a)] with t different
    simp only [evolutionRhs, Function.update_of_ne different]
  have editedWeak := HasWeakTimeDerivative.congr p weak EventuallyEq.rfl same
  exact ⟨u, U, hu, weak, editedWeak, continuousU, aeU, atInitial⟩

theorem arbitrary_initial_boundary_has_negative_sign (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p) :
    ∃ u : ℝ → W p, MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      (∫ t, deriv (FreeSurfaceWeakTraceFormula.leftTest a b) t • formPivot p (u t) ∂timeMeasure a b) +
        (∫ t, FreeSurfaceWeakTraceFormula.leftTest a b t • evolutionRhs p f u t ∂timeMeasure a b) =
          -pivot p initial := by
  obtain ⟨u, hu, _, weak, boundary⟩ := exists_weak_history p a b ordered f hf initial
  refine ⟨u, hu, weak, ?_⟩
  simpa only [(FreeSurfaceWeakTraceFormula.leftTest_endpoints ordered).1, one_smul] using
    boundary (FreeSurfaceWeakTraceFormula.leftTest a b)
      ((FreeSurfaceWeakTraceFormula.leftTest_contDiff a b).of_le (by norm_num))
      (FreeSurfaceWeakTraceFormula.leftTest_endpoints ordered).2

theorem rough_forcing_retains_energy_and_unique_representative (p : Point) (initial : X p) :
    let f : ℝ → StrongDual ℝ (V p) := (Ioc (0 : ℝ) 1).indicator
      (fun _ => normalForceDual p (kappa p.1 • signedHeight))
    ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p 0 2 u (evolutionRhs p f u) ∧ U 0 = initial ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ‖U t‖ ^ 2 - ‖initial‖ ^ 2 =
        2 * ∫ x in (0 : ℝ)..t, evolutionRhs p f u x (u x)) ∧
      (∀ Z : ℝ → X p, ContinuousOn Z (Icc 0 2) →
        (Z =ᵐ[timeMeasure 0 2] fun t => stateInclusion p (u t)) → EqOn Z U (Icc 0 2)) := by
  intro f
  have member : MemLp f 2 (timeMeasure 0 2) :=
    (discontinuous_indicator_load_is_admitted_to_averaging p _).1
  obtain ⟨u, U, hu, _, weak, _, _, atInitial, energy, unique⟩ :=
    weak_solution_exists_energy p 0 2 (by norm_num) f member initial
  refine ⟨u, U, hu, weak, atInitial, ?_, unique⟩
  intro t member
  simpa only [atInitial] using energy 0 (by norm_num) t member

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : X p) (n : ℕ),
    ℝ → W p :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedForm

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : X p) (n : ℕ),
    MemLp (averagedForm p a b ordered f initial n) 2 (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedForm_memL2

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : X p) (n : ℕ),
    Lp (W p) 2 (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedFormLp

example : ∀ (p : Point) (a b : ℝ) (f : ℝ → StrongDual ℝ (V p)),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.forcingEnergy

example : ∀ (p : Point) (a b : ℝ) (f : ℝ → StrongDual ℝ (V p)) (initial : X p),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.historyBound

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initial : X p) (n : ℕ),
    ‖averagedFormLp p a b ordered f initial n‖ ^ 2 ≤ historyBound p a b f initial :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedForm_bound

example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (L : StrongDual ℝ E) (θ : ℝ → ℝ) (hθ : MemLp θ 2 μ),
    StrongDual ℝ (Lp E 2 μ) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weightedTest

example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (L : StrongDual ℝ E) (θ : ℝ → ℝ) (hθ : MemLp θ 2 μ)
    (f : ℝ → E) (hf : MemLp f 2 μ),
    weightedTest μ L θ hθ (hf.toLp f) = ∫ t, θ t • L (f t) ∂μ :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weightedTest_toLp

example : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (v : ℕ → ℝ → E) (hv : ∀ n, MemLp (v n) 2 μ) (u : Lp E 2 μ)
    (weak : ∀ ℓ : StrongDual ℝ (Lp E 2 μ),
      Tendsto (fun n => ℓ ((hv n).toLp (v n))) atTop (𝓝 (ℓ u)))
    (L : StrongDual ℝ E) (θ : ℝ → ℝ) (hθ : MemLp θ 2 μ),
    Tendsto (fun n => ∫ t, θ t • L (v n t) ∂μ) atTop
      (𝓝 (∫ t, θ t • L (u t) ∂μ)) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_weighted_integral

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p),
    ∃ (u : Lp (W p) 2 (timeMeasure a b)) (φ : ℕ → ℕ),
      ‖u‖ ≤ Real.sqrt (historyBound p a b f initial) ∧ StrictMono φ ∧
      ∀ ℓ : StrongDual ℝ (Lp (W p) 2 (timeMeasure a b)),
        Tendsto (fun n => ℓ (averagedFormLp p a b ordered f initial (φ n))) atTop (𝓝 (ℓ u)) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.history_weak_subsequence

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : X p) (θ : ℝ → ℝ) (n : ℕ),
    StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.testDefect

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initial : X p) (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ),
    Tendsto (testDefect p a b ordered f initial θ) atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.testDefect_tendsto

example : ∀ (p : Point) (f : ℝ → StrongDual ℝ (V p)) (u : ℝ → W p)
    (t : ℝ),
    StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.evolutionRhs

example : ∀ (p : Point) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p)} {u : ℝ → W p}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b)),
    MemLp (evolutionRhs p f u) 2 (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.evolutionRhs_memL2

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (initial : X p) (n : ℕ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (terminal : θ b = 0),
    (∫ t, deriv θ t • formPivot p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b) -
      (∫ t, θ t • coupledForm p (averagedForm p a b ordered f initial n t) ∂timeMeasure a b) +
      momentumInsert p (∫ t, θ t • averagedLoad p a b ordered f n t ∂timeMeasure a b) =
      -(θ a • pivot p initial) - testDefect p a b ordered f initial θ n :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averaged_boundary

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p)
    (u : Lp (W p) 2 (timeMeasure a b)) (φ : ℕ → ℕ) (increasing : StrictMono φ)
    (weak : ∀ ℓ : StrongDual ℝ (Lp (W p) 2 (timeMeasure a b)),
      Tendsto (fun n => ℓ (averagedFormLp p a b ordered f initial (φ n))) atTop (𝓝 (ℓ u)))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (terminal : θ b = 0),
    (∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) +
      (∫ t, θ t • evolutionRhs p f u t ∂timeMeasure a b) = -(θ a • pivot p initial) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_limit_boundary

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p),
    ∃ u : ℝ → W p, MemLp u 2 (timeMeasure a b) ∧
      MemLp (evolutionRhs p f u) 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → θ b = 0 →
        (∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) +
          (∫ t, θ t • evolutionRhs p f u t ∂timeMeasure a b) = -(θ a • pivot p initial) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.exists_weak_history

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p),
    ∃ (u : ℝ → W p) (U : ℝ → X p),
      MemLp u 2 (timeMeasure a b) ∧
      MemLp (evolutionRhs p f u) 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, evolutionRhs p f u x (u x)) ∧
      (∀ Z : ℝ → X p, ContinuousOn Z (Icc a b) →
        (Z =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Z U (Icc a b)) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_solution_exists_energy

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p),
    ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (fun t => momentumInsert p (f t) - coupledForm p (u t)) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_solution_exists

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)),
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
        HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
        ContinuousOn U (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.arbitrary_initial_outside_form_range

example : ∀ (p : Point) (a b : ℝ),
    MemLp (fun _ : ℝ => (0 : W p)) 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b (fun _ => 0)
        (evolutionRhs p (fun _ => 0) (fun _ => 0)) ∧
      ContinuousOn (fun _ : ℝ => (0 : X p)) (Icc a b) ∧
      ((fun _ : ℝ => (0 : X p)) =ᵐ[timeMeasure a b]
        fun _ => stateInclusion p 0) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.zero_data_zero_history

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b),
    let eta := signedHeight
    let load := normalForceDual p (kappa p.1 • eta)
    load ≠ 0 ∧
      HasWeakTimeDerivative p a b (fun _ => encodeForm p 0 eta)
        (evolutionRhs p (fun _ => load) (fun _ => encodeForm p 0 eta)) ∧
      (∀ t : ℝ, evolutionRhs p (fun _ => load) (fun _ => encodeForm p 0 eta) t = 0) ∧
      stateInclusion p (encodeForm p 0 eta) = encodeState p 0 eta :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.signed_equilibrium_original_equation

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b),
    ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u
        (evolutionRhs p (fun _ => normalForceDual p (kappa p.1 • signedHeight)) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      U a = encodeState p 0 signedHeight :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.signed_equilibrium_existence_call

example : ∀ (p : Point) (initial : X p),
    let load := normalForceDual p (kappa p.1 • signedHeight)
    let f : ℝ → StrongDual ℝ (V p) := (Ioc (0 : ℝ) 1).indicator (fun _ => load)
    MemLp f 2 (timeMeasure 0 2) ∧ f 1 ≠ f (3 / 2) ∧
      ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure 0 2) ∧
        HasWeakTimeDerivative p 0 2 u (evolutionRhs p f u) ∧
        ContinuousOn U (Icc 0 2) ∧
        (U =ᵐ[timeMeasure 0 2] fun t => stateInclusion p (u t)) ∧ U 0 = initial :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.discontinuous_nonconstant_forcing_has_solution

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initial : X p) (edited : StrongDual ℝ (V p)),
    ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p (Function.update f a edited) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.null_endpoint_force_edit_keeps_same_solution

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p),
    ∃ u : ℝ → W p, MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      (∫ t, deriv (FreeSurfaceWeakTraceFormula.leftTest a b) t • formPivot p (u t) ∂timeMeasure a b) +
        (∫ t, FreeSurfaceWeakTraceFormula.leftTest a b t • evolutionRhs p f u t ∂timeMeasure a b) =
          -pivot p initial :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.arbitrary_initial_boundary_has_negative_sign

example : ∀ (p : Point) (initial : X p),
    let f : ℝ → StrongDual ℝ (V p) := (Ioc (0 : ℝ) 1).indicator
      (fun _ => normalForceDual p (kappa p.1 • signedHeight))
    ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure 0 2) ∧
      HasWeakTimeDerivative p 0 2 u (evolutionRhs p f u) ∧ U 0 = initial ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ‖U t‖ ^ 2 - ‖initial‖ ^ 2 =
        2 * ∫ x in (0 : ℝ)..t, evolutionRhs p f u x (u x)) ∧
      (∀ Z : ℝ → X p, ContinuousOn Z (Icc 0 2) →
        (Z =ᵐ[timeMeasure 0 2] fun t => stateInclusion p (u t)) → EqOn Z U (Icc 0 2)) :=
  @Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.rough_forcing_retains_energy_and_unique_representative

end PublicStatementGuards

end

end Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedForm

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedForm_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedForm_memL2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedFormLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedFormLp

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.forcingEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.forcingEnergy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.historyBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.historyBound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedForm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averagedForm_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weightedTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weightedTest

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weightedTest_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weightedTest_toLp

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_weighted_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_weighted_integral

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.history_weak_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.history_weak_subsequence

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.testDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.testDefect

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.testDefect_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.testDefect_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.evolutionRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.evolutionRhs

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.evolutionRhs_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.evolutionRhs_memL2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averaged_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.averaged_boundary

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_limit_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_limit_boundary

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.exists_weak_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.exists_weak_history

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_solution_exists_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_solution_exists_energy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_solution_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolution.weak_solution_exists

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.arbitrary_initial_outside_form_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.arbitrary_initial_outside_form_range

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.zero_data_zero_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.zero_data_zero_history

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.signed_equilibrium_original_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.signed_equilibrium_original_equation

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.signed_equilibrium_existence_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.signed_equilibrium_existence_call

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.discontinuous_nonconstant_forcing_has_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.discontinuous_nonconstant_forcing_has_solution

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.null_endpoint_force_edit_keeps_same_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.null_endpoint_force_edit_keeps_same_solution

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.arbitrary_initial_boundary_has_negative_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.arbitrary_initial_boundary_has_negative_sign

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.rough_forcing_retains_energy_and_unique_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions.rough_forcing_retains_energy_and_unique_representative
