import Navier.Semantics.FreeSurfaceEvolutionUniqueness
import Navier.Semantics.FreeSurfaceEvolutionWeakSolutionRegressions
import Navier.Semantics.FreeSurfaceWeakEnergyRegressions

/-! Null edits, unrestricted initial states, signed loads and unequal initial traces. -/

namespace Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions

open Set Filter MeasureTheory FreeSurfacePhysical FreeSurfaceCellCertificate
  FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceTimeRegularization
  FreeSurfaceSourceReconstruction FreeSurfaceEvolutionResolventRegressions
  FreeSurfaceEvolutionWeakSolution FreeSurfaceEvolutionUniqueness
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem null_endpoint_raw_histories_are_not_pointwise_unique (p : Point) (a b : ℝ)
    (ordered : a < b) (w : W p) (nonzero : w ≠ 0) :
    let edited : ℝ → W p := Function.update (fun _ => 0) a w
    MemLp edited 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b edited (evolutionRhs p (fun _ => 0) edited) ∧
      edited a = w ∧ edited ≠ (fun _ => 0) ∧
      ((fun _ : ℝ => (0 : X p)) =ᵐ[timeMeasure a b] fun t => stateInclusion p (edited t)) ∧
      EqOn (fun _ : ℝ => (0 : X p)) (fun _ => 0) (Icc a b) ∧
      (edited =ᵐ[timeMeasure a b] fun _ => 0) := by
  classical
  intro edited
  have same : edited =ᵐ[timeMeasure a b] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne a)] with t different
    exact Function.update_of_ne different _ _
  have member : MemLp edited 2 (timeMeasure a b) := (memLp_const (0 : W p)).ae_eq same.symm
  have rhsSame : (fun _ : ℝ => (0 : StrongDual ℝ (W p))) =ᵐ[timeMeasure a b]
      evolutionRhs p (fun _ => 0) edited := by
    filter_upwards [same] with t ht
    simp only [evolutionRhs, ht, map_zero, sub_zero]
  have original := HasWeakTimeDerivative.congr p
    (FreeSurfaceWeakEnergyRegressions.zero_weak_time_derivative p a b) same.symm rhsSame
  have zeroRhs : evolutionRhs p (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
    funext t
    simp only [evolutionRhs, map_zero, sub_zero]
  have zeroWeak : HasWeakTimeDerivative p a b (fun _ => 0)
      (evolutionRhs p (fun _ => 0) (fun _ => 0)) := by
    rw [zeroRhs]
    exact FreeSurfaceWeakEnergyRegressions.zero_weak_time_derivative p a b
  have aeEdited : (fun _ : ℝ => (0 : X p)) =ᵐ[timeMeasure a b]
      fun t => stateInclusion p (edited t) := by
    filter_upwards [same] with t ht
    rw [ht, map_zero]
  have aeZero : (fun _ : ℝ => (0 : X p)) =ᵐ[timeMeasure a b]
      fun _ => stateInclusion p 0 := ae_of_all _ (fun _ => (map_zero _).symm)
  have traces := same_initial_unique p ordered (fun _ => 0) (fun _ => 0)
    (memLp_const (0 : StrongDual ℝ (V p))) member (memLp_const 0) original zeroWeak
    continuousOn_const continuousOn_const aeEdited aeZero rfl
  have histories := same_initial_raw_ae p ordered (fun _ => 0) (fun _ => 0)
    (memLp_const (0 : StrongDual ℝ (V p))) member (memLp_const 0) original zeroWeak
    continuousOn_const continuousOn_const aeEdited aeZero rfl
  have atA : edited a = w := Function.update_self _ _ _
  refine ⟨member, original, atA, ?_, aeEdited, traces, histories⟩
  intro equal
  have atAZero := congrFun equal a
  rw [atA] at atAZero
  exact nonzero atAZero

theorem nonrange_initial_has_unique_weak_evolution (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) :
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
        HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
        ContinuousOn U (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial ∧
        ∀ (v : ℝ → W p) (V : ℝ → X p), MemLp v 2 (timeMeasure a b) →
          HasWeakTimeDerivative p a b v (evolutionRhs p f v) → ContinuousOn V (Icc a b) →
          (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) → V a = initial →
          EqOn V U (Icc a b) ∧ (v =ᵐ[timeMeasure a b] u) := by
  have proper := stateInclusion_not_surjective p
  simp only [Function.Surjective, not_forall, not_exists] at proper
  obtain ⟨initial, outside⟩ := proper
  exact ⟨initial, outside, weak_solution_exists_unique p a b ordered f hf initial⟩

theorem signed_forcing_selects_actual_equilibrium (p : Point) (a b : ℝ) (ordered : a < b) :
    let load := normalForceDual p (kappa p.1 • signedHeight)
    let w := encodeForm p 0 signedHeight
    let initial := encodeState p 0 signedHeight
    load ≠ 0 ∧ ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p (fun _ => load) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial ∧
      EqOn U (fun _ => initial) (Icc a b) ∧ (u =ᵐ[timeMeasure a b] fun _ => w) := by
  intro load w initial
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, unique⟩ :=
    weak_solution_exists_unique p a b ordered (fun _ => load) (memLp_const _) initial
  have stationaryWeak : HasWeakTimeDerivative p a b (fun _ => w)
      (evolutionRhs p (fun _ => load) (fun _ => w)) :=
    (FreeSurfaceEvolutionWeakSolutionRegressions.signed_equilibrium_original_equation p a b ordered).2.1
  have stationaryAE : (fun _ : ℝ => initial) =ᵐ[timeMeasure a b]
      fun _ => stateInclusion p w := by
    apply ae_of_all
    intro _
    dsimp only [w, initial]
    rw [stateInclusion_encodeForm, map_zero]
  obtain ⟨sameTrace, sameHistory⟩ := unique (fun _ => w) (fun _ => initial)
    (memLp_const _) stationaryWeak continuousOn_const stationaryAE rfl
  exact ⟨(signed_joint_physical_load_is_nonzero p).1, u, U, hu, weak, continuousU, aeU,
    atInitial, sameTrace.symm, sameHistory.symm⟩

theorem different_initial_traces_only_contract (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initialU initialV : X p) (different : initialU ≠ initialV) :
    ∃ (u v : ℝ → W p) (U V : ℝ → X p),
      MemLp u 2 (timeMeasure a b) ∧ MemLp v 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      HasWeakTimeDerivative p a b v (evolutionRhs p f v) ∧
      ContinuousOn U (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧
      U a = initialU ∧ V a = initialV ∧ ¬EqOn U V (Icc a b) ∧
      ∀ t ∈ Icc a b, ‖U t - V t‖ ≤ ‖initialU - initialV‖ := by
  obtain ⟨u, U, hu, weakU, continuousU, aeU, atU⟩ := weak_solution_exists p a b ordered f hf initialU
  obtain ⟨v, V, hv, weakV, continuousV, aeV, atV⟩ := weak_solution_exists p a b ordered f hf initialV
  have bound := same_forcing_contraction p ordered U V hf hu hv weakU weakV
    continuousU continuousV aeU aeV
  refine ⟨u, v, U, V, hu, hv, weakU, weakV, continuousU, continuousV, aeU, aeV, atU, atV, ?_, ?_⟩
  · intro equal
    have same := equal ⟨le_rfl, ordered.le⟩
    rw [atU, atV] at same
    exact different same
  · intro t ht
    simpa only [atU, atV] using bound a ⟨le_rfl, ordered.le⟩ t ht ht.1

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (p : Point) (a b : ℝ)
    {u v : ℝ → W p} {g h : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (hg : MemLp g 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u g) (weakV : HasWeakTimeDerivative p a b v h),
    HasWeakTimeDerivative p a b (u - v) (g - h) :=
  @Navier.Semantics.FreeSurfaceEvolutionUniqueness.weak_derivative_sub

example : ∀ (p : Point) (a b : ℝ)
    {f : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p}
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p f v)),
    HasWeakTimeDerivative p a b (u - v) (fun t => -coupledForm p ((u - v) t)) :=
  @Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_forcing_difference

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
  @Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_forcing_contraction

example : ∀ (p : Point) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t))
    (initial : U a = V a),
    EqOn U V (Icc a b) :=
  @Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_initial_unique

example : ∀ (p : Point) {a b : ℝ} (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p)} {u v : ℝ → W p} (U V : ℝ → X p)
    (hf : MemLp f 2 (timeMeasure a b))
    (hu : MemLp u 2 (timeMeasure a b)) (hv : MemLp v 2 (timeMeasure a b))
    (weakU : HasWeakTimeDerivative p a b u (evolutionRhs p f u))
    (weakV : HasWeakTimeDerivative p a b v (evolutionRhs p f v))
    (continuousU : ContinuousOn U (Icc a b)) (continuousV : ContinuousOn V (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (aeV : V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t))
    (initial : U a = V a),
    u =ᵐ[timeMeasure a b] v :=
  @Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_initial_raw_ae

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p),
    ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial ∧
      ∀ (v : ℝ → W p) (V : ℝ → X p), MemLp v 2 (timeMeasure a b) →
        HasWeakTimeDerivative p a b v (evolutionRhs p f v) → ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) → V a = initial →
        EqOn V U (Icc a b) ∧ (v =ᵐ[timeMeasure a b] u) :=
  @Navier.Semantics.FreeSurfaceEvolutionUniqueness.weak_solution_exists_unique

example : ∀ (p : Point) (a b : ℝ)
    (ordered : a < b) (w : W p) (nonzero : w ≠ 0),
    let edited : ℝ → W p := Function.update (fun _ => 0) a w
    MemLp edited 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b edited (evolutionRhs p (fun _ => 0) edited) ∧
      edited a = w ∧ edited ≠ (fun _ => 0) ∧
      ((fun _ : ℝ => (0 : X p)) =ᵐ[timeMeasure a b] fun t => stateInclusion p (edited t)) ∧
      EqOn (fun _ : ℝ => (0 : X p)) (fun _ => 0) (Icc a b) ∧
      (edited =ᵐ[timeMeasure a b] fun _ => 0) :=
  @Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.null_endpoint_raw_histories_are_not_pointwise_unique

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)),
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
        HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
        ContinuousOn U (Icc a b) ∧
        (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial ∧
        ∀ (v : ℝ → W p) (V : ℝ → X p), MemLp v 2 (timeMeasure a b) →
          HasWeakTimeDerivative p a b v (evolutionRhs p f v) → ContinuousOn V (Icc a b) →
          (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) → V a = initial →
          EqOn V U (Icc a b) ∧ (v =ᵐ[timeMeasure a b] u) :=
  @Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.nonrange_initial_has_unique_weak_evolution

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b),
    let load := normalForceDual p (kappa p.1 • signedHeight)
    let w := encodeForm p 0 signedHeight
    let initial := encodeState p 0 signedHeight
    load ≠ 0 ∧ ∃ (u : ℝ → W p) (U : ℝ → X p), MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p (fun _ => load) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧ U a = initial ∧
      EqOn U (fun _ => initial) (Icc a b) ∧ (u =ᵐ[timeMeasure a b] fun _ => w) :=
  @Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.signed_forcing_selects_actual_equilibrium

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (initialU initialV : X p) (different : initialU ≠ initialV),
    ∃ (u v : ℝ → W p) (U V : ℝ → X p),
      MemLp u 2 (timeMeasure a b) ∧ MemLp v 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p a b u (evolutionRhs p f u) ∧
      HasWeakTimeDerivative p a b v (evolutionRhs p f v) ∧
      ContinuousOn U (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (v t)) ∧
      U a = initialU ∧ V a = initialV ∧ ¬EqOn U V (Icc a b) ∧
      ∀ t ∈ Icc a b, ‖U t - V t‖ ≤ ‖initialU - initialV‖ :=
  @Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.different_initial_traces_only_contract

end PublicStatementGuards

end

end Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniqueness.weak_derivative_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniqueness.weak_derivative_sub

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_forcing_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_forcing_difference

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_forcing_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_forcing_contraction

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_initial_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_initial_unique

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_initial_raw_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniqueness.same_initial_raw_ae

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniqueness.weak_solution_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniqueness.weak_solution_exists_unique

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.null_endpoint_raw_histories_are_not_pointwise_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.null_endpoint_raw_histories_are_not_pointwise_unique

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.nonrange_initial_has_unique_weak_evolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.nonrange_initial_has_unique_weak_evolution

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.signed_forcing_selects_actual_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.signed_forcing_selects_actual_equilibrium

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.different_initial_traces_only_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionUniquenessRegressions.different_initial_traces_only_contract
