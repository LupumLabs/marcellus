import Navier.FreeSurface.PiecewiseMixedCharge.EnergyHistory
import Navier.FreeSurface.PiecewiseCharge.History

/-! The same original reference history, exact semantic times and physical
solution class, with the new paired charge meanings. No future solution or
load-continuity premise is introduced. -/

namespace Navier.FreeSurface.PiecewiseMixedCharge.History

open Set Filter MeasureTheory Finset
open Navier.Semantics
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeWeakEnergy
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.FreeSurface.PiecewiseCharge
open ModalCandidate TrajectoryEndpoints PiecewiseCharge.EnergyHistory PiecewiseCharge.History

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def exactRadiusMix (h : PiecewiseCharge.History.Data) (X0 : ℝ) : ℕ → ℝ :=
  Nat.rec X0 (fun n previous => radiusStep previous (cellIMix (h.cell n) : ℝ)
    (cellJ (h.cell n) : ℝ) (h.duration n : ℝ))

theorem exactRadiusMix_nonneg (h : PiecewiseCharge.History.Data) (X0 : ℝ) (hX0 : 0≤X0) (n : ℕ) :
    0≤exactRadiusMix h X0 n := by
  cases n
  · exact hX0
  · exact radiusStep_nonneg _ _ _ _

/-- A finite accepted history needs no weak-solution premise after its final
cell. The endpoint of cell N-1 is the initial frame of cell N by exact join. -/
theorem finite_prefixes (h : PiecewiseCharge.History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n,n<N → h.states n 2=h.states (n+1) 0)
    (u : (m : Fin 3) → ℝ → W (point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m))
    (hu : ∀ n,n<N → ∀ m,MemLp (u m) 2
      (timeMeasure (semanticStart h initial n) (semanticStart h initial (n+1))))
    (weak : ∀ n,n<N → ∀ m,HasWeakTimeDerivative _ _ (semanticStart h initial n)
      (semanticStart h initial (n+1)) (u m)
      (evolutionRhs _ _ (load (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)) (u m)))
    (hU : ∀ n,n<N → ∀ m,ContinuousOn (U m)
      (Icc (semanticStart h initial n) (semanticStart h initial (n+1))))
    (aeU : ∀ n,n<N → ∀ m,U m =ᵐ[timeMeasure (semanticStart h initial n) (semanticStart h initial (n+1))]
      fun t => stateInclusion _ _ (u m t))
    (X : ℕ → ℝ)
    (initialBound : errorRoot h hv initial U 0 (initial : ℝ)≤X 0)
    (outward : ∀ n,n<N → radiusStep (X n) (cellIMix (h.cell n) : ℝ) (cellJ (h.cell n) : ℝ)
      (h.duration n : ℝ)≤X (n+1)) :
    (∀ n,n≤N → errorRoot h hv initial U n (semanticStart h initial n)≤X n) ∧
      (∀ n,n<N → ∀ t : ℝ,t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1)) →
        errorRoot h hv initial U n t≤X (n+1)) := by
  have cellBound (n : ℕ) (hn : n<N) (t : ℝ)
      (ht : t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1))) :
      errorRoot h hv initial U n t ≤ radiusStep
        (errorRoot h hv initial U n (semanticStart h initial n)) (cellIMix (h.cell n) : ℝ)
          (cellJ (h.cell n) : ℝ) (h.duration n : ℝ) := by
    exact PiecewiseMixedCharge.EnergyHistory.cell_bound (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) u U
      (by intro m; have h := hu n hn m; rw [semanticStart_real_succ] at h; exact h)
      (by intro m; have h := weak n hn m; rw [semanticStart_real_succ] at h; exact h)
      (by intro m; have h := hU n hn m; rw [semanticStart_real_succ] at h; exact h)
      (by intro m; have h := aeU n hn m; rw [semanticStart_real_succ] at h; exact h) t
      (by rw [semanticStart_real_succ] at ht; exact ht)
  have steps (n : ℕ) (hn : n≤N) : errorRoot h hv initial U n (semanticStart h initial n)≤X n := by
    induction n with
    | zero => simpa only [semanticStart_zero] using initialBound
    | succ n ih =>
      have hn' : n<N := by omega
      have hj : errorRoot h hv initial U n (semanticStart h initial (n+1))=
          errorRoot h hv initial U (n+1) (semanticStart h initial (n+1)) := by
        unfold errorRoot jointErrorRoot errorEnergy
        change Real.sqrt (∑ m,‖U m _-reference h hv initial n m _‖^2/2)=
          Real.sqrt (∑ m,‖U m _-reference h hv initial (n+1) m _‖^2/2)
        simp_rw [reference_at_end,reference_at_start,joined n hn']
      rw [← hj]
      apply (cellBound n hn' _ ⟨by exact_mod_cast
        (semanticStart_strictMono h hv initial).monotone (Nat.le_succ n),le_rfl⟩).trans
      exact (radiusStep_mono (errorRoot_nonneg _ _ _ _ _ _) (ih (by omega)) le_rfl
        (by exact_mod_cast cellJ_nonneg (h.cell n) (h.cell_valid hv n)) le_rfl
        (by exact_mod_cast (hv.2 n).le) le_rfl).trans (outward n hn')
  refine ⟨steps,?_⟩
  intro n hn t ht
  exact (cellBound n hn t ht).trans ((radiusStep_mono (errorRoot_nonneg _ _ _ _ _ _)
    (steps n hn.le) le_rfl (by exact_mod_cast cellJ_nonneg (h.cell n) (h.cell_valid hv n)) le_rfl
    (by exact_mod_cast (hv.2 n).le) le_rfl).trans (outward n hn))

theorem outward_radii_monotone (h : PiecewiseCharge.History.Data) (hv : h.Valid) (N : ℕ) (X : ℕ → ℝ)
    (initial : 0≤X 0)
    (outward : ∀ n,n<N → radiusStep (X n) (cellIMix (h.cell n) : ℝ) (cellJ (h.cell n) : ℝ)
      (h.duration n : ℝ)≤X (n+1)) :
    ∀ n,n≤N → ∀ j,j≤n → X j≤X n := by
  have positive (n : ℕ) (hn : n≤N) : 0≤X n := by
    cases n
    · exact initial
    · exact (radiusStep_nonneg _ _ _ _).trans (outward _ (by omega))
  intro n hn j hj
  induction n with
  | zero =>
    have hj0 : j=0 := by omega
    simp only [hj0,le_refl]
  | succ n ih =>
    by_cases he : j=n+1
    · subst j; rfl
    · exact (ih (by omega) (by omega)).trans
        ((radiusStep_ge (positive n (by omega))
          (by exact_mod_cast cellIMix_nonneg (h.cell n) (h.cell_valid hv n))).trans
            (outward n (by omega)))

theorem every_time_below_final_radius (h : PiecewiseCharge.History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m)) (X : ℕ → ℝ)
    (initialBound : errorRoot h hv initial U 0 (initial : ℝ)≤X 0)
    (outward : ∀ n,n<N → radiusStep (X n) (cellIMix (h.cell n) : ℝ) (cellJ (h.cell n) : ℝ)
      (h.duration n : ℝ)≤X (n+1))
    (prefixBound : ∀ n,n<N → ∀ t : ℝ,t ∈ Icc (semanticStart h initial n : ℝ)
      (semanticStart h initial (n+1)) → errorRoot h hv initial U n t≤X (n+1)) :
    ∀ n,n<N → ∀ t : ℝ,t ∈ Icc (semanticStart h initial n : ℝ)
      (semanticStart h initial (n+1)) → errorRoot h hv initial U n t≤X N := by
  intro n hn t ht
  exact (prefixBound n hn t ht).trans
    (outward_radii_monotone h hv N X ((errorRoot_nonneg _ _ _ _ _ _).trans initialBound)
      outward N le_rfl (n+1) (by omega))

/-- The final physical history consumer: original source snapshot, actual
weak-solution class on accepted cells, exact predecessor joins and outward
arithmetic. No candidate-specific balance or error inequality is assumed. -/
theorem finite_physical_history (h : PiecewiseCharge.History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n,n<N → h.states n 2=h.states (n+1) 0)
    (u : (m : Fin 3) → ℝ → W (point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m))
    (solution : ∀ n,n<N → SolutionOn h hv initial u U n)
    (source : StateValues) (sourceJoin : h.states 0 0=source) (X : ℕ → ℝ)
    (initialBound : Real.sqrt (∑ m,‖U m (initial : ℝ)-snapshot h hv m source‖^2/2)≤X 0)
    (outward : ∀ n,n<N → radiusStep (X n) (cellIMix (h.cell n) : ℝ) (cellJ (h.cell n) : ℝ)
      (h.duration n : ℝ)≤X (n+1)) :
    ∀ n,n<N → ∀ t : ℝ,t ∈ Icc (semanticStart h initial n : ℝ)
      (semanticStart h initial (n+1)) → errorRoot h hv initial U n t≤X N := by
  have initialError : errorRoot h hv initial U 0 (initial : ℝ)≤X 0 := by
    unfold errorRoot jointErrorRoot errorEnergy
    change Real.sqrt (∑ m,‖U m (initial : ℝ)-reference h hv initial 0 m (initial : ℝ)‖^2/2)≤X 0
    simp_rw [source_join h hv initial source sourceJoin]
    exact initialBound
  have prefixes := finite_prefixes h hv initial N joined u U
    (fun n hn => (solution n hn).memLp) (fun n hn => (solution n hn).weak)
    (fun n hn => (solution n hn).continuous) (fun n hn => (solution n hn).representative)
    X initialError outward
  exact every_time_below_final_radius h hv initial N U X initialError outward prefixes.2

theorem finite_exact_history (h : PiecewiseCharge.History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n,n<N → h.states n 2=h.states (n+1) 0)
    (u : (m : Fin 3) → ℝ → W (point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m))
    (solution : ∀ n,n<N → SolutionOn h hv initial u U n)
    (source : StateValues) (sourceJoin : h.states 0 0=source) (X0 : ℝ)
    (initialBound : Real.sqrt (∑ m,‖U m (initial : ℝ)-snapshot h hv m source‖^2/2)≤X0) :
    ∀ n,n<N → ∀ t : ℝ,t∈Icc (semanticStart h initial n : ℝ)
      (semanticStart h initial (n+1)) → errorRoot h hv initial U n t≤exactRadiusMix h X0 N := by
  apply finite_physical_history h hv initial N joined u U solution source sourceJoin
    (exactRadiusMix h X0) initialBound
  intro n _
  rfl

theorem semantic_horizon (h : PiecewiseCharge.History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ) (positiveN : 0<N)
    (joined : ∀ n,n<N → h.states n 2=h.states (n+1) 0)
    (u : (m : Fin 3) → ℝ → W (point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m))
    (solution : ∀ n,n<N → SolutionOn h hv initial u U n)
    (source : StateValues) (sourceJoin : h.states 0 0=source) (radii : ℕ → ℝ)
    (initialBound : Real.sqrt (∑ m,‖U m (initial : ℝ)-snapshot h hv m source‖^2/2)≤radii 0)
    (outward : ∀ n,n<N → radiusStep (radii n) (cellIMix (h.cell n) : ℝ)
      (cellJ (h.cell n) : ℝ) (h.duration n : ℝ)≤radii (n+1))
    (t : ℝ) (time : t∈Icc (initial : ℝ) (semanticStart h initial N : ℝ)) :
    ∃ n,n<N ∧ t∈Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1)) ∧
      errorRoot h hv initial U n t≤radii N := by
  obtain ⟨n,before,inside⟩ := semantic_cell_cover h hv initial N positiveN t time
  exact ⟨n,before,inside,finite_physical_history h hv initial N joined u U solution
    source sourceJoin radii initialBound outward n before t inside⟩

end
end Navier.FreeSurface.PiecewiseMixedCharge.History
