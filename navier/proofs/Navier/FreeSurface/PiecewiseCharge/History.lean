import Navier.FreeSurface.PiecewiseCharge.EnergyHistory
import Navier.FreeSurface.PiecewiseCharge.TrajectoryEndpoints

/-! Exact semantic times and predecessor/source joins. Traction endpoints may
jump between cells; no load continuity or state reset is required. -/

namespace Navier.FreeSurface.PiecewiseCharge.History

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open ModalCandidate TrajectoryEndpoints EnergyHistory

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

structure Data where
  parameters : Fin 6 → ℚ
  duration : ℕ → ℚ
  states : ℕ → Fin 3 → StateValues
  dual : ℕ → Fin 3 → DualValues
  endpointLoad : ℕ → Fin 2 → Fin 3 → Fin 3 → Fin 2 → ℚ

def Data.cell (h : Data) (n : ℕ) : CellData :=
  ⟨h.parameters,h.duration n,h.states n,h.dual n,h.endpointLoad n⟩

def Data.Valid (h : Data) : Prop := (∀ i,0<h.parameters i) ∧ ∀ n,0<h.duration n

theorem Data.cell_valid (h : Data) (hv : h.Valid) (n : ℕ) : (h.cell n).Valid :=
  ⟨hv.1,hv.2 n⟩

def semanticStart (h : Data) (initial : ℚ) (n : ℕ) : ℚ :=
  initial+∑ i ∈ range n,h.duration i

theorem semanticStart_zero (h : Data) (initial : ℚ) : semanticStart h initial 0=initial := by
  simp [semanticStart]

theorem semanticStart_succ (h : Data) (initial : ℚ) (n : ℕ) :
    semanticStart h initial (n+1)=semanticStart h initial n+h.duration n := by
  simp only [semanticStart,sum_range_succ]
  ring

theorem semanticStart_real_succ (h : Data) (initial : ℚ) (n : ℕ) :
    (semanticStart h initial (n+1) : ℝ)=
      (semanticStart h initial n : ℝ)+(h.duration n : ℝ) := by
  rw [semanticStart_succ,Rat.cast_add]

theorem semanticStart_strictMono (h : Data) (hv : h.Valid) (initial : ℚ) :
    StrictMono (semanticStart h initial) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [semanticStart_succ]
  exact lt_add_of_pos_right _ (hv.2 n)

abbrev point (h : Data) (hv : h.Valid) := ModalCandidate.point (h.cell 0) (h.cell_valid hv 0)

def reference (h : Data) (hv : h.Valid) (initial : ℚ) (n : ℕ) (m : Fin 3) (t : ℝ) :
    X (point h hv) (frequency m) :=
  state (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) t

def snapshot (h : Data) (hv : h.Valid) (m : Fin 3) (s : StateValues) :
    X (point h hv) (frequency m) :=
  TrajectoryEndpoints.snapshot (h.cell 0) (h.cell_valid hv 0) m s

theorem reference_at_start (h : Data) (hv : h.Valid) (initial : ℚ) (n : ℕ) (m : Fin 3) :
    reference h hv initial n m (semanticStart h initial n)=snapshot h hv m (h.states n 0) :=
  state_at_start (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)

theorem reference_at_end (h : Data) (hv : h.Valid) (initial : ℚ) (n : ℕ) (m : Fin 3) :
    reference h hv initial n m (semanticStart h initial (n+1))=snapshot h hv m (h.states n 2) := by
  rw [semanticStart_real_succ]
  exact state_at_end (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)

theorem predecessor_join (h : Data) (hv : h.Valid) (initial : ℚ)
    (joined : ∀ n,h.states n 2=h.states (n+1) 0) (n : ℕ) (m : Fin 3) :
    reference h hv initial n m (semanticStart h initial (n+1))=
      reference h hv initial (n+1) m (semanticStart h initial (n+1)) := by
  rw [reference_at_end,reference_at_start,joined]

theorem source_join (h : Data) (hv : h.Valid) (initial : ℚ) (source : StateValues)
    (joined : h.states 0 0=source) (m : Fin 3) :
    reference h hv initial 0 m (initial : ℝ)=snapshot h hv m source := by
  simpa only [semanticStart_zero,joined] using reference_at_start h hv initial 0 m

def errorRoot (h : Data) (hv : h.Valid) (initial : ℚ)
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m)) (n : ℕ) (t : ℝ) : ℝ :=
  jointErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t

theorem errorRoot_nonneg (h : Data) (hv : h.Valid) (initial : ℚ)
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m)) (n : ℕ) (t : ℝ) :
    0≤errorRoot h hv initial U n t := Real.sqrt_nonneg _

theorem errorRoot_join (h : Data) (hv : h.Valid) (initial : ℚ)
    (joined : ∀ n,h.states n 2=h.states (n+1) 0)
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m)) (n : ℕ) :
    errorRoot h hv initial U n (semanticStart h initial (n+1))=
      errorRoot h hv initial U (n+1) (semanticStart h initial (n+1)) := by
  unfold errorRoot jointErrorRoot errorEnergy
  change Real.sqrt (∑ m,‖U m _-reference h hv initial n m _‖^2/2)=
    Real.sqrt (∑ m,‖U m _-reference h hv initial (n+1) m _‖^2/2)
  simp_rw [predecessor_join h hv initial joined n]

def exactRadius (h : Data) (X0 : ℝ) : ℕ → ℝ :=
  Nat.rec X0 (fun n previous => radiusStep previous ((h.cell n).I : ℝ)
    ((h.cell n).K : ℝ) (h.duration n : ℝ))

theorem radiusStep_ge {X I K D : ℝ} (hX : 0≤X) (hI : 0≤I) : X≤radiusStep X I K D := by
  have h : X≤Real.sqrt (X^2+I/4) :=
    (Real.le_sqrt hX (add_nonneg (sq_nonneg _) (div_nonneg hI (by norm_num)))).mpr (by linarith)
  exact h.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem exactRadius_nonneg (h : Data) (X0 : ℝ) (hX0 : 0≤X0) (n : ℕ) :
    0≤exactRadius h X0 n := by
  cases n
  · exact hX0
  · exact radiusStep_nonneg _ _ _ _

/-- Every cell uses its actual weak equation on the exact rational semantic
interval. The one supplied continuous trace is shared across all joins. -/
theorem all_prefixes (h : Data) (hv : h.Valid) (initial : ℚ)
    (joined : ∀ n,h.states n 2=h.states (n+1) 0)
    (u : (m : Fin 3) → ℝ → W (point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m))
    (hu : ∀ n m,MemLp (u m) 2
      (timeMeasure (semanticStart h initial n) (semanticStart h initial (n+1))))
    (weak : ∀ n m,HasWeakTimeDerivative _ _ (semanticStart h initial n)
      (semanticStart h initial (n+1)) (u m)
      (evolutionRhs _ _ (load (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)) (u m)))
    (hU : ∀ n m,ContinuousOn (U m)
      (Icc (semanticStart h initial n) (semanticStart h initial (n+1))))
    (aeU : ∀ n m,U m =ᵐ[timeMeasure (semanticStart h initial n) (semanticStart h initial (n+1))]
      fun t => stateInclusion _ _ (u m t))
    (X : ℕ → ℝ)
    (initialBound : errorRoot h hv initial U 0 (initial : ℝ)≤X 0)
    (outward : ∀ n,radiusStep (X n) ((h.cell n).I : ℝ) ((h.cell n).K : ℝ)
      (h.duration n : ℝ)≤X (n+1)) :
    (∀ n,errorRoot h hv initial U n (semanticStart h initial n)≤X n) ∧
      (∀ n (t : ℝ),t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1)) →
        errorRoot h hv initial U n t≤X (n+1)) := by
  have cellBound (n : ℕ) (t : ℝ)
      (ht : t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1))) :
      errorRoot h hv initial U n t ≤ radiusStep
        (errorRoot h hv initial U n (semanticStart h initial n)) ((h.cell n).I : ℝ)
          ((h.cell n).K : ℝ) (h.duration n : ℝ) := by
    have hbound := cell_bound (h.cell n) (h.cell_valid hv n) (semanticStart h initial n)
      u U (by intro m; have h := hu n m; rw [semanticStart_real_succ] at h; exact h)
      (by intro m; have h := weak n m; rw [semanticStart_real_succ] at h; exact h)
      (by intro m; have h := hU n m; rw [semanticStart_real_succ] at h; exact h)
      (by intro m; have h := aeU n m; rw [semanticStart_real_succ] at h; exact h) t
      (by rw [semanticStart_real_succ] at ht; exact ht)
    exact hbound
  have steps (n : ℕ) : errorRoot h hv initial U n (semanticStart h initial n)≤X n := by
    induction n with
    | zero => simpa only [semanticStart_zero] using initialBound
    | succ n ih =>
      rw [← errorRoot_join h hv initial joined U n]
      apply (cellBound n _ ⟨by exact_mod_cast (semanticStart_strictMono h hv initial).monotone (Nat.le_succ n),le_rfl⟩).trans
      exact (radiusStep_mono (errorRoot_nonneg _ _ _ _ _ _) ih le_rfl
        (by exact_mod_cast (h.cell n).K_nonneg (h.cell_valid hv n)) le_rfl
        (by exact_mod_cast (hv.2 n).le) le_rfl).trans (outward n)
  refine ⟨steps,?_⟩
  intro n t ht
  exact (cellBound n t ht).trans ((radiusStep_mono (errorRoot_nonneg _ _ _ _ _ _)
    (steps n) le_rfl (by exact_mod_cast (h.cell n).K_nonneg (h.cell_valid hv n)) le_rfl
    (by exact_mod_cast (hv.2 n).le) le_rfl).trans (outward n))

/-- A finite accepted history needs no weak-solution premise after its final
cell. The endpoint of cell N-1 is the initial frame of cell N by exact join. -/
theorem finite_prefixes (h : Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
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
    (outward : ∀ n,n<N → radiusStep (X n) ((h.cell n).I : ℝ) ((h.cell n).K : ℝ)
      (h.duration n : ℝ)≤X (n+1)) :
    (∀ n,n≤N → errorRoot h hv initial U n (semanticStart h initial n)≤X n) ∧
      (∀ n,n<N → ∀ t : ℝ,t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1)) →
        errorRoot h hv initial U n t≤X (n+1)) := by
  have cellBound (n : ℕ) (hn : n<N) (t : ℝ)
      (ht : t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1))) :
      errorRoot h hv initial U n t ≤ radiusStep
        (errorRoot h hv initial U n (semanticStart h initial n)) ((h.cell n).I : ℝ)
          ((h.cell n).K : ℝ) (h.duration n : ℝ) := by
    exact cell_bound (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) u U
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
        (by exact_mod_cast (h.cell n).K_nonneg (h.cell_valid hv n)) le_rfl
        (by exact_mod_cast (hv.2 n).le) le_rfl).trans (outward n hn')
  refine ⟨steps,?_⟩
  intro n hn t ht
  exact (cellBound n hn t ht).trans ((radiusStep_mono (errorRoot_nonneg _ _ _ _ _ _)
    (steps n hn.le) le_rfl (by exact_mod_cast (h.cell n).K_nonneg (h.cell_valid hv n)) le_rfl
    (by exact_mod_cast (hv.2 n).le) le_rfl).trans (outward n hn))

theorem outward_radii_monotone (h : Data) (hv : h.Valid) (N : ℕ) (X : ℕ → ℝ)
    (initial : 0≤X 0)
    (outward : ∀ n,n<N → radiusStep (X n) ((h.cell n).I : ℝ) ((h.cell n).K : ℝ)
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
          (by exact_mod_cast (h.cell n).I_nonneg (h.cell_valid hv n))).trans
            (outward n (by omega)))

theorem every_time_below_final_radius (h : Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m)) (X : ℕ → ℝ)
    (initialBound : errorRoot h hv initial U 0 (initial : ℝ)≤X 0)
    (outward : ∀ n,n<N → radiusStep (X n) ((h.cell n).I : ℝ) ((h.cell n).K : ℝ)
      (h.duration n : ℝ)≤X (n+1))
    (prefixBound : ∀ n,n<N → ∀ t : ℝ,t ∈ Icc (semanticStart h initial n : ℝ)
      (semanticStart h initial (n+1)) → errorRoot h hv initial U n t≤X (n+1)) :
    ∀ n,n<N → ∀ t : ℝ,t ∈ Icc (semanticStart h initial n : ℝ)
      (semanticStart h initial (n+1)) → errorRoot h hv initial U n t≤X N := by
  intro n hn t ht
  exact (prefixBound n hn t ht).trans
    (outward_radii_monotone h hv N X ((errorRoot_nonneg _ _ _ _ _ _).trans initialBound)
      outward N le_rfl (n+1) (by omega))

structure SolutionOn (h : Data) (hv : h.Valid) (initial : ℚ)
    (u : (m : Fin 3) → ℝ → W (point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m)) (n : ℕ) : Prop where
  memLp : ∀ m,MemLp (u m) 2
    (timeMeasure (semanticStart h initial n) (semanticStart h initial (n+1)))
  weak : ∀ m,HasWeakTimeDerivative _ _ (semanticStart h initial n)
    (semanticStart h initial (n+1)) (u m)
    (evolutionRhs _ _ (load (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)) (u m))
  continuous : ∀ m,ContinuousOn (U m)
    (Icc (semanticStart h initial n) (semanticStart h initial (n+1)))
  representative : ∀ m,U m =ᵐ[timeMeasure (semanticStart h initial n) (semanticStart h initial (n+1))]
    fun t => stateInclusion _ _ (u m t)

/-- The final physical history consumer: original source snapshot, actual
weak-solution class on accepted cells, exact predecessor joins and outward
arithmetic. No candidate-specific balance or error inequality is assumed. -/
theorem finite_physical_history (h : Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n,n<N → h.states n 2=h.states (n+1) 0)
    (u : (m : Fin 3) → ℝ → W (point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point h hv) (frequency m))
    (solution : ∀ n,n<N → SolutionOn h hv initial u U n)
    (source : StateValues) (sourceJoin : h.states 0 0=source) (X : ℕ → ℝ)
    (initialBound : Real.sqrt (∑ m,‖U m (initial : ℝ)-snapshot h hv m source‖^2/2)≤X 0)
    (outward : ∀ n,n<N → radiusStep (X n) ((h.cell n).I : ℝ) ((h.cell n).K : ℝ)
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

theorem semantic_cell_cover (h : Data) (_hv : h.Valid) (initial : ℚ) (N : ℕ)
    (hN : 0<N) (t : ℝ) (ht : t∈Icc (initial : ℝ) (semanticStart h initial N)) :
    ∃ n,n<N ∧ t∈Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hz : N=0
    · subst N
      exact ⟨0,by omega,by simpa only [semanticStart_zero] using ht⟩
    · by_cases last : (semanticStart h initial N : ℝ)≤t
      · exact ⟨N,by omega,last,ht.2⟩
      · obtain ⟨n,hn,hnt⟩ := ih (by omega) ⟨ht.1,(not_le.mp last).le⟩
        exact ⟨n,by omega,hnt⟩

end
end Navier.FreeSurface.PiecewiseCharge.History
