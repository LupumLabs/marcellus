import Navier.FreeSurface.PiecewiseCharge.RateMixedEnvelope
import Navier.FreeSurface.PiecewiseCharge.History

/-! Rate joins and the rate history. The reference rate jumps at every join;
the actual rate is continuous across a join only where the traction is, which
is a stated premise. The history is cut at the first declared traction jump;
no bound is claimed after it. -/

namespace Navier.FreeSurface.PiecewiseCharge.RateHistory

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open ModalCandidate EnergyHistory History RateEnvelope RateMixedEnvelope
open Navier.FreeSurface.PiecewiseMixedCharge

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-- Reference rate of cell n at semantic time. -/
def rateReference (h : History.Data) (hv : h.Valid) (initial : ℚ) (n : ℕ) (m : Fin 3) (t : ℝ) :
    X (History.point h hv) (frequency m) :=
  rateState (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) t

/-- Rate error root of cell n for a rate trace U. -/
def rateErrorRoot (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (∑ m,‖U m t-rateReference h hv initial n m t‖^2/2)

theorem rateErrorRoot_nonneg (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (n : ℕ) (t : ℝ) :
    0≤rateErrorRoot h hv initial U n t := Real.sqrt_nonneg _

/-- Reference rate words at the end (node 2) and start (node 0) of cell n. -/
def endRate (h : History.Data) (n : ℕ) : StateValues := (h.cell n).rate.states 2
def startRate (h : History.Data) (n : ℕ) : StateValues := (h.cell n).rate.states 0

theorem rateReference_at_start (h : History.Data) (hv : h.Valid) (initial : ℚ) (n : ℕ) (m : Fin 3) :
    rateReference h hv initial n m (semanticStart h initial n)=
      History.snapshot h hv m (startRate h n) :=
  TrajectoryEndpoints.state_at_start (h.cell n).rate (rateValid _ (h.cell_valid hv n)) m
    (semanticStart h initial n)

theorem rateReference_at_end (h : History.Data) (hv : h.Valid) (initial : ℚ) (n : ℕ) (m : Fin 3) :
    rateReference h hv initial n m (semanticStart h initial (n+1))=
      History.snapshot h hv m (endRate h n) := by
  rw [semanticStart_real_succ]
  exact TrajectoryEndpoints.state_at_end (h.cell n).rate (rateValid _ (h.cell_valid hv n)) m
    (semanticStart h initial n)

/-- Energy norm of the reference rate jump at the join after cell n. -/
def rateJump (h : History.Data) (hv : h.Valid) (n : ℕ) : ℝ :=
  Real.sqrt (∑ m,‖History.snapshot h hv m (endRate h n)-
    History.snapshot h hv m (startRate h (n+1))‖^2/2)

theorem rateJump_nonneg (h : History.Data) (hv : h.Valid) (n : ℕ) : 0≤rateJump h hv n :=
  Real.sqrt_nonneg _

/-- Rest start: with zero actual rate, the initial rate error is the energy
root of the start rate words. -/
theorem rest_start_error (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (rest : ∀ m,U m (initial : ℝ)=0) :
    rateErrorRoot h hv initial U 0 (initial : ℝ)=
      Real.sqrt (∑ m,‖History.snapshot h hv m (startRate h 0)‖^2/2) := by
  have hs := rateReference_at_start h hv initial 0
  rw [semanticStart_zero] at hs
  simp only [rateErrorRoot,rest,hs,zero_sub,norm_neg]

theorem energy_triangle {E : Fin 3 → Type*} [∀ m,NormedAddCommGroup (E m)]
    (a b : (m : Fin 3) → E m) :
    Real.sqrt (∑ m,‖a m+b m‖^2/2)≤Real.sqrt (∑ m,‖a m‖^2/2)+Real.sqrt (∑ m,‖b m‖^2/2) := by
  have h := sharp_aggregation (fun m => ‖a m+b m‖) (fun m => ‖a m‖) (fun m => ‖b m‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun m => norm_add_le _ _)
  have half (x : Fin 3 → ℝ) : Real.sqrt (∑ m,x m^2/2)=Real.sqrt (∑ m,x m^2)/Real.sqrt 2 := by
    rw [← sum_div]
    exact Real.sqrt_div' _ (by norm_num)
  rw [half (fun m => ‖a m+b m‖),half (fun m => ‖a m‖),half (fun m => ‖b m‖),← add_div]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg 2)

/-- Rate join. Premise: the actual rate is continuous at the join, i.e. the
rate traces of cells n and n+1 agree there. Then the start error of cell n+1
is at most the end error of cell n plus the reference rate jump. -/
theorem rate_join (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (U V : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (n : ℕ)
    (continuous : ∀ m,U m (semanticStart h initial (n+1))=V m (semanticStart h initial (n+1))) :
    rateErrorRoot h hv initial V (n+1) (semanticStart h initial (n+1))≤
      rateErrorRoot h hv initial U n (semanticStart h initial (n+1))+rateJump h hv n := by
  have split (m : Fin 3) : V m (semanticStart h initial (n+1))-
      rateReference h hv initial (n+1) m (semanticStart h initial (n+1))=
      (U m (semanticStart h initial (n+1))-
        rateReference h hv initial n m (semanticStart h initial (n+1)))+
      (History.snapshot h hv m (endRate h n)-History.snapshot h hv m (startRate h (n+1))) := by
    rw [← continuous m,rateReference_at_end,rateReference_at_start]
    abel
  unfold rateErrorRoot rateJump
  simp_rw [split]
  exact energy_triangle _ _

/-! Generic composition of cell bounds and inexact joins. -/

theorem compose (L : ℕ) (T : ℕ → ℝ) (e : ℕ → ℝ → ℝ) (I K D J X Xp : ℕ → ℝ)
    (nonneg : ∀ n,0≤e n (T n)) (hK : ∀ n,0≤K n) (hD : ∀ n,0≤D n)
    (order : ∀ n,T n≤T (n+1))
    (cell : ∀ n,n<L → ∀ t ∈ Icc (T n) (T (n+1)),
      e n t≤radiusStep (e n (T n)) (I n) (K n) (D n))
    (join : ∀ n,n+1<L → e (n+1) (T (n+1))≤e n (T (n+1))+J n)
    (initial : e 0 (T 0)≤X 0)
    (outward : ∀ n,n<L → radiusStep (X n) (I n) (K n) (D n)≤Xp n)
    (joinOut : ∀ n,n+1<L → Xp n+J n≤X (n+1)) :
    (∀ n,n<L → e n (T n)≤X n) ∧ (∀ n,n<L → ∀ t ∈ Icc (T n) (T (n+1)),e n t≤Xp n) := by
  have start : ∀ n,n<L → e n (T n)≤X n := by
    intro n
    induction n with
    | zero => intro _; exact initial
    | succ n ih =>
      intro hn
      have hn' : n<L := by omega
      have endBound : e n (T (n+1))≤Xp n :=
        (cell n hn' _ ⟨order n,le_rfl⟩).trans
          ((radiusStep_mono (nonneg n) (ih hn') le_rfl (hK n) le_rfl (hD n) le_rfl).trans
            (outward n hn'))
      linarith [join n hn,joinOut n hn]
  refine ⟨start,?_⟩
  intro n hn t ht
  exact (cell n hn t ht).trans ((radiusStep_mono (nonneg n) (start n hn) le_rfl (hK n) le_rfl
    (hD n) le_rfl).trans (outward n hn))

/-- Outward radii are monotone along the prefix. -/
theorem radii_monotone (L : ℕ) (I K D J X Xp : ℕ → ℝ) (hI : ∀ n,0≤I n) (hJ : ∀ n,0≤J n)
    (outward : ∀ n,n<L → radiusStep (X n) (I n) (K n) (D n)≤Xp n)
    (joinOut : ∀ n,n+1<L → Xp n+J n≤X (n+1)) :
    ∀ n k,n≤k → k<L → Xp n≤Xp k := by
  intro n k hnk
  induction k,hnk using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k _ ih =>
    intro hk
    have hk' : k<L := by omega
    have hXp : 0≤Xp k := (radiusStep_nonneg _ _ _ _).trans (outward k hk')
    have hX : 0≤X (k+1) := by linarith [joinOut k hk,hJ k]
    have grow := radiusStep_ge (K := K (k+1)) (D := D (k+1)) hX (hI (k+1))
    linarith [ih hk',joinOut k hk,hJ k,outward (k+1) hk]

/-! Declared traction jumps and the cut. -/

/-- The traction words of cell n at its end equal those of cell n+1 at its start. -/
def TractionContinuous (h : History.Data) (n : ℕ) : Prop := h.endpointLoad n 1=h.endpointLoad (n+1) 0

/-- No declared traction jump at the joins inside the first L cells. -/
def JumpFree (h : History.Data) (L : ℕ) : Prop := ∀ n,n+1<L → TractionContinuous h n

open Classical in
/-- The longest jump-free prefix of the first N cells. -/
def jumpCut (h : History.Data) (N : ℕ) : ℕ := Nat.findGreatest (JumpFree h) N

theorem jumpCut_le (h : History.Data) (N : ℕ) : jumpCut h N≤N := by
  classical
  exact Nat.findGreatest_le N

theorem jumpCut_jumpFree (h : History.Data) (N : ℕ) : JumpFree h (jumpCut h N) := by
  classical
  exact Nat.findGreatest_spec (P := JumpFree h) (Nat.zero_le N) (fun n hn => by omega)

/-- A jump-free history is not cut. -/
theorem jumpCut_of_jumpFree (h : History.Data) (N : ℕ) (free : JumpFree h N) : jumpCut h N=N := by
  classical
  exact Nat.findGreatest_eq free

/-- A cut before N sits at a declared traction jump. -/
theorem jumpCut_declared (h : History.Data) (N : ℕ) (cut : jumpCut h N<N) :
    0<jumpCut h N ∧ ¬TractionContinuous h (jumpCut h N-1) := by
  classical
  have notFree : ¬JumpFree h (jumpCut h N+1) :=
    Nat.findGreatest_is_greatest (P := JumpFree h) (Nat.lt_succ_self _) (by omega)
  have free := jumpCut_jumpFree h N
  have positive : 0<jumpCut h N := by
    by_contra zero
    apply notFree
    intro n hn
    omega
  refine ⟨positive,?_⟩
  intro continuous
  apply notFree
  intro n hn
  by_cases last : n+1<jumpCut h N
  · exact free n last
  · have : n=jumpCut h N-1 := by omega
    subst this
    exact continuous

/-! The rate history. -/

/-- Continuum premise on cell n: the actual rate, with energy-class weak form
v and continuous trace U, solves the differentiated weak problem. -/
structure RateSolutionOn (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (v : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (n : ℕ) : Prop where
  memLp : ∀ m,MemLp (v m) 2
    (timeMeasure (semanticStart h initial n) (semanticStart h initial (n+1)))
  weak : ∀ m,HasWeakTimeDerivative _ _ (semanticStart h initial n)
    (semanticStart h initial (n+1)) (v m)
    (evolutionRhs _ _ (rateLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)) (v m))
  continuous : ∀ m,ContinuousOn (U m)
    (Icc (semanticStart h initial n) (semanticStart h initial (n+1)))
  representative : ∀ m,U m =ᵐ[timeMeasure (semanticStart h initial n)
    (semanticStart h initial (n+1))] fun t => stateInclusion _ _ (v m t)

theorem rate_cell (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (v : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (n : ℕ)
    (solution : RateSolutionOn h hv initial v U n) (t : ℝ)
    (ht : t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1))) :
    rateErrorRoot h hv initial U n t≤
      radiusStep (rateErrorRoot h hv initial U n (semanticStart h initial n))
        ((h.cell n).rate.I : ℝ) ((h.cell n).rate.K : ℝ) (h.duration n : ℝ) :=
  rate_cell_bound (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) v U
    (by intro m; have s := solution.memLp m; rw [semanticStart_real_succ] at s; exact s)
    (by intro m; have s := solution.weak m; rw [semanticStart_real_succ] at s; exact s)
    (by intro m; have s := solution.continuous m; rw [semanticStart_real_succ] at s; exact s)
    (by intro m; have s := solution.representative m; rw [semanticStart_real_succ] at s; exact s)
    t (by rw [semanticStart_real_succ] at ht; exact ht)

theorem mixed_rate_cell (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (v : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (n : ℕ)
    (solution : RateSolutionOn h hv initial v U n) (t : ℝ)
    (ht : t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1))) :
    rateErrorRoot h hv initial U n t≤
      radiusStep (rateErrorRoot h hv initial U n (semanticStart h initial n))
        (Split.cellISplit (h.cell n).rate (rateRow (h.cell n)) : ℝ)
        (Split.cellJSplit (h.cell n).rate (rateRow (h.cell n)) : ℝ) (h.duration n : ℝ) :=
  mixed_rate_cell_bound (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) v U
    (by intro m; have s := solution.memLp m; rw [semanticStart_real_succ] at s; exact s)
    (by intro m; have s := solution.weak m; rw [semanticStart_real_succ] at s; exact s)
    (by intro m; have s := solution.continuous m; rw [semanticStart_real_succ] at s; exact s)
    (by intro m; have s := solution.representative m; rw [semanticStart_real_succ] at s; exact s)
    t (by rw [semanticStart_real_succ] at ht; exact ht)

/-- Baseline rate history over the first N cells, cut at the first declared
traction jump. Premises: the continuum premise on every cell before the cut,
continuity of the actual rate at every join with continuous traction, an
initial rate bound, and outward radii. Conclusion: on every cell n before the
cut the rate error is at most Xp n. Nothing is claimed after the cut. -/
theorem rate_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (v : ℕ → (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : ℕ → (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n,n<jumpCut h N → RateSolutionOn h hv initial (v n) (U n) n)
    (continuity : ∀ n,n+1<N → TractionContinuous h n →
      ∀ m,U n m (semanticStart h initial (n+1))=U (n+1) m (semanticStart h initial (n+1)))
    (X Xp : ℕ → ℝ)
    (initialBound : rateErrorRoot h hv initial (U 0) 0 (initial : ℝ)≤X 0)
    (outward : ∀ n,n<jumpCut h N → radiusStep (X n) ((h.cell n).rate.I : ℝ)
      ((h.cell n).rate.K : ℝ) (h.duration n : ℝ)≤Xp n)
    (joinOut : ∀ n,n+1<jumpCut h N → Xp n+rateJump h hv n≤X (n+1)) :
    ∀ n,n<jumpCut h N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1)),
      rateErrorRoot h hv initial (U n) n t≤Xp n :=
  (compose (jumpCut h N) (fun n => (semanticStart h initial n : ℝ))
    (fun n t => rateErrorRoot h hv initial (U n) n t)
    (fun n => ((h.cell n).rate.I : ℝ)) (fun n => ((h.cell n).rate.K : ℝ))
    (fun n => (h.duration n : ℝ)) (rateJump h hv) X Xp
    (fun _ => rateErrorRoot_nonneg _ _ _ _ _ _)
    (fun n => by exact_mod_cast (h.cell n).rate.K_nonneg (rateValid _ (h.cell_valid hv n)))
    (fun n => by exact_mod_cast (hv.2 n).le)
    (fun n => by exact_mod_cast (semanticStart_strictMono h hv initial).monotone (Nat.le_succ n))
    (fun n hn t ht => rate_cell h hv initial (v n) (U n) n (solution n hn) t ht)
    (fun n hn => rate_join h hv initial (U n) (U (n+1)) n
      (continuity n (by have := jumpCut_le h N; omega) (jumpCut_jumpFree h N n hn)))
    (by simpa only [semanticStart_zero] using initialBound) outward joinOut).2

/-- Mixed rate history: the same composition with I_mix,rate and J_rate. -/
theorem mixed_rate_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (v : ℕ → (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : ℕ → (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n,n<jumpCut h N → RateSolutionOn h hv initial (v n) (U n) n)
    (continuity : ∀ n,n+1<N → TractionContinuous h n →
      ∀ m,U n m (semanticStart h initial (n+1))=U (n+1) m (semanticStart h initial (n+1)))
    (X Xp : ℕ → ℝ)
    (initialBound : rateErrorRoot h hv initial (U 0) 0 (initial : ℝ)≤X 0)
    (outward : ∀ n,n<jumpCut h N → radiusStep (X n)
      (Split.cellISplit (h.cell n).rate (rateRow (h.cell n)) : ℝ)
      (Split.cellJSplit (h.cell n).rate (rateRow (h.cell n)) : ℝ) (h.duration n : ℝ)≤Xp n)
    (joinOut : ∀ n,n+1<jumpCut h N → Xp n+rateJump h hv n≤X (n+1)) :
    ∀ n,n<jumpCut h N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1)),
      rateErrorRoot h hv initial (U n) n t≤Xp n :=
  (compose (jumpCut h N) (fun n => (semanticStart h initial n : ℝ))
    (fun n t => rateErrorRoot h hv initial (U n) n t)
    (fun n => (Split.cellISplit (h.cell n).rate (rateRow (h.cell n)) : ℝ))
    (fun n => (Split.cellJSplit (h.cell n).rate (rateRow (h.cell n)) : ℝ))
    (fun n => (h.duration n : ℝ)) (rateJump h hv) X Xp
    (fun _ => rateErrorRoot_nonneg _ _ _ _ _ _)
    (fun n => by exact_mod_cast Split.cellJSplit_nonneg _ (rateValid _ (h.cell_valid hv n)) _)
    (fun n => by exact_mod_cast (hv.2 n).le)
    (fun n => by exact_mod_cast (semanticStart_strictMono h hv initial).monotone (Nat.le_succ n))
    (fun n hn t ht => mixed_rate_cell h hv initial (v n) (U n) n (solution n hn) t ht)
    (fun n hn => rate_join h hv initial (U n) (U (n+1)) n
      (continuity n (by have := jumpCut_le h N; omega) (jumpCut_jumpFree h N n hn)))
    (by simpa only [semanticStart_zero] using initialBound) outward joinOut).2

/-- Horizon form: every time on the jump-free prefix is below the last radius. -/
theorem rate_history_horizon (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (v : ℕ → (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : ℕ → (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n,n<jumpCut h N → RateSolutionOn h hv initial (v n) (U n) n)
    (continuity : ∀ n,n+1<N → TractionContinuous h n →
      ∀ m,U n m (semanticStart h initial (n+1))=U (n+1) m (semanticStart h initial (n+1)))
    (X Xp : ℕ → ℝ)
    (initialBound : rateErrorRoot h hv initial (U 0) 0 (initial : ℝ)≤X 0)
    (outward : ∀ n,n<jumpCut h N → radiusStep (X n) ((h.cell n).rate.I : ℝ)
      ((h.cell n).rate.K : ℝ) (h.duration n : ℝ)≤Xp n)
    (joinOut : ∀ n,n+1<jumpCut h N → Xp n+rateJump h hv n≤X (n+1)) :
    ∀ n,n<jumpCut h N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1)),
      rateErrorRoot h hv initial (U n) n t≤Xp (jumpCut h N-1) := fun n hn t ht =>
  (rate_history h hv initial N v U solution continuity X Xp initialBound outward joinOut n hn t ht).trans
    (radii_monotone (jumpCut h N) (fun n => ((h.cell n).rate.I : ℝ))
      (fun n => ((h.cell n).rate.K : ℝ)) (fun n => (h.duration n : ℝ)) (rateJump h hv) X Xp
      (fun n => by exact_mod_cast (h.cell n).rate.I_nonneg (rateValid _ (h.cell_valid hv n)))
      (rateJump_nonneg h hv) outward joinOut n _ (by omega) (by omega))

theorem mixed_rate_history_horizon (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (v : ℕ → (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : ℕ → (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n,n<jumpCut h N → RateSolutionOn h hv initial (v n) (U n) n)
    (continuity : ∀ n,n+1<N → TractionContinuous h n →
      ∀ m,U n m (semanticStart h initial (n+1))=U (n+1) m (semanticStart h initial (n+1)))
    (X Xp : ℕ → ℝ)
    (initialBound : rateErrorRoot h hv initial (U 0) 0 (initial : ℝ)≤X 0)
    (outward : ∀ n,n<jumpCut h N → radiusStep (X n)
      (Split.cellISplit (h.cell n).rate (rateRow (h.cell n)) : ℝ)
      (Split.cellJSplit (h.cell n).rate (rateRow (h.cell n)) : ℝ) (h.duration n : ℝ)≤Xp n)
    (joinOut : ∀ n,n+1<jumpCut h N → Xp n+rateJump h hv n≤X (n+1)) :
    ∀ n,n<jumpCut h N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n+1)),
      rateErrorRoot h hv initial (U n) n t≤Xp (jumpCut h N-1) := fun n hn t ht =>
  (mixed_rate_history h hv initial N v U solution continuity X Xp initialBound outward joinOut
    n hn t ht).trans
    (radii_monotone (jumpCut h N)
      (fun n => (Split.cellISplit (h.cell n).rate (rateRow (h.cell n)) : ℝ))
      (fun n => (Split.cellJSplit (h.cell n).rate (rateRow (h.cell n)) : ℝ))
      (fun n => (h.duration n : ℝ)) (rateJump h hv) X Xp
      (fun n => by exact_mod_cast Split.cellISplit_nonneg _ (rateValid _ (h.cell_valid hv n)) _)
      (rateJump_nonneg h hv) outward joinOut n _ (by omega) (by omega))

end
end Navier.FreeSurface.PiecewiseCharge.RateHistory
