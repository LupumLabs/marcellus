import Max.Arithmetic.DirectedRedistributionBarrier
import Max.Arithmetic.DirectedRedistributionCanonical

/-! The exact bounded phase criterion for a reserve strictly below every outgoing degree. -/

namespace Max.DirectedRedistribution.Network

open Finset
open scoped BigOperators

set_option autoImplicit false

variable {V : Type*} [Fintype V] (G : Network V)

/-- The distance from the reserve to one chip below the firing threshold. -/
def phaseDeficit (reserve : V → ℕ) (v : V) : ℤ := (G.degree v : ℤ) - 1 - reserve v

private theorem phaseDeficit_nonnegative (reserve : V → ℕ)
    (capped : ∀ v, reserve v < G.degree v) (v : V) : 0 ≤ G.phaseDeficit reserve v := by
  have hc := capped v
  unfold phaseDeficit
  omega

/-- A nonzero, reduced script satisfying the deficit inequality. -/
def ReducedPhase (P : G.PeriodRegistration) (reserve q : V → ℕ) : Prop :=
  q ≠ 0 ∧ (∃ v, q v < P.period v) ∧
    ∀ v, G.laplacian (fun u => (q u : ℤ)) v ≤ G.phaseDeficit reserve v

/-- A nonzero, nonterminal phase in the coordinate box bounded by the period. -/
def BadPhase (P : G.PeriodRegistration) (reserve q : V → ℕ) : Prop :=
  q ≠ 0 ∧ q ≠ P.period ∧ (∀ v, q v ≤ P.period v) ∧
    ∀ v, G.laplacian (fun u => (q u : ℤ)) v ≤ G.phaseDeficit reserve v

theorem BadPhase.reducedPhase {G : Network V} {P : G.PeriodRegistration} {reserve q : V → ℕ}
    (h : G.BadPhase P reserve q) : G.ReducedPhase P reserve q := by
  refine ⟨h.1, ?_, h.2.2.2⟩
  by_contra! hdeficient
  apply h.2.1
  funext v
  exact le_antisymm (h.2.2.1 v) (hdeficient v)

private theorem laplacian_nonpositive_of_zero (q : V → ℕ) {v : V} (hq : q v = 0) :
    G.laplacian (fun u => (q u : ℤ)) v ≤ 0 := by
  have incoming : 0 ≤ ∑ u, (G.amount u v : ℤ) * q u :=
    sum_nonneg fun u _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  simp only [laplacian, hq, Nat.cast_zero, mul_zero, zero_sub]
  omega

private theorem reducedPhase_laplacian_ne_zero (P : G.PeriodRegistration) {reserve q : V → ℕ}
    (phase : G.ReducedPhase P reserve q) : G.laplacian (fun u => (q u : ℤ)) ≠ 0 := by
  intro hzero
  have least := P.reduced_le q 0 phase.2.1 (fun v => by
    rw [show G.laplacian (fun u => (q u : ℤ)) v = 0 from congrFun hzero v]
    simp [laplacian])
  apply phase.1
  funext v
  exact Nat.eq_zero_of_le_zero (least v)

/-- The canonical source associated with a reduced phase is globally frozen. -/
theorem not_universal_of_reducedPhase [DecidableEq V] (P : G.PeriodRegistration) (reserve : V → ℕ)
    (capped : ∀ v, reserve v < G.degree v) {q : V → ℕ} (phase : G.ReducedPhase P reserve q) :
    ¬ G.Universal reserve := by
  apply G.not_universal_of_frozen_canonical reserve (fun u => (q u : ℤ))
    (G.reducedPhase_laplacian_ne_zero P phase)
  intro v
  have hnonnegative := G.phaseDeficit_nonnegative reserve capped v
  have hbound := phase.2.2 v
  simp only [inventory, phaseDeficit] at hnonnegative hbound ⊢
  omega

theorem not_universal_of_badPhase [DecidableEq V] (P : G.PeriodRegistration) (reserve : V → ℕ)
    (capped : ∀ v, reserve v < G.degree v) {q : V → ℕ} (phase : G.BadPhase P reserve q) :
    ¬ G.Universal reserve :=
  G.not_universal_of_reducedPhase P reserve capped phase.reducedPhase

private theorem exists_reducedPhase_of_not_universal [DecidableEq V] [Nonempty V] (P : G.PeriodRegistration)
    (reserve : V → ℕ) (capped : ∀ v, reserve v < G.degree v) (failed : ¬ G.Universal reserve) :
    ∃ q, G.ReducedPhase P reserve q := by
  classical
  simp only [Universal, not_forall] at failed
  obtain ⟨x, y, ⟨z, hz⟩, unreachable⟩ := failed
  obtain ⟨r, balance, ⟨j, hj⟩⟩ := P.exists_reduced z
  rcases G.schedule_or_pendingBarrier (inventory y reserve) r with
    ⟨word, legal, reaches, _⟩ | ⟨q, barrier⟩
  · have initial : (fun v => inventory y reserve v + G.laplacian (fun u => (r u : ℤ)) v) =
        inventory x reserve := by
      funext v
      rw [balance, congrFun hz v]
      simp only [inventory]
      omega
    rw [initial] at legal reaches
    exact (unreachable ⟨word, legal, reaches⟩).elim
  · have nonzero : q ≠ 0 := by
      intro eq
      obtain ⟨v, hv⟩ := barrier.1
      simp [eq] at hv
    refine ⟨q, nonzero, ⟨j, (barrier.2.1 j).trans_lt hj⟩, ?_⟩
    intro v
    by_cases pending : 0 < q v
    · have blocked := barrier.2.2 v pending
      simp only [inventory, phaseDeficit] at blocked ⊢
      omega
    · have hzero : q v = 0 := by omega
      exact (G.laplacian_nonpositive_of_zero q hzero).trans
        (G.phaseDeficit_nonnegative reserve capped v)

theorem not_universal_iff_exists_reducedPhase [DecidableEq V] [Nonempty V] (P : G.PeriodRegistration)
    (reserve : V → ℕ) (capped : ∀ v, reserve v < G.degree v) :
    ¬ G.Universal reserve ↔ ∃ q, G.ReducedPhase P reserve q :=
  ⟨G.exists_reducedPhase_of_not_universal P reserve capped,
    fun ⟨_, phase⟩ => G.not_universal_of_reducedPhase P reserve capped phase⟩

/-- At a coordinate with positive remainder, dropping the period and truncating
the other coordinates at zero can only increase its incoming term. -/
private theorem laplacian_truncate_le (P : G.PeriodRegistration) (q : V → ℕ)
    {v : V} (active : P.period v < q v) :
    G.laplacian (fun u => ((q u - P.period u : ℕ) : ℤ)) v ≤
      G.laplacian (fun u => (q u : ℤ)) v := by
  have incoming :
      (∑ u, (G.amount u v : ℤ) * ((q u : ℤ) - P.period u)) ≤
        ∑ u, (G.amount u v : ℤ) * ((q u - P.period u : ℕ) : ℤ) := by
    apply sum_le_sum
    intro u _
    exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  have diagonal : ((q v - P.period v : ℕ) : ℤ) = (q v : ℤ) - P.period v := by omega
  have periodZero := congrFun P.laplacian_zero v
  simp only [laplacian, Pi.zero_apply] at periodZero
  simp only [mul_sub, sum_sub_distrib] at incoming
  simp only [laplacian, diagonal, mul_sub]
  omega

private theorem truncate_reducedPhase (P : G.PeriodRegistration) (reserve : V → ℕ)
    (capped : ∀ v, reserve v < G.degree v) {q : V → ℕ} (phase : G.ReducedPhase P reserve q)
    {u : V} (active : P.period u < q u) :
    G.ReducedPhase P reserve (fun v => q v - P.period v) ∧
      (∑ v, (q v - P.period v)) < ∑ v, q v := by
  have nonzero : (fun v => q v - P.period v) ≠ 0 := by
    intro eq
    have atActive := congrFun eq u
    simp only [Pi.zero_apply] at atActive
    omega
  obtain ⟨j, hj⟩ := phase.2.1
  refine ⟨⟨nonzero, ⟨j, ?_⟩, ?_⟩, ?_⟩
  · change q j - P.period j < P.period j
    rw [Nat.sub_eq_zero_of_le hj.le]
    exact P.positive j
  · intro v
    by_cases hv : P.period v < q v
    · exact (G.laplacian_truncate_le P q hv).trans (phase.2.2 v)
    · have inactive : q v - P.period v = 0 := by omega
      exact (G.laplacian_nonpositive_of_zero _ inactive).trans
        (G.phaseDeficit_nonnegative reserve capped v)
  · apply sum_lt_sum (fun v _ => Nat.sub_le _ _)
    exact ⟨u, mem_univ u, Nat.sub_lt (by omega) (P.positive u)⟩

/-- A minimum-size reduced phase fits in the period box. Otherwise truncation
would give a smaller nonzero reduced phase with the same deficit bound. -/
theorem exists_badPhase_iff_exists_reducedPhase (P : G.PeriodRegistration) (reserve : V → ℕ)
    (capped : ∀ v, reserve v < G.degree v) :
    (∃ q, G.BadPhase P reserve q) ↔ ∃ q, G.ReducedPhase P reserve q := by
  constructor
  · rintro ⟨q, phase⟩
    exact ⟨q, phase.reducedPhase⟩
  · classical
    rintro ⟨q, phase⟩
    let good (n : ℕ) : Prop := ∃ q : V → ℕ, G.ReducedPhase P reserve q ∧ (∑ v, q v) = n
    have any : ∃ n, good n := ⟨_, q, phase, rfl⟩
    obtain ⟨r, hr, size⟩ := Nat.find_spec any
    have fits : ∀ v, r v ≤ P.period v := by
      by_contra! large
      obtain ⟨v, hv⟩ := large
      obtain ⟨smaller, drop⟩ := G.truncate_reducedPhase P reserve capped hr hv
      have another : good (∑ w, (r w - P.period w)) := ⟨_, smaller, rfl⟩
      have minimal := Nat.find_min' any another
      omega
    have notPeriod : r ≠ P.period := by
      intro eq
      obtain ⟨v, hv⟩ := hr.2.1
      rw [eq] at hv
      exact (lt_irrefl _ hv).elim
    exact ⟨r, hr.1, notPeriod, fits, hr.2.2⟩

/-- A capped reserve is universal exactly when its finite period box contains
no nonzero phase other than the period itself that meets the deficit bounds. -/
theorem universal_iff_no_badPhase [DecidableEq V] [Nonempty V] (P : G.PeriodRegistration) (reserve : V → ℕ)
    (capped : ∀ v, reserve v < G.degree v) :
    G.Universal reserve ↔ ¬ ∃ q, G.BadPhase P reserve q := by
  constructor
  · rintro universal ⟨q, hq⟩
    exact G.not_universal_of_badPhase P reserve capped hq universal
  · intro none
    by_contra failed
    exact none ((G.exists_badPhase_iff_exists_reducedPhase P reserve capped).mpr
      (G.exists_reducedPhase_of_not_universal P reserve capped failed))

/-- Check the reserve cap and a supplied negative phase against the registered period. -/
def checkBadPhase (P : G.PeriodRegistration) (reserve q : V → ℕ) : Bool :=
  decide ((∀ v, reserve v < G.degree v) ∧ q ≠ 0 ∧ q ≠ P.period ∧ (∀ v, q v ≤ P.period v) ∧
    ∀ v, G.laplacian (fun u => (q u : ℤ)) v ≤ G.phaseDeficit reserve v)

theorem checkBadPhase_eq_true_iff (P : G.PeriodRegistration) (reserve q : V → ℕ) :
    G.checkBadPhase P reserve q = true ↔
      (∀ v, reserve v < G.degree v) ∧ G.BadPhase P reserve q := by
  simp only [checkBadPhase, decide_eq_true_eq, BadPhase]

theorem checkBadPhase_sound [DecidableEq V] (P : G.PeriodRegistration) (reserve q : V → ℕ)
    (passed : G.checkBadPhase P reserve q = true) : ¬ G.Universal reserve := by
  obtain ⟨cap, phase⟩ := (G.checkBadPhase_eq_true_iff P reserve q).mp passed
  exact G.not_universal_of_badPhase P reserve cap phase

end Max.DirectedRedistribution.Network
