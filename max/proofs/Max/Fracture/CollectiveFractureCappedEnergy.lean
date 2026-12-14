import Max.Fracture.CollectiveFracture
import Max.Fracture.CollectiveFractureEnvelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The capped spring objective and its connection to the root fracture lower bound. -/

namespace Max.CollectiveFracture

open scoped BigOperators

set_option autoImplicit false

namespace Instance

variable {V E : Type*} (A : Instance V E)

/-- The pointwise capped objective sums the contributions of current springs. -/
noncomputable def cappedEnergy (u : V → ℝ) : ℝ :=
  ∑ e ∈ A.current, min ((A.stiffness e : ℝ) * A.drop u e ^ 2 / 2) (A.cost e : ℝ)

/-- Rupture precisely the current springs whose rupture charge is strictly cheaper. -/
noncomputable def cheaperCrack (u : V → ℝ) : Finset E :=
  A.current.filter (fun e => (A.cost e : ℝ) < (A.stiffness e : ℝ) * A.drop u e ^ 2 / 2)

@[simp] theorem mem_cheaperCrack {u : V → ℝ} {e : E} :
    e ∈ A.cheaperCrack u ↔
      e ∈ A.current ∧ (A.cost e : ℝ) < (A.stiffness e : ℝ) * A.drop u e ^ 2 / 2 :=
  Finset.mem_filter

theorem cheaperCrack_subset_current (u : V → ℝ) : A.cheaperCrack u ⊆ A.current :=
  fun _ mem => (A.mem_cheaperCrack.mp mem).1

theorem not_mem_cheaperCrack_of_tie {u : V → ℝ} {e : E}
    (tie : (A.stiffness e : ℝ) * A.drop u e ^ 2 / 2 = (A.cost e : ℝ)) :
    e ∉ A.cheaperCrack u := by
  simp [tie]

variable [DecidableEq E]

private theorem energy_eq_sum (crack : Finset E) (u : V → ℝ) (admissible : crack ⊆ A.current) :
    A.energy crack u = ∑ e ∈ A.current,
      if e ∈ crack then (A.cost e : ℝ) else (A.stiffness e : ℝ) * A.drop u e ^ 2 / 2 := by
  change A.energy crack u = ∑ e ∈ A.current, crack.piecewise (fun e => (A.cost e : ℝ))
    (fun e => (A.stiffness e : ℝ) * A.drop u e ^ 2 / 2) e
  rw [Finset.sum_piecewise, Finset.inter_eq_right.mpr admissible, energy, elastic, charge, add_comm]

theorem cappedEnergy_le_energy (crack : Finset E) (u : V → ℝ)
    (admissible : crack ⊆ A.current) : A.cappedEnergy u ≤ A.energy crack u := by
  rw [cappedEnergy, A.energy_eq_sum crack u admissible]
  apply Finset.sum_le_sum
  intro e _
  by_cases broken : e ∈ crack
  · rw [if_pos broken]
    exact min_le_right _ _
  · rw [if_neg broken]
    exact min_le_left _ _

theorem energy_cheaperCrack (u : V → ℝ) : A.energy (A.cheaperCrack u) u = A.cappedEnergy u := by
  rw [A.energy_eq_sum _ u (A.cheaperCrack_subset_current u), cappedEnergy]
  apply Finset.sum_congr rfl
  intro e current
  by_cases cheaper : (A.cost e : ℝ) < (A.stiffness e : ℝ) * A.drop u e ^ 2 / 2
  · rw [if_pos (A.mem_cheaperCrack.mpr ⟨current, cheaper⟩), min_eq_right cheaper.le]
  · have intact : e ∉ A.cheaperCrack u := fun mem => cheaper (A.mem_cheaperCrack.mp mem).2
    rw [if_neg intact, min_eq_left (le_of_not_gt cheaper)]

/-- A universal bound on the capped objective covers exactly the root fracture problem. -/
theorem lowerBound_root_iff_cappedEnergy (bound : ℝ) : A.LowerBound Context.root bound ↔
    ∀ u : V → ℝ, A.Feasible u → bound ≤ A.cappedEnergy u := by
  constructor
  · intro lower u feasible
    rw [← A.energy_cheaperCrack u]
    exact lower _ u ⟨A.cheaperCrack_subset_current u, Finset.empty_subset _, disjoint_bot_left⟩ feasible
  · intro lower crack u covered feasible
    exact (lower u feasible).trans (A.cappedEnergy_le_energy crack u covered.1)

/-- A root envelope dominated by every feasible capped score yields a fracture lower bound. -/
theorem lowerBound_root_of_envelope (env : Envelope) (root : V)
    (sound : ∀ u : V → ℝ, A.Feasible u → env.eval (u root) ≤ A.cappedEnergy u) :
    A.LowerBound Context.root (env.minimum : ℝ) :=
  (A.lowerBound_root_iff_cappedEnergy _).mpr fun u feasible =>
    (env.minimum_le_eval (u root)).trans (sound u feasible)

end Instance

end Max.CollectiveFracture
