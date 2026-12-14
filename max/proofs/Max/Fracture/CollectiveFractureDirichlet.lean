import Max.Fracture.CollectiveFracture
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Equilibrium verification and lower evidence on the forced-intact springs. -/

namespace Max.CollectiveFracture.Instance

open Finset
open scoped BigOperators

set_option autoImplicit false

variable {V E F : Type*} (A : Instance V E)

/-- The oriented force of a spring at a specified displacement. -/
def springForce [Field F] (u : V → F) (e : E) : F :=
  (A.stiffness e : F) * A.drop u e

private theorem springForce_cast (u : V → ℚ) (e : E) :
    ((A.springForce u e : ℚ) : ℝ) = A.springForce (fun i => (u i : ℝ)) e := by
  simp [springForce, drop]

private theorem elastic_cast (edges : Finset E) (u : V → ℚ) :
    ((A.elastic edges u : ℚ) : ℝ) = A.elastic edges (fun i => (u i : ℝ)) := by
  simp [elastic, drop, Rat.cast_sum, pow_two]

private theorem charge_cast (crack : Finset E) :
    ((A.charge crack : ℚ) : ℝ) = (A.charge crack : ℝ) := by
  simp [charge, Rat.cast_sum]

private theorem springEnergy_nonneg (u : V → ℝ) (e : E) :
    0 ≤ (A.stiffness e : ℝ) * A.drop u e ^ 2 / 2 :=
  div_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (A.stiffness_pos e).le) (sq_nonneg _)) (by norm_num)

/-- Check the prescribed values of a rational displacement. -/
def checkFeasible [Fintype V] (u : V → ℚ) : Bool :=
  decide (∀ v, (match A.anchor v with
    | none => true
    | some a => decide (u v = a)) = true)

theorem checkFeasible_eq_true_iff [Fintype V] (u : V → ℚ) :
    A.checkFeasible u = true ↔ A.Feasible u := by
  simp only [checkFeasible, decide_eq_true_eq]
  constructor
  · intro h v a ha
    simpa only [ha, decide_eq_true_eq, Rat.cast_id] using h v
  · intro h v
    cases ha : A.anchor v with
    | none => rfl
    | some a => simpa only [decide_eq_true_eq, Rat.cast_id] using h v a ha

variable [DecidableEq V]

/-- A displacement satisfies the prescribed values and balances the selected springs
at every free vertex. -/
def Equilibrium [Field F] (edges : Finset E) (u : V → F) : Prop :=
  A.Feasible u ∧ A.Balanced edges (A.springForce u)

private theorem divergence_cast (edges : Finset E) (p : E → ℚ) (i : V) :
    ((A.divergence edges p i : ℚ) : ℝ) = A.divergence edges (fun e => (p e : ℝ)) i := by
  simp only [divergence, Rat.cast_sum, Rat.cast_sub, apply_ite, Rat.cast_zero]

theorem equilibrium_cast (edges : Finset E) {u : V → ℚ} (h : A.Equilibrium edges u) :
    A.Equilibrium edges (fun i => (u i : ℝ)) := by
  refine ⟨fun i a ha => congrArg (fun q : ℚ => (q : ℝ)) (h.1 i a ha), ?_⟩
  intro i hi
  have balance : ((A.divergence edges (A.springForce u) i : ℚ) : ℝ) = 0 := by
    rw [h.2 i hi, Rat.cast_zero]
  simpa only [A.divergence_cast, A.springForce_cast] using balance

variable [Fintype V]

/-- Check the anchors and the free-vertex residuals over exactly the selected edges. -/
def checkEquilibrium (edges : Finset E) (u : V → ℚ) : Bool :=
  A.checkFeasible u &&
    decide (∀ v, A.anchor v = none → A.divergence edges (A.springForce u) v = 0)

theorem checkEquilibrium_eq_true_iff (edges : Finset E) (u : V → ℚ) :
    A.checkEquilibrium edges u = true ↔ A.Equilibrium edges u := by
  simp only [checkEquilibrium, Bool.and_eq_true, A.checkFeasible_eq_true_iff,
    decide_eq_true_eq, Equilibrium, Balanced]

private theorem equilibrium_cross_zero (edges : Finset E) {u v : V → ℝ}
    (hu : A.Equilibrium edges u) (hv : A.Feasible v) :
    ∑ e ∈ edges, A.springForce u e * A.drop (v - u) e = 0 := by
  rw [A.sum_drop_mul_eq]
  apply sum_eq_zero
  intro i _
  cases h : A.anchor i with
  | none => rw [hu.2 i h, mul_zero]
  | some a => simp [Pi.sub_apply, hv i a h, hu.1 i a h]

/-- At equilibrium, each feasible comparison differs in energy by exactly the
quadratic energy of its perturbation. The graph may have disconnected components. -/
theorem equilibrium_completedSquare (edges : Finset E) {u v : V → ℝ}
    (hu : A.Equilibrium edges u) (hv : A.Feasible v) :
    A.elastic edges v = A.elastic edges u + A.elastic edges (v - u) := by
  have hdrop (e : E) : A.drop v e = A.drop u e + A.drop (v - u) e := by
    simp only [drop, Pi.sub_apply]
    ring
  calc
    _ = A.elastic edges u + A.elastic edges (v - u) +
        ∑ e ∈ edges, A.springForce u e * A.drop (v - u) e := by
      unfold elastic
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      rw [hdrop e]
      simp only [springForce]
      ring
    _ = _ := by rw [A.equilibrium_cross_zero edges hu hv, add_zero]

theorem elastic_min_of_equilibrium (edges : Finset E) {u v : V → ℝ}
    (hu : A.Equilibrium edges u) (hv : A.Feasible v) : A.elastic edges u ≤ A.elastic edges v := by
  rw [A.equilibrium_completedSquare edges hu hv]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => A.springEnergy_nonneg (v - u) e)

variable [DecidableEq E]

/-- Forced-broken charges and the minimum on the forced-intact springs give a lower
bound for every completion of a valid branch. -/
theorem forcedIntactEquilibrium_lower (ctx : Context E) (valid : ctx.Valid A.current)
    {u : V → ℝ} (hu : A.Equilibrium ctx.intact u) :
    A.LowerBound ctx ((A.charge ctx.broken : ℝ) + A.elastic ctx.intact u) := by
  intro crack v hc hv
  have intact : ctx.intact ⊆ A.current \ crack := by
    intro e he
    exact mem_sdiff.mpr ⟨valid.2.1 he, fun h => (disjoint_left.mp hc.2.2) he h⟩
  have charges : (A.charge ctx.broken : ℝ) ≤ A.charge crack :=
    sum_le_sum_of_subset_of_nonneg hc.2.1 (fun e _ _ => Rat.cast_nonneg.mpr (A.cost_pos e).le)
  have springs : A.elastic ctx.intact v ≤ A.elastic (A.current \ crack) v :=
    sum_le_sum_of_subset_of_nonneg intact (fun e _ _ => A.springEnergy_nonneg v e)
  rw [energy, add_comm (A.elastic (A.current \ crack) v) (A.charge crack : ℝ)]
  exact add_le_add charges ((A.elastic_min_of_equilibrium ctx.intact hu hv).trans springs)

/-- Checked value of the forced-intact Dirichlet leaf. The unassigned springs are
absent from the equilibrium problem for this bound. -/
def checkDirichlet (ctx : Context E) (u : V → ℚ) : Option ℚ :=
  if ctx.Valid A.current ∧ A.checkEquilibrium ctx.intact u = true then
    some (A.charge ctx.broken + A.elastic ctx.intact u)
  else none

theorem checkDirichlet_eq_some_iff (ctx : Context E) (u : V → ℚ) (bound : ℚ) :
    A.checkDirichlet ctx u = some bound ↔
      ctx.Valid A.current ∧ A.Equilibrium ctx.intact u ∧
        A.charge ctx.broken + A.elastic ctx.intact u = bound := by
  unfold checkDirichlet
  split
  · rename_i passed
    constructor
    · intro h
      exact ⟨passed.1, (A.checkEquilibrium_eq_true_iff _ _).mp passed.2, Option.some.inj h⟩
    · exact fun ⟨_, _, h⟩ => congrArg some h
  · rename_i failed
    constructor
    · intro h
      contradiction
    · rintro ⟨valid, eq, _⟩
      exact (failed ⟨valid, (A.checkEquilibrium_eq_true_iff _ _).mpr eq⟩).elim

theorem checkDirichlet_sound (ctx : Context E) (u : V → ℚ) (bound : ℚ)
    (h : A.checkDirichlet ctx u = some bound) : A.LowerBound ctx (bound : ℝ) := by
  obtain ⟨valid, eq, hbound⟩ := (A.checkDirichlet_eq_some_iff ctx u bound).mp h
  rw [← hbound, Rat.cast_add, A.elastic_cast, A.charge_cast]
  exact A.forcedIntactEquilibrium_lower ctx valid (A.equilibrium_cast ctx.intact eq)

end Max.CollectiveFracture.Instance
