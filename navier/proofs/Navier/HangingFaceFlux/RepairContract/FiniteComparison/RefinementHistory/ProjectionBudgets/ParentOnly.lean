import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.Basic
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.DyadicContainment

/-! A parent-only edit installs a polynomial on its parent and preserves earlier
polynomial regions. The removed correction is orthogonal to fields polynomial
on that parent, so it is orthogonal to every later state. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets

open scoped InnerProductSpace

noncomputable section

variable {Cell E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The accepted field transitions of a parent-only history. `polynomial k`
specifies fields whose restriction to `k` is one parent polynomial. -/
inductive ParentOnlyStep (polynomial : Cell → Submodule ℝ E) : E → E → Prop where
  | unchanged (x : E) : ParentOnlyStep polynomial x x
  | coarsen {x y : E} (parent : Cell) (installed : y ∈ polynomial parent)
      (preserved : ∀ k, x ∈ polynomial k → y ∈ polynomial k)
      (orthogonal : x - y ∈ (polynomial parent)ᗮ) : ParentOnlyStep polynomial x y

namespace ParentOnlyStep

/-- Within one aligned dyadic tree, restriction, frozen disjoint regions and
identity on an already feasible parent imply persistence of older polynomials. -/
theorem of_dyadicCoarsening {D : ℕ}
    {polynomial : {k : Quadtree.Cell // k.l ≤ D} → Submodule ℝ E}
    {u v : E} (parent : {k : Quadtree.Cell // k.l ≤ D})
    (restricts : ∀ {small large : {k : Quadtree.Cell // k.l ≤ D}},
      (∀ a b, Quadtree.Contains D small.val a b → Quadtree.Contains D large.val a b) →
        polynomial large ≤ polynomial small)
    (installed : v ∈ polynomial parent)
    (fixedIfFit : u ∈ polynomial parent → u = v)
    (frozen : ∀ k, ¬ Quadtree.Cell.Overlap D k.val parent.val → u ∈ polynomial k → v ∈ polynomial k)
    (orthogonal : u - v ∈ (polynomial parent)ᗮ) : ParentOnlyStep polynomial u v := by
  refine .coarsen parent installed ?_ orthogonal
  intro k old
  by_cases overlap : Quadtree.Cell.Overlap D k.val parent.val
  · by_cases level : k.val.l ≤ parent.val.l
    · have parentFit : u ∈ polynomial parent :=
        restricts (fun _ _ => DyadicContainment.contains_of_overlap level parent.property overlap) old
      exact fixedIfFit parentFit ▸ old
    · exact restricts (fun _ _ => DyadicContainment.contains_of_overlap (Nat.lt_of_not_ge level).le
        k.property (Quadtree.Cell.overlap_symm.mp overlap)) installed
  · exact frozen k overlap old

variable {polynomial : Cell → Submodule ℝ E} {x : ℕ → E} {n : ℕ}

private theorem preserves {u v : E} (step : ParentOnlyStep polynomial u v) (k : Cell)
    (input : u ∈ polynomial k) : v ∈ polynomial k := by
  cases step with
  | unchanged => exact input
  | coarsen _ _ preserved _ => exact preserved k input

private theorem orthogonal_of_persists {u v z : E} (step : ParentOnlyStep polynomial u v)
    (later : ∀ k, v ∈ polynomial k → z ∈ polynomial k) : ⟪u - v, z⟫_ℝ = 0 := by
  cases step with
  | unchanged => simp
  | coarsen parent installed _ orthogonal =>
    exact ((polynomial parent).mem_orthogonal' _).mp orthogonal _ (later parent installed)

variable (history : ∀ i < n, ParentOnlyStep polynomial (x i) (x (i + 1)))

include history

private theorem polynomial_persists (k : Cell) {a b : ℕ} (ordered : a ≤ b)
    (bound : b ≤ n) (initial : x a ∈ polynomial k) : x b ∈ polynomial k := by
  induction b, ordered using Nat.le_induction with
  | base => exact initial
  | succ j _ ih => exact (history j (by omega)).preserves k (ih (by omega))

/-- The correction at step `i` is invisible in the inner product with any
state reached after that step. -/
theorem correction_orthogonal_later {i j : ℕ} (later : i < j) (bound : j ≤ n) :
    ⟪x i - x (i + 1), x j⟫_ℝ = 0 :=
  (history i (later.trans_le bound)).orthogonal_of_persists
    (fun k => polynomial_persists history k later bound)

theorem self_pairing : ⟪x 0, x n⟫_ℝ = ‖x n‖ ^ 2 := by
  have equal (j : ℕ) (bound : j ≤ n) : ⟪x 0, x n⟫_ℝ = ⟪x j, x n⟫_ℝ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := correction_orthogonal_later history (show j < n by omega) (le_refl n)
      rw [inner_sub_left] at h
      exact (ih (by omega)).trans (sub_eq_zero.mp h)
  exact (equal n le_rfl).trans (real_inner_self_eq_norm_sq _)

theorem energy : ‖x 0‖ ^ 2 = squaredLoss x n + ‖x n‖ ^ 2 := by
  induction n with
  | zero => simp [squaredLoss]
  | succ n ih =>
    have prior := ih (fun i hi => history i (hi.trans (Nat.lt_succ_self n)))
    have h := correction_orthogonal_later history (Nat.lt_succ_self n) (le_refl (n + 1))
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
    rw [squaredLoss, Finset.sum_range_succ, ← squaredLoss, norm_sub_sq_real]
    linarith only [prior, h]

/-- For a parent-only history the actual squared changes are an endpoint
certificate with constant one. There is no mesh closure assumption. -/
theorem endpoint_sq : ‖x 0 - x n‖ ^ 2 = squaredLoss x n := by
  rw [norm_sub_sq_real, self_pairing history]
  linarith only [energy history]

theorem positive_of_squaredLoss (row : E →L[ℝ] ℝ) (start : 0 < row (x 0))
    (margin : ‖row‖ ^ 2 * squaredLoss x n < (row (x 0)) ^ 2) : 0 < row (x n) :=
  positive_of_endpoint_sq row (endpoint_sq history).le start margin

end ParentOnlyStep

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets
