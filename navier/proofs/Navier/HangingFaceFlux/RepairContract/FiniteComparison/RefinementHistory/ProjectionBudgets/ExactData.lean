import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.FiniteDimensional
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0

/-! Exact-data applications. A bounded mesh library represented by old spaces in
one finite-dimensional physical inner product qualifies when the data map is common,
each space supplies an exact lift, and the initial fiber has a representative in
all the used spaces. The physical application checks a signed observation for
the existing whole-side RT₀ one-ring coarsener. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets

open ExactDataCoarsening

noncomputable section

section Library

variable {ι E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup D] [Module ℝ D]

/-- Projecting onto an exact-data fiber can use any matching old representative
as its anchor. -/
theorem leastChange_at_matching_anchor {W : Submodule ℝ E} {data : E →ₗ[ℝ] D}
    [(oldDirections W data).HasOrthogonalProjection] (lift : DataLift W data) {w a : E}
    (ha : a ∈ W) (matching : data a = data w) :
    (leastChange lift w : E) = affineMinimizer (oldDirections W data) a w := by
  have mem := (sub_mem_oldDirections_iff lift w ⟨a, ha⟩).2 matching
  have fixed := (oldDirections W data).starProjection_eq_self_iff.mpr mem
  change (oldDirections W data).starProjection (a - (lift.toLinearMap w : E)) =
    a - (lift.toLinearMap w : E) at fixed
  rw [coe_leastChange, affineMinimizer, affineMinimizer,
    show w - (lift.toLinearMap w : E) = (w - a) + (a - (lift.toLinearMap w : E)) by abel,
    map_add, fixed]
  abel

/-- One constant for a fixed physical metric, data map, and finite library.
The endpoint estimate and strict signed margin hold for every length and order of
exact least-change operations. The common field and realized datum may vary from
one history to the next. -/
theorem finite_exactData_library_certificate [FiniteDimensional ℝ E] (data : E →ₗ[ℝ] D)
    (old : ι → Submodule ℝ E) (library : Finset ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : E) (label : ℕ → ι) (x : ℕ → E) (n : ℕ)
      (lift : ∀ i < n, DataLift (old (label i)) data),
      (∀ i < n, label i ∈ library) → (∀ i < n, a ∈ old (label i)) → data a = data (x 0) →
      (∀ i (hi : i < n), x (i + 1) = (leastChange (lift i hi) (x i) : E)) →
      data (x n) = data (x 0) ∧ ‖x 0 - x n‖ ^ 2 ≤ C ^ 2 * squaredLoss x n ∧
        ∀ row : E →L[ℝ] ℝ, 0 < row (x 0) →
          ‖row‖ ^ 2 * (C ^ 2 * squaredLoss x n) < (row (x 0)) ^ 2 → 0 < row (x n) := by
  obtain ⟨C, hC, uniform⟩ :=
    finite_library_affine_displacement (fun j => oldDirections (old j) data) library
  refine ⟨C, hC, ?_⟩
  intro a label x n lift allowed anchor matching step
  have preserved (i : ℕ) (hi : i ≤ n) : data (x i) = data (x 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [step i (by omega), leastChange_data, ih (by omega)]
  have endpoint := uniform a label x n allowed fun i hi =>
    (step i hi).trans (leastChange_at_matching_anchor (lift i hi) (anchor i hi)
      (matching.trans (preserved i hi.le).symm))
  exact ⟨preserved n le_rfl, endpoint, fun row => positive_of_endpoint_sq row endpoint⟩

end Library

section Physical

open OldOptimum PhysicalRT0
open TargetGap (Field Scalar HasH1Gradient)

/-- In every whole-side RT₀ ring layout, a strict gradient-distance margin
keeps a signed parent-field row positive, with each retained neighbor preserved. -/
theorem rt0_whole_side_signed_margin {fine : Set Side} {r : FreshRing fine} {f : ℝ} {b : Faces}
    (admitted : r.Admissible f) (data_eq : r.data = b.data f) (row : Field →L[ℝ] ℝ)
    (initial : 0 < row (fluxField r.patch))
    (margin : ‖row‖ ^ 2 *
      Metric.infDist (fluxField r.patch) {q : Field | ∃ v : Scalar, HasH1Gradient v q} ^ 2 <
      (row (fluxField r.patch)) ^ 2) :
    0 < row (fluxField (r.coarsen admitted).parent.restrict) ∧
      ∀ s (hs : s ∈ fine), (r.coarsen admitted).neighbors s hs = r.neighbors s hs := by
  have cost : ‖fluxField r.patch - fluxField (r.coarsen admitted).parent.restrict‖ ^ 2 ≤
      r.changeSq admitted := by
    rw [norm_sub_rev, FreshRing.changeSq_eq admitted]
    apply le_add_of_nonneg_right
    positivity
  refine ⟨positive_of_endpoint_sq row (cost.trans_eq
    (rt0_ring_changeSq_eq_gradientDistance_sq admitted data_eq)) initial margin, ?_⟩
  exact rt0_ring_neighbors_eq admitted data_eq

end Physical

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets
