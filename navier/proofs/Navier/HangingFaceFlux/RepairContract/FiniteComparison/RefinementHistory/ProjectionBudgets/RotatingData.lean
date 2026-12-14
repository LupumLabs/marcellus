import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.RotatingLines
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A nonzero fixed exact datum in three real dimensions. The data coordinate is
orthogonal to the rotating plane. Every old space admits the same nonzero exact
representative, and the true least-change map acts by the plane projection on each
matching fiber. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RotatingData

open ExactDataCoarsening RotatingLines

noncomputable section

abbrev Space := WithLp 2 (Plane × ℝ)

def field (p : Plane) (d : ℝ) : Space := WithLp.toLp 2 (p, d)

/-- The exact-data row reads the last coordinate. -/
def datum : Space →ₗ[ℝ] ℝ := (WithLp.sndL 2 ℝ Plane ℝ).toLinearMap

/-- The observed row reads the first plane coordinate. It is fixed across all histories. -/
def observation : Space →L[ℝ] ℝ := (innerSL ℝ (direction 0)).comp (WithLp.fstL 2 ℝ Plane ℝ)

def oldSpace (S : Submodule ℝ Plane) : Submodule ℝ Space :=
  S.comap (WithLp.fstL 2 ℝ Plane ℝ).toLinearMap

/-- Every plane subspace admits the same linear lift of all data values. -/
def lift (S : Submodule ℝ Plane) : DataLift (oldSpace S) datum where
  toLinearMap :=
    let sectionMap := (WithLp.linearEquiv 2 ℝ (Plane × ℝ)).symm.toLinearMap.comp
      ((LinearMap.inr ℝ Plane ℝ).comp datum)
    sectionMap.codRestrict (oldSpace S) (fun _ => S.zero_mem)
  preserves _ := rfl

private theorem equal_data_norm (p q : Plane) (d : ℝ) : ‖field p d - field q d‖ = ‖p - q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, field]

/-- The actual unique least-change transfer preserves the data coordinate and
performs the orthogonal projection on the plane coordinate. -/
theorem leastChange_field (S : Submodule ℝ Plane) (p : Plane) (d : ℝ) :
    (leastChange (lift S) (field p d) : Space) = field (S.starProjection p) d := by
  let optimum := leastChange (lift S) (field p d)
  let candidate : oldSpace S := ⟨field (S.starProjection p) d, S.starProjection_apply_mem _⟩
  have hc : datum (candidate : Space) = datum (field p d) := rfl
  have observed : (optimum : Space).snd = d := leastChange_data (lift S) (field p d)
  have expand : (optimum : Space) = field (optimum : Space).fst d := by
    exact (WithLp.equiv 2 _).injective (Prod.ext rfl observed)
  have hmin : ‖p - S.starProjection p‖ ≤ ‖p - (optimum : Space).fst‖ := by
    have hm : (optimum : Space).fst - 0 ∈ S := by
      rw [sub_zero]
      exact optimum.property
    simpa only [minimumError, affineMinimizer, sub_zero, zero_add] using
      (minimumError_le S (q := p) hm)
  have hcost : ‖field p d - (candidate : Space)‖ ≤ ‖field p d - (optimum : Space)‖ := by
    change ‖field p d - field (S.starProjection p) d‖ ≤ ‖field p d - (optimum : Space)‖
    rw [expand, equal_data_norm, equal_data_norm]
    exact hmin
  exact (congrArg Subtype.val (leastChange_eq_of_cost_le (lift S) hc hcost)).symm

/-- A unit initial state, a nonzero common datum, and a common nonzero feasible field
still permit sign reversal at arbitrarily small cumulative squared least-change loss
when the library of old spaces may vary with the loss budget. -/
theorem arbitrarily_small_exactData_loss_reversal (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (old : ℕ → Submodule ℝ Space) (oldLift : ∀ i, DataLift (old i) datum)
      (x : ℕ → Space) (a : Space),
      ‖x 0‖ = 1 ∧ datum a = 4 / 5 ∧ (∀ i, a ∈ old i ∧ datum (x i) = 4 / 5) ∧
      (∀ i, x (i + 1) = (leastChange (oldLift i) (x i) : Space)) ∧
      squaredLoss x n < ε ∧ observation (x 0) = 3 / 5 ∧ observation (x n) < -(3 / 10) := by
  obtain ⟨n, v, u, start, row0, _, _, project, budget, terminal⟩ :=
    arbitrarily_small_loss_sign_reversal ε hε
  let c : ℝ := 3 / 5
  let d : ℝ := 4 / 5
  let x := fun i => field (c • u i) d
  let S := fun i => ℝ ∙ v (i + 1)
  refine ⟨n, fun i => oldSpace (S i), fun i => lift (S i), x, field 0 d, ?_, rfl,
    fun i => ⟨(S i).zero_mem, rfl⟩, ?_, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖field (c • u 0) d‖ ^ 2 = 1 ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖c • u 0‖ ^ 2 + ‖d‖ ^ 2 = 1 ^ 2
    rw [norm_smul, start, direction_norm]
    norm_num [c, d, Real.norm_eq_abs]
  · intro i
    change field (c • u (i + 1)) d = (leastChange (lift (S i)) (field (c • u i) d) : Space)
    rw [leastChange_field, map_smul, project]
  · have hs : squaredLoss x n = c ^ 2 * squaredLoss u n := by
      unfold squaredLoss
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change ‖field (c • u i) d - field (c • u (i + 1)) d‖ ^ 2 = _
      rw [equal_data_norm, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hnonneg : 0 ≤ squaredLoss u n := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hs]
    norm_num [c]
    linarith only [hnonneg, budget]
  · change inner ℝ (direction 0) (c • u 0) = 3 / 5
    rw [real_inner_smul_right, row0, mul_one]
  · change inner ℝ (direction 0) (c • u n) < -(3 / 10)
    rw [real_inner_smul_right]
    dsimp [c]
    linarith only [terminal]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RotatingData
