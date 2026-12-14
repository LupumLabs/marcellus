import Navier.HangingFaceFlux.RepairContract.FiniteComparison.BudgetEvidence
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor

/-! One finite core certificate at order `K` improves the core floor at every
order whose native kernel `Zk` contains `ZK` and lies in the weak streams `Xᗮ`. A tail floor
`α + σ` with `ε ≤ σ` then gives the floor `α` on the sum. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A native trial `z` and a weak gradient trial `g` with `(1 - ε) U_K ≤ B` give the core
floor `1 - ε` to the transported field `v - P_{Zk} v`. -/
theorem core_floor_of_trials (X ZK Zk : Submodule ℝ E) [X.HasOrthogonalProjection]
    [Zk.HasOrthogonalProjection] (hnest : ZK ≤ Zk) (hkernel : Zk ≤ Xᗮ) {v z g : E}
    (hz : z ∈ ZK) (hg : g ∈ X) {ε : ℝ} (htrial : (1 - ε) * ‖v - z‖ ^ 2 ≤ dualLower v g) :
    (1 - ε) * ‖v - Zk.starProjection v‖ ^ 2 ≤
      ‖X.starProjection (v - Zk.starProjection v)‖ ^ 2 := by
  have hshift : X.starProjection (v - Zk.starProjection v) = X.starProjection v := by
    rw [map_sub, (X.starProjection_apply_eq_zero_iff).2 (hkernel (Zk.starProjection_apply_mem v)),
      sub_zero]
  have hweak : dualLower v g ≤ ‖X.starProjection v‖ ^ 2 := by
    have h := dualLower_le_minimumError_sq Xᗮ (a := 0) (q := v) (X.le_orthogonal_orthogonal hg)
    simpa [minimumError, affineMinimizer, Submodule.starProjection_orthogonal_val] using h
  have hnative : ‖v - Zk.starProjection v‖ ≤ ‖v - z‖ := by
    have h := minimumError_le Zk (a := 0) (q := v) (t := z) (by simpa using hnest hz)
    simpa [minimumError, affineMinimizer] using h
  rw [hshift]
  rcases le_or_gt 0 (1 - ε) with hε | hε
  · calc (1 - ε) * ‖v - Zk.starProjection v‖ ^ 2 ≤ (1 - ε) * ‖v - z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnative 2) hε
      _ ≤ dualLower v g := htrial
      _ ≤ _ := hweak
  · nlinarith [sq_nonneg ‖v - Zk.starProjection v‖, sq_nonneg ‖X.starProjection v‖]

/-- For one core field `v` and one tail field `y` at order `k ≥ K`, the tail
is physically orthogonal to `v` and to the native kernel. `ε ≤ σ` cannot be dropped. -/
theorem core_tail_floor (X ZK Zk : Submodule ℝ E) [X.HasOrthogonalProjection]
    [Zk.HasOrthogonalProjection] (hnest : ZK ≤ Zk) (hkernel : Zk ≤ Xᗮ) {α σ ε : ℝ}
    (hε : 0 ≤ ε) (hεσ : ε ≤ σ) (hασ : α + σ ≤ 1) {v z g y : E} (hz : z ∈ ZK) (hg : g ∈ X)
    (htrial : (1 - ε) * ‖v - z‖ ^ 2 ≤ dualLower v g) (hyk : y ∈ Zkᗮ) (hyv : inner ℝ v y = 0)
    (htail : (α + σ) * ‖y‖ ^ 2 ≤ ‖X.starProjection y‖ ^ 2) :
    α * ‖v - Zk.starProjection v + y‖ ^ 2 ≤
      ‖X.starProjection (v - Zk.starProjection v + y)‖ ^ 2 := by
  have horth : inner ℝ (v - Zk.starProjection v) y = 0 := by
    rw [inner_sub_left, hyv,
      Submodule.inner_right_of_mem_orthogonal (Zk.starProjection_apply_mem v) hyk, sub_zero]
  have h := diagonal_floor_transfer X horth (a := 1 - ε) (b := α + σ) (by linarith) hασ
    (core_floor_of_trials X ZK Zk hnest hkernel hz hg htrial) htail
  exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans h

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
