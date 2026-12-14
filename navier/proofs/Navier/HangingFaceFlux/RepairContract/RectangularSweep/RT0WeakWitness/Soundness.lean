import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness.Energy

/-! The submitted weak witness bounds the weak affine optimum from below. -/

open InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness

open FiniteComparison (dualLower minimumError)
open OldOptimum (Faces)
open Reflection (V)
open RT0BudgetGeometry (faceField)
open RT0Schedule (PatchData)
open RT0Weak (WeakFeasible weakKernel)

noncomputable section

/-- For every nodal array, the clipped score is at most the squared distance from the target
`q` to the weak affine space through `a`. -/
theorem witness_lower_bound (a q : Broken V) (c : Fin 7 → Fin 5 → ℝ) :
    max 0 (dualLower (q - a) (witnessField c)) ≤ minimumError weakKernel a q ^ 2 :=
  max_le (sq_nonneg _)
    (FiniteComparison.dualLower_le_minimumError_sq weakKernel (witnessField_mem_orthogonal c))

/-- A weak-feasible anchor `a` for data `d` makes the weak-feasible fields exactly its weak
kernel translates. -/
theorem weak_affine_of_feasible {d : PatchData} {a : Broken V} (ha : WeakFeasible d a)
    (v : Broken V) : WeakFeasible d v ↔ v - a ∈ weakKernel := by
  rw [RT0Weak.weakKernel_iff]
  unfold WeakFeasible at ha ⊢
  simp only [inner_sub_right, ha, sub_eq_zero]

/-- If `‖q − a‖² ≤ f² · max(0, score)` for a weak-feasible `a` and `f ≥ 0`, then `a` is within
factor `f` of the weak optimum and of every weak-feasible field for the same data. -/
theorem witness_relative_budget {d : PatchData} {a q : Broken V} (ha : WeakFeasible d a)
    (c : Fin 7 → Fin 5 → ℝ) {f : ℝ} (hf : 0 ≤ f)
    (score : ‖q - a‖ ^ 2 ≤ f ^ 2 * max 0 (dualLower (q - a) (witnessField c))) :
    ‖q - a‖ ≤ f * minimumError weakKernel a q ∧ ∀ v, WeakFeasible d v → ‖q - a‖ ≤ f * ‖q - v‖ := by
  have bound : ‖q - a‖ ≤ f * minimumError weakKernel a q := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hf (norm_nonneg _))).mp
    rw [mul_pow]
    exact score.trans (mul_le_mul_of_nonneg_left (witness_lower_bound a q c) (sq_nonneg _))
  refine ⟨bound, fun v hv => bound.trans (mul_le_mul_of_nonneg_left ?_ hf)⟩
  exact FiniteComparison.minimumError_le weakKernel ((weak_affine_of_feasible ha v).mp hv)

/-- The integer comparison `15 · 256² · M ≤ factor² · max(0, 5L − E)`, with `M` the squared
mismatch numerator over `12 D²` and `5L − E` taken on the face words of `q − a` and on the
nodal words, proves the relative budget with factor `factor / 256`. -/
theorem witness_relative_budget_words {d : PatchData} {a q : Broken V} (ha : WeakFeasible d a)
    {D : ℝ} (hD : D ≠ 0) (W E S N : Cell → ℤ) (n : Fin 7 → Fin 5 → ℤ) (M : ℤ) (factor : ℕ)
    (difference : q - a = faceField fun i => ⟨W i / D, E i / D, S i / D, N i / D⟩)
    (mismatch : ‖q - a‖ ^ 2 = (M : ℝ) / (12 * D ^ 2))
    (pass : 15 * 256 ^ 2 * M ≤ (factor : ℤ) ^ 2 * max 0 (scoreForm W E S N n)) :
    ‖q - a‖ ≤ (factor / 256 : ℝ) * minimumError weakKernel a q ∧
      ∀ v, WeakFeasible d v → ‖q - a‖ ≤ (factor / 256 : ℝ) * ‖q - v‖ := by
  refine witness_relative_budget ha (fun i j => n i j / D) (by positivity) ?_
  have hD2 : 0 < D ^ 2 := by positivity
  have hpass :
      (15 * 256 ^ 2 * M : ℝ) ≤ (factor : ℝ) ^ 2 * max 0 ((scoreForm W E S N n : ℤ) : ℝ) := by
    exact_mod_cast pass
  rw [mismatch, difference, witness_dual_words]
  have hclip : max 0 (((scoreForm W E S N n : ℤ) : ℝ) / (180 * D ^ 2)) =
      max 0 ((scoreForm W E S N n : ℤ) : ℝ) / (180 * D ^ 2) := by
    simpa only [zero_div] using
      max_div_div_right (by positivity : (0:ℝ) ≤ 180 * D ^ 2) 0 ((scoreForm W E S N n : ℤ) : ℝ)
  rw [hclip, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hpass, hD2]

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness
