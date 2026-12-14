import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Defect

/-! The sharp cost of replacing an independently cropped hanging trace with one coherent coarse
polynomial. The degree budget on the replacement determines the attained minimum. Both costs
use the squared coarse trace norm plus the physical squared fine trace norm. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair

open Polynomial
noncomputable section

/-- `t` is the change to the common coarse polynomial, measured relative to its coherent crop.
The fine correction is `R t - d` with both traces oriented in the positive coordinate direction. -/
def repairCost (n : ℕ) (α : ℝ) (t : ℝ[X]) : ℝ :=
  coarsePair t t + finePair (restrict t - defect n α) (restrict t - defect n α)

/-- Measured correction from the three independently cropped traces of `p` to one intact
polynomial `s` and its actual two restrictions. -/
def croppedRepairCost (n : ℕ) (p s : ℝ[X]) : ℝ :=
  coarsePair (s - crop n p) (s - crop n p) +
    finePair (restrict s - cropFine n (restrict p)) (restrict s - cropFine n (restrict p))

theorem croppedRepairCost_eq (n : ℕ) {p : ℝ[X]} (hp : p ∈ degreeLE ℝ n) (s : ℝ[X]) :
    croppedRepairCost n p s = repairCost n (topCoefficient n p) (s - crop n p) := by
  have hf : restrict s - cropFine n (restrict p) = restrict (s - crop n p) - defect n (topCoefficient n p) := by
    rw [← crop_jump n hp, map_sub]
    abel
  rw [croppedRepairCost, repairCost, hf]

/-- Half of the degree-`n` coarse adjoint of the defect. -/
def optimalChange (n : ℕ) (α : ℝ) : ℝ[X] := (α * (1 - scale n^2) / 2) • mode n

private theorem repairCost_expand (n : ℕ) (α : ℝ) (t : ℝ[X]) :
    repairCost n α t = 2 * coarsePair t t - 2 * finePair (defect n α) (restrict t) +
      (1 - scale n ^ 2) * topMass n α := by
  simp only [repairCost, map_sub, LinearMap.sub_apply, restrict_isometry, defect_mass,
    finePair_comm (restrict t) (defect n α)]
  ring

/-- With top mode excluded, zero coarse change is optimal. The remainder is twice the actual
coarse change energy. The formula applies to the zero polynomial also at `n = 0`. -/
theorem lower_degree_cost (n : ℕ) (α : ℝ) {t : ℝ[X]} (ht : t ∈ degreeLT ℝ n) :
    repairCost n α t = (1 - scale n^2) * topMass n α + 2 * coarsePair t t := by
  rw [repairCost_expand, defect_orthogonal n α ht]
  ring

/-- The full degree budget adds a single top direction. Completing the square on every
admissible coarse trial gives the attained cost `(1 - 16⁻ⁿ)e/2`. -/
theorem full_degree_cost (n : ℕ) (α : ℝ) {t : ℝ[X]} (ht : t ∈ degreeLE ℝ n) :
    repairCost n α t = (1 - scale n^4) * topMass n α / 2 +
      2 * coarsePair (t - optimalChange n α) (t - optimalChange n α) := by
  rw [repairCost_expand, defect_pair_restrict n α ht]
  simp only [optimalChange, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, coarsePair_comm t (mode n), mode_mass, topMass]
  ring

/-- Sharp minimum over a common polynomial of degree strictly below `n`. -/
theorem lower_degree_minimum (n : ℕ) (α : ℝ) :
    IsLeast (repairCost n α '' (degreeLT ℝ n : Set ℝ[X])) ((1 - scale n^2) * topMass n α) := by
  constructor
  · refine ⟨0, (degreeLT ℝ n).zero_mem, ?_⟩
    rw [lower_degree_cost n α (degreeLT ℝ n).zero_mem]
    simp
  · rintro x ⟨t, ht, rfl⟩
    rw [lower_degree_cost n α ht]
    linarith [coarsePair_self_nonneg t]

/-- Sharp minimum when the common polynomial may use degree `n`, attained by `optimalChange`. -/
theorem full_degree_minimum (n : ℕ) (α : ℝ) :
    IsLeast (repairCost n α '' (degreeLE ℝ n : Set ℝ[X])) ((1 - scale n^4) * topMass n α / 2) := by
  constructor
  · have ht : optimalChange n α ∈ degreeLE ℝ n := (degreeLE ℝ n).smul_mem _ (mode_degreeLE n)
    refine ⟨optimalChange n α, ht, ?_⟩
    rw [full_degree_cost n α ht]
    simp
  · rintro x ⟨t, ht, rfl⟩
    rw [full_degree_cost n α ht]
    linarith [coarsePair_self_nonneg (t - optimalChange n α)]

/-- Zero is the unique optimizing change when the top coarse mode is excluded. -/
theorem lower_degree_attained_iff (n : ℕ) (α : ℝ) {t : ℝ[X]} (ht : t ∈ degreeLT ℝ n) :
    repairCost n α t = (1 - scale n^2) * topMass n α ↔ t = 0 := by
  rw [lower_degree_cost n α ht]
  constructor
  · intro h
    by_contra hn
    have hp := DyadicProjection.pairing_self_pos (a := 0) (b := 1) (by norm_num) hn
    change 0 < coarsePair t t at hp
    linarith
  · rintro rfl
    simp

/-- Equality forces the displayed optimizing coarse change in the full degree budget. -/
theorem full_degree_attained_iff (n : ℕ) (α : ℝ) {t : ℝ[X]} (ht : t ∈ degreeLE ℝ n) :
    repairCost n α t = (1 - scale n^4) * topMass n α / 2 ↔ t = optimalChange n α := by
  rw [full_degree_cost n α ht]
  constructor
  · intro h
    by_contra hn
    have hp := DyadicProjection.pairing_self_pos (a := 0) (b := 1) (by norm_num) (sub_ne_zero.mpr hn)
    change 0 < coarsePair (t - optimalChange n α) (t - optimalChange n α) at hp
    linarith
  · rintro rfl
    simp

/-- The optimal actual coherent traces retain all the lower content of the original coarse
polynomial. Only the higher degree budget adds the displayed top multiple. -/
theorem cropped_optimal_costs (n : ℕ) {p : ℝ[X]} (hp : p ∈ degreeLE ℝ n) :
    let α := topCoefficient n p
    croppedRepairCost n p (crop n p) = (1 - scale n^2) * topMass n α ∧
    croppedRepairCost n p (crop n p + optimalChange n α) = (1 - scale n^4) * topMass n α / 2 := by
  let α := topCoefficient n p
  have ht : optimalChange n α ∈ degreeLE ℝ n := (degreeLE ℝ n).smul_mem _ (mode_degreeLE n)
  dsimp only
  rw [croppedRepairCost_eq n hp, sub_self, croppedRepairCost_eq n hp, add_sub_cancel_left]
  exact ⟨(lower_degree_attained_iff n α (degreeLT ℝ n).zero_mem).mpr rfl,
    (full_degree_attained_iff n α ht).mpr rfl⟩

/-- Half the fine defect mass is strictly below the attainable full-degree cost for a nonzero
top component at positive degree. This lower bound would allow more than one coarse trace. -/
theorem half_defect_bound_strict {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≠ 0) :
    finePair (defect n α) (defect n α) / 2 < (1 - scale n^4) * topMass n α / 2 := by
  have hs : 0 < scale n := by unfold scale; positivity
  have hl : scale n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  have hsq : 0 < 1 - scale n^2 := by nlinarith [mul_pos (sub_pos.mpr hl) (by linarith : 0 < 1 + scale n)]
  have he : 0 < topMass n α := by unfold topMass; positivity
  rw [defect_mass, ← sub_pos, show (1 - scale n ^ 4) * topMass n α / 2 -
      (1 - scale n ^ 2) * topMass n α / 2 = scale n ^ 2 * (1 - scale n ^ 2) * topMass n α / 2 by ring]
  exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hs) hsq) he) (by norm_num)

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair
