import Max.BackwardEuler.BackwardEulerMomentAnchors
import Max.BackwardEuler.BackwardEulerSimplexRounding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull

/-! # Geometric completeness of the fitted facet inequalities -/

namespace Max.BackwardEulerMomentAnchors

open Set Metric
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The fitted columns in the original moment coordinates. -/
def Certificate.fittedColumn {m n : ℕ} (c : Certificate n m) (k : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => (c.fitted i.succ k : ℝ)

private def gradient {m n : ℕ} (c : Certificate n m) (j : Fin (m + 1)) : E m :=
  WithLp.toLp 2 fun i => (c.inverse j i.succ : ℝ)

private def barycentric {m n : ℕ} (c : Certificate n m) (j : Fin (m + 1)) (z : E m) : ℝ :=
  c.inverse j 0 + ⟪gradient c j, z⟫_ℝ

private theorem barycentric_vertex {m n : ℕ} {c : Certificate n m}
    (first : ∀ k, c.fitted 0 k = 1) (inverse : c.fitted * c.inverse = 1)
    (j k : Fin (m + 1)) : barycentric c j (c.fittedColumn k) = if j = k then 1 else 0 := by
  have eq : (c.inverse * c.fitted) j k = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) j k :=
    congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ => M j k) (mul_eq_one_comm.mp inverse)
  have rhs : c.inverse j 0 + ∑ i : Fin m, c.inverse j i.succ * c.fitted i.succ k =
      if j = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, first, mul_one] using eq
  have cast : barycentric c j (c.fittedColumn k) =
      ((c.inverse j 0 + ∑ i : Fin m, c.inverse j i.succ * c.fitted i.succ k : ℚ) : ℝ) := by
    simp [barycentric, PiLp.inner_apply, gradient, Certificate.fittedColumn, mul_comm]
  rw [cast, rhs]
  split <;> norm_num

private theorem gradient_ne_zero {m n : ℕ} (hm : 0 < m) {c : Certificate n m}
    (first : ∀ k, c.fitted 0 k = 1) (inverse : c.fitted * c.inverse = 1) (j : Fin (m + 1)) :
    gradient c j ≠ 0 := by
  intro zero
  let k : Fin (m + 1) := if j = 0 then ⟨1, by omega⟩ else 0
  have distinct : j ≠ k := by
    by_cases eq : j = 0
    · subst j
      simp [k, Fin.ext_iff]
    · simp [k, eq]
  have same := barycentric_vertex first inverse j j
  have other := barycentric_vertex first inverse j k
  simp [barycentric, zero, distinct] at same other
  rw [other, Rat.cast_zero] at same
  exact zero_ne_one same

/-- A fitted hull ball certifies every signed squared facet inequality.
Full-dimensionality makes each inverse-row gradient nonzero. -/
theorem Certificate.facet_bounds_of_fitted_ball {m n : ℕ} (hm : 0 < m) {c : Certificate n m}
    (first : ∀ k, c.fitted 0 k = 1) (inverse : c.fitted * c.inverse = 1)
    {a : Fin m → ℚ} {r : ℚ} (hr : 0 < r)
    (ball : closedBall (WithLp.toLp 2 fun i => (a i : ℝ)) (r : ℝ) ⊆
      convexHull ℝ (range c.fittedColumn)) :
    (∀ j, 0 < c.fittedMass a j) ∧
      ∀ j, r ^ 2 * (∑ i : Fin m, c.inverse j i.succ ^ 2) ≤ (c.fittedMass a j) ^ 2 := by
  have facet (j : Fin (m + 1)) :
      (r : ℝ) * ‖gradient c j‖ ≤ (c.fittedMass a j : ℝ) := by
    let g := gradient c j
    let center : E m := WithLp.toLp 2 fun i => (a i : ℝ)
    let row : E m →ₗ[ℝ] ℝ := (innerSL ℝ g).toLinearMap
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hg : 0 < ‖g‖ := norm_pos_iff.mpr (gradient_ne_zero hm first inverse j)
    have nonneg : convexHull ℝ (range c.fittedColumn) ⊆
        {z | -(c.inverse j 0 : ℝ) ≤ row z} := by
      apply convexHull_min _ (convex_halfSpace_ge row.isLinear _)
      rintro _ ⟨k, rfl⟩
      have v := barycentric_vertex first inverse j k
      have bound : 0 ≤ barycentric c j (c.fittedColumn k) := by
        rw [v]
        split <;> positivity
      change -(c.inverse j 0 : ℝ) ≤ ⟪g, c.fittedColumn k⟫_ℝ
      change 0 ≤ (c.inverse j 0 : ℝ) + ⟪g, c.fittedColumn k⟫_ℝ at bound
      linarith only [bound]
    have normShift : ‖((r : ℝ) / ‖g‖) • g‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hrR hg), div_mul_cancel₀ _ hg.ne']
    have near : center - ((r : ℝ) / ‖g‖) • g ∈ closedBall center (r : ℝ) := by
      rw [mem_closedBall, dist_eq_norm, show center - _ - center = -(((r : ℝ) / ‖g‖) • g) by abel,
        norm_neg, normShift]
    have hit := nonneg (ball near)
    have centerValue : barycentric c j center = (c.fittedMass a j : ℝ) := by
      rw [barycentric, PiLp.inner_apply, Certificate.fittedMass, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]
      simp [targetVector, center, gradient, mul_comm]
    have step : row (center - ((r : ℝ) / ‖g‖) • g) = row center - r * ‖g‖ := by
      rw [map_sub, map_smul, smul_eq_mul]
      change row center - (r / ‖g‖) * ⟪g, g⟫_ℝ = _
      rw [real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, div_mul_cancel₀ _ hg.ne']
    change -(c.inverse j 0 : ℝ) ≤ row (center - ((r : ℝ) / ‖g‖) • g) at hit
    rw [step] at hit
    change (r : ℝ) * ‖g‖ ≤ _
    rw [← centerValue]
    change _ ≤ (c.inverse j 0 : ℝ) + row center
    linarith only [hit]
  have pos (j) : 0 < c.fittedMass a j := by
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    exact_mod_cast (mul_pos hrR (norm_pos_iff.mpr (gradient_ne_zero hm first inverse j))).trans_le (facet j)
  refine ⟨pos, fun j => ?_⟩
  have sq := pow_le_pow_left₀ (mul_nonneg (by exact_mod_cast hr.le) (norm_nonneg _)) (facet j) 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq] at sq
  simp only [gradient, PiLp.toLp_apply] at sq
  exact_mod_cast sq

/-- A true hull radius leaves room for a fitted radius after allowing the
column displacement. The replay's independent half-radius test spends its
own share of the same error budget. -/
theorem Certificate.facet_bounds_of_near_true_ball {m n : ℕ} (hm : 0 < m) {c : Certificate n m}
    (first : ∀ k, c.fitted 0 k = 1) (inverse : c.fitted * c.inverse = 1)
    {a : Fin m → ℚ} {r : ℚ} (hr : 0 < r) {η ε : ℝ} (hη : 0 < η)
    {trueColumn : Fin (m + 1) → E m}
    (ball : closedBall (WithLp.toLp 2 fun i => (a i : ℝ)) η ⊆ convexHull ℝ (range trueColumn))
    (near : ∀ k, ‖trueColumn k - c.fittedColumn k‖ ≤ ε) (reserve : (r : ℝ) + ε ≤ η) :
    (∀ j, 0 < c.fittedMass a j) ∧
      ∀ j, r ^ 2 * (∑ i : Fin m, c.inverse j i.succ ^ 2) ≤ (c.fittedMass a j) ^ 2 :=
  c.facet_bounds_of_fitted_ball hm first inverse hr <|
    (closedBall_subset_closedBall (le_sub_iff_add_le.mpr reserve)).trans
      (Max.LossRelative.closedBall_subset_of_near_finite_columns hη ball near)

end
end Max.BackwardEulerMomentAnchors
