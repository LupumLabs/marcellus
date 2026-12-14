import Navier.Analysis.PeakHeight

/-!
# Attainment from a trial gap

At the least upper form bound, a rank-one correction makes the shifted
operator coercive. Solving once for the correction vector yields a top
eigenvector, even when the operator is neither compact nor positive.
-/

namespace Navier.Analysis

open ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The optimal form bound exists without assuming a maximizing vector. -/
private theorem least_form_bound (M : E →L[ℝ] E) {u : E} (unit : ‖u‖ = 1) :
    ∃ μ : ℝ, ⟪u, M u⟫_ℝ ≤ μ ∧
      (∀ x : E, ⟪x, M x⟫_ℝ ≤ μ * ‖x‖ ^ 2) ∧
      ∀ b : ℝ, (∀ x : E, ⟪x, M x⟫_ℝ ≤ b * ‖x‖ ^ 2) → μ ≤ b := by
  let S := {b : ℝ | ∀ x : E, ⟪x, M x⟫_ℝ ≤ b * ‖x‖ ^ 2}
  have ne : S.Nonempty := by
    refine ⟨‖M‖, fun x => ?_⟩
    rw [real_inner_comm, sq, ← mul_assoc]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (M.le_opNorm x) (norm_nonneg _))
  have lower : ⟪u, M u⟫_ℝ ∈ lowerBounds S := by
    intro b hb
    simpa only [unit, one_pow, mul_one] using hb u
  have glb := isGLB_csInf ne ⟨_, lower⟩
  refine ⟨sInf S, glb.2 lower, fun x => ?_, fun _ hb => glb.1 hb⟩
  by_cases hx : x = 0
  · simp [hx]
  have pos := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact (div_le_iff₀ pos).mp (glb.2 fun _ hb => (div_le_iff₀ pos).mpr (hb x))

/-- Cauchy-Schwarz for the form of A, with one argument solving A y = r. -/
private theorem solve_form_bound {A : E →L[ℝ] E} {r y : E}
    (sym : A.toLinearMap.IsSymmetric) (nonneg : ∀ x : E, 0 ≤ ⟪x, A x⟫_ℝ)
    (solve : A y = r) (pos : 0 < ⟪y, r⟫_ℝ) (x : E) :
    ⟪x, r⟫_ℝ ^ 2 ≤ ⟪y, r⟫_ℝ * ⟪x, A x⟫_ℝ := by
  have cross : ⟪y, A x⟫_ℝ = ⟪x, r⟫_ℝ := by
    rw [show ⟪y, A x⟫_ℝ = ⟪A y, x⟫_ℝ from (sym y x).symm, solve, real_inner_comm]
  have h := nonneg (⟪y, r⟫_ℝ • x - ⟪x, r⟫_ℝ • y)
  simp only [map_sub, map_smul, solve, inner_sub_left, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, cross] at h
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [h]

/-- A unit trial strictly above a hyperplane cap guarantees that the least
upper form bound of a bounded symmetric operator is an eigenvalue. -/
theorem trial_gap_attainment [CompleteSpace E] {M : E →L[ℝ] E} {u w : E} {c : ℝ}
    (sym : M.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪w, x⟫_ℝ = 0 → ⟪x, M x⟫_ℝ ≤ c * ‖x‖ ^ 2)
    (unit : ‖u‖ = 1) (above : c < ⟪u, M u⟫_ℝ) :
    ∃ (μ : ℝ) (v : E), ‖v‖ = 1 ∧ M v = μ • v ∧ ⟪u, M u⟫_ℝ ≤ μ ∧
      ∀ x : E, ⟪x, M x⟫_ℝ ≤ μ * ‖x‖ ^ 2 := by
  obtain ⟨μ, high, upper, least⟩ := least_form_bound M unit
  let r := M u - c • u
  let d := ⟪u, r⟫_ℝ
  have hd : 0 < d := by
    simp only [d, r, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      unit, one_pow, mul_one, sub_pos, above]
  have gap := sub_pos.mpr (above.trans_le high)
  let A := d • (μ • ContinuousLinearMap.id ℝ E - M) + InnerProductSpace.rankOne ℝ r r
  have form (x : E) : ⟪x, A x⟫_ℝ =
      d * (μ * ‖x‖ ^ 2 - ⟪x, M x⟫_ℝ) + ⟪x, r⟫_ℝ ^ 2 := by
    change ⟪x, d • (μ • x - M x) + ⟪r, x⟫_ℝ • r⟫_ℝ = _
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_comm x r, sq ⟪x, r⟫_ℝ]
  have floor (x : E) : d * (μ - c) * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ := by
    rw [form]
    have h : (⟪x, M x⟫_ℝ - c * ‖x‖ ^ 2) * d ≤ ⟪x, r⟫_ℝ ^ 2 :=
      trial_height_rank_one sym cap hd x
    linarith only [h]
  have co : IsCoercive ((innerSL ℝ).comp A) := by
    refine ⟨d * (μ - c), mul_pos hd gap, fun x => ?_⟩
    change _ ≤ ⟪A x, x⟫_ℝ
    rw [real_inner_comm, mul_assoc, ← sq]
    exact floor x
  let y := co.continuousLinearEquivOfBilin.symm r
  have solve : A y = r :=
    (co.unique_continuousLinearEquivOfBilin (v := y) (f := A y) (fun _ => rfl)).trans
      (co.continuousLinearEquivOfBilin.apply_symm_apply r)
  have ny : y ≠ 0 := by
    intro h
    have zr : r = 0 := solve.symm.trans (by rw [h, map_zero])
    exact hd.ne' (show ⟪u, r⟫_ℝ = 0 by rw [zr, inner_zero_right])
  have pos : 0 < ⟪y, r⟫_ℝ := by
    rw [← solve]
    exact (mul_pos (mul_pos hd gap) (sq_pos_of_pos (norm_pos_iff.mpr ny))).trans_le (floor y)
  -- Any slack here would lower μ by (1 - ⟪y, r⟫) * (μ - c).
  have sat : ⟪y, r⟫_ℝ = 1 := by
    apply le_antisymm
    · have h := form y
      rw [solve] at h
      apply (mul_le_mul_iff_right₀ pos).mp
      linarith only [h, mul_nonneg hd.le (sub_nonneg.mpr (upper y))]
    by_contra! lt
    have symA : A.toLinearMap.IsSymmetric :=
      (LinearMap.IsSymmetric.smul (c := d) rfl
        ((LinearMap.IsSymmetric.smul (c := μ) rfl .id).sub sym)).add
        (InnerProductSpace.isSymmetric_rankOne_self r)
    have nonneg (x : E) : 0 ≤ ⟪x, A x⟫_ℝ :=
      (mul_nonneg (mul_pos hd gap).le (sq_nonneg _)).trans (floor x)
    apply (sub_lt_self μ (mul_pos (sub_pos.mpr lt) gap)).not_ge
    apply least
    intro x
    have cs := solve_form_bound symA nonneg solve pos x
    have h := mul_le_mul_of_nonneg_left (floor x) (sub_pos.mpr lt).le
    apply (mul_le_mul_iff_right₀ hd).mp
    linarith only [cs, h, form x]
  change d • (μ • y - M y) + ⟪r, y⟫_ℝ • r = r at solve
  rw [real_inner_comm y r, sat, one_smul, add_eq_right, smul_eq_zero] at solve
  have eig := (sub_eq_zero.mp (solve.resolve_left hd.ne')).symm
  refine ⟨μ, ‖y‖⁻¹ • y, ?_, ?_, high, upper⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ny)]
  rw [map_smul, eig, smul_comm]

end
end Navier.Analysis

/-- info: 'Navier.Analysis.trial_gap_attainment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_gap_attainment
