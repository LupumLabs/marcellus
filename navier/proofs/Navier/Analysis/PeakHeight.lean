import Navier.Analysis.TrialSeparation
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A one-vector upper certificate for a separated peak

Once a codimension-one complement lies below c, a trial v with positive
shifted energy gives a rank-one upper bound on M - cI. The vector defining
the complement and the vector used for the residual may be different.
-/

namespace Navier.Analysis

open ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : E →L[ℝ] E} {u v w : E} {c L μ : ℝ}

/-- Subtract the multiple of v landing in the certified complement, then
complete the scalar square. No eigenvector is used. -/
theorem trial_height_rank_one (sym : M.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪u, x⟫_ℝ = 0 → ⟪x, M x⟫_ℝ ≤ c * ‖x‖ ^ 2)
    (pos : 0 < ⟪v, M v - c • v⟫_ℝ) (x : E) :
    (⟪x, M x⟫_ℝ - c * ‖x‖ ^ 2) * ⟪v, M v - c • v⟫_ℝ ≤ ⟪x, M v - c • v⟫_ℝ ^ 2 := by
  have ne : ⟪u, v⟫_ℝ ≠ 0 := by
    intro h
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at pos
    exact pos.not_ge (sub_nonpos.mpr (cap v h))
  let a := ⟪u, x⟫_ℝ / ⟪u, v⟫_ℝ
  have h := cap (x - a • v) (by
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ ne, sub_self])
  have cross : ⟪v, M x⟫_ℝ = ⟪x, M v⟫_ℝ :=
    (show ⟪M v, x⟫_ℝ = ⟪v, M x⟫_ℝ from sym v x).symm.trans (real_inner_comm _ _)
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  simp only [real_inner_smul_right, real_inner_smul_left, cross] at h
  have bound : ⟪x, M x⟫_ℝ - c * ‖x‖ ^ 2 ≤
      2 * a * ⟪x, M v - c • v⟫_ℝ - a ^ 2 * ⟪v, M v - c • v⟫_ℝ := by
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_right bound pos.le,
    sq_nonneg (⟪x, M v - c • v⟫_ℝ - a * ⟪v, M v - c • v⟫_ℝ)]

theorem trial_height_identity (M : E →L[ℝ] E) (v : E) (c L : ℝ) :
    (L - c) * (⟪v, M v⟫_ℝ - L * ‖v‖ ^ 2) + ‖M v - L • v‖ ^ 2 =
      ‖M v - c • v‖ ^ 2 - (L - c) * ⟪v, M v - c • v⟫_ℝ := by
  simp only [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (M v) v]
  ring

/-- The signed residual test bounds the whole form strictly below L,
even without compactness, attainment or normalization of either trial. -/
theorem trial_height_bound (sym : M.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪u, x⟫_ℝ = 0 → ⟪x, M x⟫_ℝ ≤ c * ‖x‖ ^ 2)
    (gap : c < L)
    (test : (L - c) * (⟪v, M v⟫_ℝ - L * ‖v‖ ^ 2) + ‖M v - L • v‖ ^ 2 < 0) :
    ∃ b < L, ∀ x : E, ⟪x, M x⟫_ℝ ≤ b * ‖x‖ ^ 2 := by
  rw [trial_height_identity, sub_neg] at test
  have pos := pos_of_mul_pos_right ((sq_nonneg _).trans_lt test) (sub_pos.mpr gap).le
  refine ⟨c + ‖M v - c • v‖ ^ 2 / ⟪v, M v - c • v⟫_ℝ, ?_, fun x => ?_⟩
  · exact add_lt_of_lt_sub_left ((div_lt_iff₀ pos).mpr test)
  rw [add_mul, ← sub_le_iff_le_add', div_mul_eq_mul_div]
  refine (le_div_iff₀ pos).mpr ((trial_height_rank_one sym cap pos x).trans ?_)
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x (M v - c • v)) 2
  rwa [sq_abs, mul_pow, mul_comm] at cs

theorem trial_height_lt (sym : M.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪u, x⟫_ℝ = 0 → ⟪x, M x⟫_ℝ ≤ c * ‖x‖ ^ 2)
    (gap : c < L)
    (test : (L - c) * (⟪v, M v⟫_ℝ - L * ‖v‖ ^ 2) + ‖M v - L • v‖ ^ 2 < 0)
    (hu : ‖w‖ = 1) (eig : M w = μ • w) : μ < L := by
  obtain ⟨b, low, bound⟩ := trial_height_bound sym cap gap test
  have le := bound w
  rw [eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, mul_one] at le
  exact le.trans_lt low

/-- When the strict bound is true, the shifted solve on any above-cap
input produces a passing vector. The solve need not be an eigenvector. -/
theorem trial_height_iff [CompleteSpace E] (sym : M.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪u, x⟫_ℝ = 0 → ⟪x, M x⟫_ℝ ≤ c * ‖x‖ ^ 2)
    (gap : c < L) (above : c * ‖w‖ ^ 2 < ⟪w, M w⟫_ℝ) :
    (∃ b < L, ∀ x : E, ⟪x, M x⟫_ℝ ≤ b * ‖x‖ ^ 2) ↔
      ∃ v : E, L • v - M v = w ∧
        (L - c) * (⟪v, M v⟫_ℝ - L * ‖v‖ ^ 2) + ‖M v - L • v‖ ^ 2 < 0 := by
  refine ⟨?_, fun ⟨_, _, test⟩ => trial_height_bound sym cap gap test⟩
  rintro ⟨b, lt, bound⟩
  let A := L • ContinuousLinearMap.id ℝ E - M
  have floor (x : E) : (L - b) * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ := by
    change _ ≤ ⟪x, L • x - M x⟫_ℝ
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith only [bound x]
  have co : IsCoercive ((innerSL ℝ).comp A) := by
    refine ⟨L - b, sub_pos.mpr lt, fun x => ?_⟩
    change _ ≤ ⟪A x, x⟫_ℝ
    rw [real_inner_comm, mul_assoc, ← sq]
    exact floor x
  let v := co.continuousLinearEquivOfBilin.symm w
  have solve : A v = w :=
    (co.unique_continuousLinearEquivOfBilin (v := v) (f := A v) (fun _ => rfl)).trans
      (co.continuousLinearEquivOfBilin.apply_symm_apply w)
  have cross : ⟪v, A w⟫_ℝ = ‖w‖ ^ 2 := by
    have eq : ⟪v, A w⟫_ℝ = ⟪A v, w⟫_ℝ := by
      simp only [A, sub_apply, smul_apply, id_apply, inner_sub_left, inner_sub_right,
        real_inner_smul_right, real_inner_smul_left, show ⟪M v, w⟫_ℝ = ⟪v, M w⟫_ℝ from sym v w]
    rw [eq, solve, real_inner_self_eq_norm_sq]
  have positive (x : E) : 0 ≤ ⟪x, A x⟫_ℝ :=
    (mul_nonneg (sub_pos.mpr lt).le (sq_nonneg _)).trans (floor x)
  have h := positive (w - (L - c) • v)
  simp only [map_sub, map_smul, solve, inner_sub_left, inner_sub_right, cross,
    real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have low : ⟪w, A w⟫_ℝ < (L - c) * ‖w‖ ^ 2 := by
    change ⟪w, L • w - M w⟫_ℝ < _
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith only [above]
  refine ⟨v, solve, ?_⟩
  change L • v - M v = w at solve
  have eq := congrArg (fun y : E => ⟪v, y⟫_ℝ) solve
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at eq
  rw [norm_sub_rev, solve, show ⟪v, M v⟫_ℝ - L * ‖v‖ ^ 2 = -⟪v, w⟫_ℝ by linarith only [eq]]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr gap).le
  linarith only [h, low]

/-- A rank-one projection at threshold one saturates the test at every
positive residual size. Any discount, including omission, falsely passes. -/
theorem trial_height_residual_sharp {ε a : ℝ} (pos : 0 < ε) (discount : a < 1) :
    ∃ (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (u v : EuclideanSpace ℝ (Fin 2)), P.toLinearMap.IsSymmetric ∧ ‖u‖ = 1 ∧ P u = u ∧
      (∀ x, ⟪u, x⟫_ℝ = 0 → ⟪x, P x⟫_ℝ ≤ 0) ∧ ‖P v - v‖ = ε ∧
      ⟪v, P v⟫_ℝ - ‖v‖ ^ 2 + ‖P v - v‖ ^ 2 = 0 ∧
      ⟪v, P v⟫_ℝ - ‖v‖ ^ 2 + a * ‖P v - v‖ ^ 2 < 0 := by
  let u := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let y := EuclideanSpace.single (1 : Fin 2) ε
  let P := InnerProductSpace.rankOne ℝ u u
  have unit : ‖u‖ = 1 := by simp [u]
  have norm : ‖y‖ = ε := by simp [y, Real.norm_of_nonneg pos.le]
  have orth : ⟪u, y⟫_ℝ = 0 := by simp [u, y, EuclideanSpace.inner_single_left]
  have fix : P u = u := by simp [P, unit]
  have top : P (u + y) = u := by rw [map_add, fix]; simp [P, orth]
  have res : ‖P (u + y) - (u + y)‖ = ε := by rw [top, sub_add_cancel_left, norm_neg, norm]
  refine ⟨P, u, u + y, InnerProductSpace.isSymmetric_rankOne_self u, unit, fix,
    fun x hx => by simp [P, hx], res, ?_, ?_⟩
  all_goals
    rw [res, top, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm u y, orth, norm]
    linarith only [mul_lt_mul_of_pos_right discount (sq_pos_of_pos pos)]

end
end Navier.Analysis

/-- info: 'Navier.Analysis.trial_height_rank_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_height_rank_one

/-- info: 'Navier.Analysis.trial_height_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_height_identity

/-- info: 'Navier.Analysis.trial_height_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_height_bound

/-- info: 'Navier.Analysis.trial_height_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_height_lt

/-- info: 'Navier.Analysis.trial_height_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_height_iff

/-- info: 'Navier.Analysis.trial_height_residual_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_height_residual_sharp
