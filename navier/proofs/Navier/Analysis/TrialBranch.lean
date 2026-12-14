import Navier.Analysis.PeakHeight
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Differentiating a separated, oriented top eigenvector

A fixed rank-one correction makes the shifted operator invertible. Its inverse
recovers the top line continuously once the top value is continuous. The scalar
difference quotient then differentiates the value, hence also the inverse.
-/

namespace Navier.Analysis

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem edge_sub_le {A B : E →L[ℝ] E} {u : E} {a b : ℝ}
    (unit : ‖u‖ = 1) (eig : A u = a • u)
    (top : ∀ x : E, ⟪x, B x⟫_ℝ ≤ b * ‖x‖ ^ 2) :
    a - b ≤ ‖A - B‖ := by
  have bound := (real_inner_le_norm u ((A - B) u)).trans
    (mul_le_mul_of_nonneg_left ((A - B).le_opNorm u) (norm_nonneg _))
  rw [sub_apply, inner_sub_right, eig, real_inner_smul_right,
    real_inner_self_eq_norm_sq, unit, one_pow, mul_one, mul_one, one_mul] at bound
  have upper := top u
  rw [unit, one_pow, mul_one] at upper
  exact (sub_le_sub_left upper a).trans bound

variable [CompleteSpace E]

/-- On the leading line add back exactly the gap available off that line. -/
private theorem corrected_isUnit {A : E →L[ℝ] E} {w u : E} {a c : ℝ}
    (sym : A.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪w, x⟫_ℝ = 0 → ⟪x, A x⟫_ℝ ≤ c * ‖x‖ ^ 2)
    (unit : ‖u‖ = 1) (eig : A u = a • u) (gap : c < a) :
    IsUnit (a • (1 : E →L[ℝ] E) - A + (a - c) • InnerProductSpace.rankOne ℝ u u) := by
  have pos := sub_pos.mpr gap
  have val : ⟪u, A u - c • u⟫_ℝ = a - c := by
    rw [eig, ← sub_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      unit, one_pow, mul_one]
  apply isUnit_of_forall_le_norm_inner_map _ (c := ⟨a - c, pos.le⟩) pos
  intro x
  have rank := trial_height_rank_one sym cap (pos.trans_eq val.symm) x
  rw [val, eig, ← sub_smul, real_inner_smul_right, real_inner_comm u x] at rank
  rw [Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  change ‖x‖ ^ 2 * (a - c) ≤ ⟪a • x - A x + (a - c) • (⟪u, x⟫_ℝ • u), x⟫_ℝ
  rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm x (A x)]
  apply le_of_mul_le_mul_right _ pos
  linarith only [rank]

variable {M : ℝ → E →L[ℝ] E} {v : ℝ → E} {μ : ℝ → ℝ} {w : E} {c t : ℝ}

/-- A fixed orientation and a trial complement cap suffice for differentiability.
No continuity of the selected eigenpair is assumed. -/
theorem trial_branch_differentiable (op : DifferentiableAt ℝ M t)
    (h : ∀ᶠ s in 𝓝 t, (M s).toLinearMap.IsSymmetric ∧
      (∀ x : E, ⟪w, x⟫_ℝ = 0 → ⟪x, M s x⟫_ℝ ≤ c * ‖x‖ ^ 2) ∧
      ‖v s‖ = 1 ∧ M s (v s) = μ s • v s ∧ c < μ s ∧ 0 < ⟪w, v s⟫_ℝ ∧
      ∀ x : E, ⟪x, M s x⟫_ℝ ≤ μ s * ‖x‖ ^ 2) :
    DifferentiableAt ℝ v t := by
  obtain ⟨sym, cap, unit, eig, gap, sign, top⟩ := h.self_of_nhds
  have cont : ContinuousAt μ t := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp op.continuousAt)
    filter_upwards [h] with s hs
    obtain ⟨_, _, hu, he, _, _, ht⟩ := hs
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨edge_sub_le hu he top, (edge_sub_le unit eig ht).trans_eq (norm_sub_rev _ _)⟩
  let δ := μ t - c
  let T := fun s => μ s • (1 : E →L[ℝ] E) - M s +
    δ • InnerProductSpace.rankOne ℝ (v t) (v t)
  let y := fun s => Ring.inverse (T s) (δ • v t)
  have inv : IsUnit (T t) := corrected_isUnit sym cap unit eig gap
  have ct : ContinuousAt T t :=
    ((cont.smul continuousAt_const).sub op.continuousAt).add continuousAt_const
  have cy : ContinuousAt y t :=
    (((differentiableAt_inverse (𝕜 := ℝ) inv).continuousAt.comp ct).clm_apply continuousAt_const)
  have line : ∀ᶠ s in 𝓝 t, v s = ⟪v t, v s⟫_ℝ • y s := by
    filter_upwards [h, ct.tendsto.eventually (Units.isOpen.eventually_mem inv)] with s hs hi
    have act : T s (v s) = ⟪v t, v s⟫_ℝ • (δ • v t) := by
      change μ s • v s - M s (v s) + δ • (⟪v t, v s⟫_ℝ • v t) = _
      rw [hs.2.2.2.1, sub_self, zero_add, smul_comm]
    calc
      v s = (Ring.inverse (T s) * T s) (v s) := by rw [Ring.inverse_mul_cancel _ hi]; rfl
      _ = Ring.inverse (T s) (T s (v s)) := rfl
      _ = _ := by rw [act, map_smul]
  have base : y t = v t := by
    simpa [unit] using line.self_of_nhds.symm
  have orient : ∀ᶠ s in 𝓝 t, 0 < ⟪v t, v s⟫_ℝ := by
    have good : ∀ᶠ s in 𝓝 t, 0 < ⟪w, y s⟫_ℝ :=
      continuousAt_const.eventually_lt (continuousAt_const.inner cy) (by rwa [base])
    filter_upwards [h, line, good] with s hs he hg
    have pos := hs.2.2.2.2.2.1
    rw [he, real_inner_smul_right] at pos
    exact pos_of_mul_pos_left pos hg.le
  -- Pair the two eigenvalue equations before taking the scalar quotient.
  have dm : DifferentiableAt ℝ μ t := by
    have d := op.hasDerivAt.clm_apply (hasDerivAt_const t (v t))
    have lim := d.tendsto_slope.inner (𝕜 := ℝ) (cy.tendsto.mono_left nhdsWithin_le_nhds)
    apply HasDerivAt.differentiableAt
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine lim.congr' ?_
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, line.filter_mono nhdsWithin_le_nhds,
      orient.filter_mono nhdsWithin_le_nhds] with s hs he hp
    have diff : ⟪M s (v t) - M t (v t), y s⟫_ℝ = μ s - μ t := by
      apply mul_left_cancel₀ hp.ne'
      rw [← real_inner_smul_right, ← he, inner_sub_left,
        show ⟪M s (v t), v s⟫_ℝ = ⟪v t, M s (v s)⟫_ℝ from hs.1 _ _,
        hs.2.2.2.1, eig, real_inner_smul_right, real_inner_smul_left]
      ring
    rw [slope_def_module, slope_def_module, real_inner_smul_left, diff, smul_eq_mul]
  have dt : DifferentiableAt ℝ T t :=
    ((dm.smul (differentiableAt_const _)).sub op).add (differentiableAt_const _)
  have dy : DifferentiableAt ℝ y t := (dt.inverse inv).clm_apply (differentiableAt_const _)
  have ne : y t ≠ 0 := norm_ne_zero_iff.mp (by rw [base, unit]; exact one_ne_zero)
  refine (((dy.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul dy).congr_of_eventuallyEq ?_
  filter_upwards [h, line, orient] with s hs he hp
  have hu := hs.2.2.1
  rw [he, norm_smul, Real.norm_of_nonneg hp.le] at hu
  exact he.trans (congrArg (fun a : ℝ => a • y s) (eq_inv_of_mul_eq_one_left hu))

end
end Navier.Analysis

/-- info: 'Navier.Analysis.trial_branch_differentiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_branch_differentiable
