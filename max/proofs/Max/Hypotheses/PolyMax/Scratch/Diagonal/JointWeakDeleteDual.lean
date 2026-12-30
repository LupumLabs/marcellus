import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSlab

/-! # One dual normal for all physical transfers

If a requested gain estimate fails, the inverse derivative gives
a single output normal that detects large inverse images. Choose
it at the original observation before the receiver and all donors.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDual

open Electrostatics Conditioned Resolution.SplitScale NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

def Detects (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (K : ℕ) (e : Space) :=
  ∀ y, 2^K * |⟪fderiv ℝ (field p q) x y,e⟫| ≤ slope p q x * ‖y‖

theorem normal (root : Nondegenerate p q x) (low : ¬ Gain p q x K) :
    ∃ e : Space, ‖e‖ = 1 ∧ Detects p q x K e := by
  unfold Gain at low
  push Not at low
  obtain ⟨v,weak⟩ := low
  let J := fderiv ℝ (field p q) x
  let A := ContinuousLinearEquiv.ofBijective J
    (LinearMap.ker_eq_bot.mpr root.2.1) (LinearMap.range_eq_top.mpr root.2.2)
  let B := (ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap) v
  have pair (y : Space) : ⟪J y,B⟫ = ⟪y,v⟫ :=
    (ContinuousLinearMap.adjoint_inner_right _ _ _).trans
      (congrArg (fun z : Space => ⟪z,v⟫) (A.symm_apply_apply y))
  have vn : v ≠ 0 := by intro eq; simp [eq] at weak
  have vp := norm_pos_iff.mpr vn
  have jp : 0 < ‖J v‖ :=
    norm_pos_iff.mpr fun h => vn (root.2.1 (h.trans (map_zero J).symm))
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  have large : 2^K * ‖v‖ < slope p q x * ‖B‖ := by
    apply lt_of_mul_lt_mul_right _ jp.le
    have h := abs_real_inner_le_norm (J v) B
    rw [pair,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
    change 2^K * ‖J v‖ < _ at weak
    linarith only [mul_lt_mul_of_pos_right weak vp,mul_le_mul_of_nonneg_left h sn]
  have bp : 0 < ‖B‖ := pos_of_mul_pos_right ((by positivity : 0 < (2:ℝ)^K * ‖v‖).trans large) sn
  refine ⟨NormedSpace.normalize B,norm_normalize (norm_pos_iff.mp bp),?_⟩
  intro y
  change 2^K * |⟪J y,NormedSpace.normalize B⟫| ≤ _
  rw [NormedSpace.normalize,real_inner_smul_right,pair,abs_mul,abs_of_pos (inv_pos.mpr bp),
    mul_left_comm,inv_mul_le_iff₀ bp]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y v) (by positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_right large.le (norm_nonneg y)])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDual
