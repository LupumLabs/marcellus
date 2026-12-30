import Max.Hypotheses.PolyMax.Challenge.DipoleGap.Projector

/-! # The same two labels dominate throughout the interval -/

namespace Max.Hypotheses.PolyMax.Challenge.DipoleGap

open Electrostatics Record
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {M t : ℝ} {x : Space} {i j : Fin 6} {p : Fin 6 → Space}

private theorem live (h : Profile M p signs x t) (i : Fin 6) :
    0 < mass p signs x i := by
  rw [mass,signs_abs]
  exact div_pos one_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (h.root.1.1 i))) _)

private theorem spread (h : Profile M p signs x t) (hm : 4 ≤ M)
    (hi : i ∈ pair) (hj : j ∈ pair) : ‖axis p x i-axis p x j‖ ≤ 1/M := by
  have pos : 0 < M := by linarith
  have ht := h.radius_pos
  rw [axis,axis,h.radii i hi,h.radii j hj,← smul_sub,sub_sub_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht,inv_mul_le_iff₀ ht]
  field_simp
  nlinarith only [h.inner_small j hj i hi]

private theorem small (h : Profile M p signs x t) (hm : 4 ≤ M)
    (hj : j ∈ pair) (hi : i ∉ pair) : 16*M*mass p signs x i ≤ mass p signs x j := by
  have pos : 0 < M := by linarith
  have le : 16*M ≤ M^3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by nlinarith) pos.le
  exact (mul_le_mul_of_nonneg_right le (live h i).le).trans (h.outer_far j hj i hi).2.2

private theorem weak (h : Profile M p signs x t) (hm : 4 ≤ M) (hj : j ∈ pair) :
    ‖jacobian p signs x‖ < 12/M * mass p signs x j := by
  have pos : 0 < M := by linarith
  let m := mass p signs x
  let d (i) := ‖axis p x i-axis p x 0‖
  have first : M * (m 1 * d 1) ≤ m j := by
    have le : M * d 1 ≤ 1 := by
      rw [mul_comm,← le_div_iff₀ pos]
      exact spread h hm (by decide) (by decide)
    rw [mul_left_comm]
    exact (mul_le_of_le_one_right (live h 1).le le).trans ((h.peaks j).mpr hj 1)
  have outside (i) (hi : i ∉ pair) : M * (m i * d i) ≤ m j / 8 := by
    have le : d i ≤ 2 := (norm_sub_le _ _).trans (by
      rw [unit h.root.1.1,unit h.root.1.1]; norm_num)
    have cut : 16*M*m i ≤ m j := small h hm hj hi
    have mp : 0 < m i := live h i
    nlinarith only [cut,mul_le_mul_of_nonneg_left le (mul_pos pos mp).le]
  refine (jacobian_spread h.root 0).trans_lt ?_
  rw [div_mul_eq_mul_div,lt_div_iff₀ pos]
  change 6 * (∑ i, m i * d i) * M < 12 * m j
  have zero : d 0 = 0 := by simp [d]
  have positive : 0 < m j := live h j
  rw [Fin.sum_univ_six,zero,mul_zero,zero_add]
  nlinarith only [positive,first,outside 2 (by decide),outside 3 (by decide),
    outside 4 (by decide),outside 5 (by decide)]

private theorem aligned (h : Profile M p signs x t) (hm : 4 ≤ M)
    (hi : i ∈ pair) (hj : j ∈ pair) :
    (1-12/M)*‖x-p j‖ < |⟪axis p x i,x-p j⟫| := by
  have e := (abs_real_inner_le_norm (axis p x i-axis p x j) (x-p j)).trans
    (mul_le_mul_of_nonneg_right (spread h hm hi hj) (norm_nonneg _))
  rw [inner_sub_left,axis_self (h.root.1.1 j)] at e
  have lo := (abs_le.mp e).1
  have pos : 0 < M := by linarith
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr (h.root.1.1 j))
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  field_simp at lo ⊢
  linarith

private theorem link (h : Profile M p signs x t) (hm : 4 ≤ M)
    (hi : i ∈ pair) (hj : j ∈ pair) (both : ∀ k, k ≠ i → k ≠ j → k ∉ pair) :
    Link (12/M) p signs x i j := by
  have pos : 0 < M := by linarith
  refine ⟨(mul_lt_of_lt_one_left (live h i) (by simp [pos])).trans_le ((h.peaks j).mpr hj i),
    aligned h hm hi hj,fun k a b => ?_,weak h hm hi⟩
  rw [div_mul_eq_mul_div,lt_div_iff₀ pos]
  norm_num
  nlinarith only [small h hm hi (both k a b),live h i]

theorem Profile.dominant (h : Profile M p signs x t) (hm : 4 ≤ M) :
    Pair (12/M) p signs x 0 1 := by
  refine ⟨by norm_num [signs],link h hm (by decide) (by decide) ?_,
    link h hm (by decide) (by decide) ?_⟩
  · exact fun _ a b e => (pair_iff.mp e).elim a b
  · exact fun _ a b e => (pair_iff.mp e).elim b a

theorem Profile.not_transverse (h : Profile M p signs x t) (hm : 12288 ≤ M) :
    ¬ Record.Transverse p signs x := by
  apply (h.dominant (by linarith)).not_transverse h.root.1.1
  rw [div_le_div_iff₀ (by linarith : 0 < M) (by norm_num)]
  linarith

end
end Max.Hypotheses.PolyMax.Challenge.DipoleGap
