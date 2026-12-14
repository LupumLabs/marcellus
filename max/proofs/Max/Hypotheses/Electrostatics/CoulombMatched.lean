import Max.Hypotheses.Electrostatics.CoulombShells

/-! # The matched comparison has a fully nondegenerate gap equilibrium -/

namespace Max.Hypotheses.Electrostatics.Symmetry.Shells.Layout

set_option autoImplicit false
noncomputable section

open AxialRegular Set

variable (L : Layout) {u z : ℝ}

theorem weakened_zero : L.weakened 0 = L.mass := by
  ext b
  simp [weakened, mass]

private theorem near_shell (hz : 0 < z) (h : z ≤ 2 * L.r 0) :
    16 * z < L.shell 0 z := by
  have hr := L.r_pos 0
  have hd : L.d = 100 * L.r 0 := by simp [r]; ring
  have hs : √(z ^ 2 + L.r 0 ^ 2) ≤ 3 * L.r 0 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [shell, lt_div_iff₀ (by positivity), hd]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3)
    (by positivity))
  nlinarith [show 0 < z * L.r 0 ^ 3 by positivity]

theorem matched_above {z : ℝ} (hz : z ∈ Ioo L.a 1)
    (he : Equilibrium (L.cloud.sites L.height) (L.cloud.charges L.mass L.mass)
      (z • L.cloud.e)) : 2 * L.r 0 < z := by
  by_contra! h
  have hp := L.a_pos.trans hz.1
  have hs : 16 * z < L.cloud.background.B z * z := by
    rw [L.background]
    have hn (i : Fin (L.n + 1)) (_ : i ∈ Finset.univ) : 0 ≤ L.shell i z := by
      have := L.pos
      unfold shell
      positivity
    have hl := Finset.single_le_sum hn (Finset.mem_univ (0 : Fin (L.n + 1)))
    simpa only [Fin.val_zero] using (L.near_shell hp h).trans_le hl
  have hi : 0 ≤ L.inside z := by
    have := L.pos
    unfold inside
    positivity
  have ho : outer 0 z ≤ 16 * z := by
    have hz' : z ≤ 1 / 2 := by linarith [L.r_le 0, L.small]
    have hs' : 1 / 2 ≤ 1 - z ^ 2 := by nlinarith
    simp only [outer, zero_div, add_zero]
    have hs1 : 0 < 1 - z ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) hs' 2) hp.le]
  have hm : L.equilibriumAt 0 z := by rwa [equilibriumAt, L.weakened_zero]
  have hf := hm.2
  rw [L.field_profileAt 0 hz, smul_eq_zero] at hf
  have hn : L.cloud.e ≠ 0 := norm_pos_iff.mp (by rw [L.cloud.unit]; norm_num)
  have heq := hf.resolve_right hn
  unfold profileAt at heq
  linarith

theorem upper_signature (hu : u < 1) (hz : z ∈ Ioo L.a 1) (h : 2 * L.r 0 < z) :
    0 < L.diagonal u z 0 ∧ 0 < L.diagonal u z 1 ∧ L.diagonal u z 2 < 0 := by
  have ha := L.a_pos
  have hd := L.pos
  have hp := ha.trans hz.1
  have hr (i : Fin (L.n + 1)) : 0 < L.radii i := L.r_pos i
  have hq (i : Fin (L.n + 1)) : 0 < L.strengths i := by
    unfold strengths
    have := L.r_pos i
    positivity
  have h2 (i : Fin (L.n + 1)) : 2 * L.radii i < z := by
    have hr' : L.radii i ≤ L.r 0 := by simpa [radii, r] using L.r_le i
    linarith
  have hx : 0 < Jx L.radii L.strengths z := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    have := hq i
    have hn : 0 < z ^ 2 - 2 * L.radii i ^ 2 := by nlinarith [h2 i, hr i]
    positivity
  have hy : 0 < Jy L.radii L.strengths z := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    have := hq i
    positivity
  have hz' : Jz L.radii L.strengths z < 0 := by
    apply Finset.sum_neg _ Finset.univ_nonempty
    intro i _
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hq i)
      (by nlinarith [h2 i, hr i])) (by positivity)
  have h₁ := sub_pos.mpr hz.1
  have h₂ := sub_pos.mpr hz.2
  have h₃ := sub_pos.mpr hu
  simp only [diagonal, entry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact ⟨by positivity, by positivity,
    add_neg hz' (mul_neg_of_neg_of_pos (by norm_num) (by positivity))⟩

theorem nondegenerate_matched (hz : z ∈ Ioo L.a 1)
    (he : Equilibrium (L.cloud.sites L.height) (L.cloud.charges L.mass L.mass)
      (z • L.cloud.e)) :
    Nondegenerate (L.cloud.sites L.height) (L.cloud.charges L.mass L.mass)
      (z • L.cloud.e) := by
  have hm : L.equilibriumAt 0 z := by rwa [equilibriumAt, L.weakened_zero]
  have h := L.upper_signature zero_lt_one hz (L.matched_above hz he)
  have hd := (L.nondegenerate_iff hz hm).mpr (by
    intro j
    fin_cases j
    · exact h.1.ne'
    · exact h.2.1.ne'
    · exact h.2.2.ne)
  rwa [L.weakened_zero] at hd

end
end Max.Hypotheses.Electrostatics.Symmetry.Shells.Layout
