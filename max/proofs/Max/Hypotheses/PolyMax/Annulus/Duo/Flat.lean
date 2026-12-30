import Max.Hypotheses.PolyMax.Annulus.Duo.Far

/-! # Opposite strong charges of nearly equal strength

The first strong charge exceeds the second by at most the factor 1 + 1/M^9
in absolute value, and the signs differ. The zero of the pair, if any, is
then far outside the sites. The weak balls are background balls without any
condition on that zero. An equilibrium outside them is far away, where the
total charge decides. There is none when it vanishes, and exactly one
otherwise, found from the strong label whose sign the total charge has.
-/

namespace Max.Hypotheses.PolyMax.Annulus

open Electrostatics Finset Metric Conditioned.WeakSite Sheet

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b i : Fin n} {M : ℝ} {x : Space}

namespace Duo

namespace Wide

variable (h : Wide p q a b M)

include h

theorem flat_ratio (flat : |q a| ≤ (1 + 1/M^9) * |q b|) :
    ratio (q a) (q b) ≤ 1 + 1/M^9 := by
  have hm := h.pos
  exact ratio_le h.active (by positivity) flat

/-- An equilibrium outside the weak balls is at least twice the eighth power
of the bound away from the first strong site. -/
theorem flat_remote (differ : q a * q b < 0) (flat : |q a| ≤ (1 + 1/M^9) * |q b|)
    (root : Equilibrium p q x) (out : Outer p a b M x) : 2 * M^8 ≤ dist x (p a) := by
  have hm := h.pos
  have esc := (h.outer_poised root out).escape h.upper differ
  rw [show x - p a - (x - p b) = p b - p a by abel, ← dist_eq_norm, ← dist_eq_norm] at esc
  have k : ratio (q a) (q b) - 1 + 3 * (1/M^41) ≤ 2 * (1/M^9) := by
    have g := h.pow_gain (j := 9) (k := 32) (m := 41) rfl (c := 3) (by norm_num)
    rw [show (3:ℝ) / M^41 = 3 * (1/M^41) by ring] at g
    linarith only [h.flat_ratio flat, g]
  have e := (h.sep b a h.distinct.symm).trans (mul_le_mul_of_nonneg_left
    (esc.trans (mul_le_mul_of_nonneg_right k dist_nonneg)) hm.le)
  rw [show M * (2 * (1/M^9) * dist x (p a)) = 2 * dist x (p a) / M^8 by field_simp,
    le_div_iff₀ (pow_pos hm 8)] at e
  linarith only [e]

/-- In particular it is at least four times the bound away. -/
theorem flat_far (differ : q a * q b < 0) (flat : |q a| ≤ (1 + 1/M^9) * |q b|)
    (root : Equilibrium p q x) (out : Outer p a b M x) : 4 * M ≤ dist x (p a) := by
  have hm := h.pos
  have m7 : 2 * M ≤ M^7 * M :=
    mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 4^7).trans
      (pow_le_pow_left₀ (by norm_num) h.large 7)) hm.le
  linarith only [h.flat_remote differ flat root out, m7,
    show M^7 * M = M^8 by ring]

/-- In a weak ball the target is at least the first strength over the eighth
power of the bound. -/
theorem flat_target (differ : q a * q b < 0) (flat : |q a| ≤ (1 + 1/M^9) * |q b|)
    (hi : i ≠ a) (hib : i ≠ b) (hx : x ∈ closedBall (p i) (1/(2*M))) :
    |q a| / (M^2)^4 ≤ ‖target p q i x‖ := by
  have hm := h.pos
  have cube : 64 ≤ M^3 :=
    (by norm_num : (64:ℝ) ≤ 4^3).trans (pow_le_pow_left₀ (by norm_num) h.large 3)
  have off (j) (hj : j ≠ i) : x ≠ p j :=
    dist_pos.mp (lt_of_lt_of_le (by positivity) (h.ball_off hx j hj))
  refine h.target_of_pair hi hib hx (le_of_lt ?_)
  by_contra neg
  have small : 1/(27*M^3) ≤ (1/100 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [cube]
  have bal : Poised (q a) (q b) (x - p a) (x - p b) (1/(27*M^3)) :=
    ⟨h.leading, h.active, sub_ne_zero.mpr (off a hi.symm), sub_ne_zero.mpr (off b hib.symm),
      by positivity, small, not_lt.mp neg⟩
  have esc := bal.escape h.upper differ
  rw [show x - p a - (x - p b) = p b - p a by abel, ← dist_eq_norm, ← dist_eq_norm] at esc
  have k : ratio (q a) (q b) - 1 + 3 * (1/(27*M^3)) ≤ 6 * (1/(27*M^3)) := by
    have g := h.pow_gain (j := 3) (k := 6) (m := 9) rfl (c := 9) (by norm_num)
    rw [show (9:ℝ) / M^9 = 9 * (1/M^9) by ring] at g
    rw [show 1/(27*M^3) = 1/27 * (1/M^3) by field_simp]
    linarith only [h.flat_ratio flat, g]
  have e := (h.sep b a h.distinct.symm).trans (mul_le_mul_of_nonneg_left
    (esc.trans (mul_le_mul k (h.ball_reach hx a) dist_nonneg (by positivity))) hm.le)
  rw [show M * (6 * (1/(27*M^3)) * (5/4 * M)) = 5/18 * (1/M) by field_simp; norm_num] at e
  have one : 1/M ≤ 1/4 := by
    rw [div_le_div_iff₀ hm (by norm_num)]
    linarith only [h.large]
  linarith only [e, one]

/-- Each weak ball is a background ball, whatever the place of the zero. -/
theorem flat_background (differ : q a * q b < 0) (flat : |q a| ≤ (1 + 1/M^9) * |q b|)
    (hi : i ≠ a) (hib : i ≠ b) : Dominant.Background p q a i (M^2) (1/(2*M)) :=
  h.background_of hi hib fun _ hx => h.flat_target differ flat hi hib hx

/-- With zero total charge no equilibrium lies outside the weak balls. -/
theorem flat_inner (differ : q a * q b < 0) (flat : |q a| ≤ (1 + 1/M^9) * |q b|)
    (neutral : ∑ j, q j = 0) (root : Equilibrium p q x) : ¬ Outer p a b M x := by
  intro out
  have hm := h.pos
  have qb := abs_pos.mpr h.active
  have far := h.flat_far differ flat root out
  have two : 2 * M ≤ dist x (p a) := by linarith only [far, hm]
  have pu : 0 < ‖x - p a‖ := by
    rw [← dist_eq_norm]
    linarith only [two, hm]
  have mb : b ∈ univ.erase a := mem_erase.mpr ⟨h.distinct.symm, mem_univ b⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j ∈ (univ.erase a).erase b, q j := ⟨_, rfl⟩
  have total : q a + W = -q b := by
    have t := neutral
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ mb, ← hW] at t
    linarith only [t]
  have w := h.far_field two
  rw [← hW] at w
  have z : ∑ j, source (q j) (x - p j) = 0 := by
    simpa only [field, weight, source, dist_eq_norm] using root.2
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ mb] at z
  have split : source (-q b) (x - p a) = source (q a) (x - p a) + source W (x - p a) := by
    rw [← total]
    simp only [source, add_div, add_smul]
  have e : source (-q b) (x - p a) + source (q b) (x - p b) =
      -(∑ j ∈ (univ.erase a).erase b, source (q j) (x - p j) - source W (x - p a)) := by
    rw [split, ← sub_eq_zero, ← z]
    abel
  have x9 : 1/M^9 ≤ 1 :=
    (div_le_one (pow_pos hm 9)).mpr (one_le_pow₀ (by linarith only [h.large]))
  have qa2 : |q a| ≤ 2 * |q b| := by
    linarith only [flat, mul_le_mul_of_nonneg_right x9 qb.le]
  have small : 64 / (M^46 * ‖x - p a‖) ≤ 1/100 := by
    have m46 : 800 ≤ M^46 :=
      (by norm_num : (800:ℝ) ≤ 4^46).trans (pow_le_pow_left₀ (by norm_num) h.large 46)
    have u8 : 8 ≤ ‖x - p a‖ := by
      rw [← dist_eq_norm]
      linarith only [two, h.large]
    have prod := mul_le_mul m46 u8 (by norm_num) (by positivity)
    rw [div_le_div_iff₀ (mul_pos (pow_pos hm 46) pu) (by norm_num)]
    linarith only [prod]
  have bal : Poised (-q b) (q b) (x - p a) (x - p b) (64 / (M^46 * ‖x - p a‖)) := by
    refine ⟨neg_ne_zero.mpr h.active, h.active, sub_ne_zero.mpr (root.1 a),
      sub_ne_zero.mpr (root.1 b), by positivity, small, ?_⟩
    rw [e, norm_neg, abs_neg]
    apply w.trans
    calc
      _ ≤ 32 / M^46 * (2 * |q b| / ‖x - p a‖^3) := by gcongr
      _ = _ := by ring
  have esc := bal.escape (by rw [abs_neg]) (by
    rw [neg_mul, neg_lt_zero]
    exact mul_self_pos.mpr h.active)
  rw [show ratio (-q b) (q b) = 1 by rw [ratio, abs_neg, div_self qb.ne', Real.sqrt_one],
    sub_self, zero_add, show x - p a - (x - p b) = p b - p a by abel,
    show 3 * (64 / (M^46 * ‖x - p a‖)) * ‖x - p a‖ = 192 / M^46 by field_simp; norm_num,
    ← dist_eq_norm] at esc
  have e₂ := (h.sep b a h.distinct.symm).trans (mul_le_mul_of_nonneg_left esc hm.le)
  rw [show M * (192 / M^46) = 192 * (1/M^45) by field_simp] at e₂
  have g := h.inv_pow_le (k := 45) (c := 192) (by norm_num) (by norm_num)
  linarith only [e₂, g]

/-- With nonzero total charge exactly one equilibrium lies outside the weak
balls. It is regular. -/
theorem flat_outer (differ : q a * q b < 0) (flat : |q a| ≤ (1 + 1/M^9) * |q b|)
    (charged : ∑ j, q j ≠ 0) :
    ∃ z, Equilibrium p q z ∧ Nondegenerate p q z ∧ Outer p a b M z ∧
      ∀ y, Equilibrium p q y → Outer p a b M y → y = z := by
  have hm := h.pos
  rcases lt_or_gt_of_ne (mul_ne_zero charged h.leading) with neg | pos
  · obtain ⟨z, rz, reg, fz, only⟩ := (h.far_right neg).unique
    refine ⟨z, rz, reg, h.outer_of_far b fz, fun y ry out => only y ry ?_⟩
    linarith only [h.flat_far differ flat ry out, dist_triangle y (p b) (p a), h.diam b a, hm]
  · obtain ⟨z, rz, reg, fz, only⟩ := (h.far_left differ flat pos).unique
    refine ⟨z, rz, reg, h.outer_of_far a fz, fun y ry out => only y ry ?_⟩
    linarith only [h.flat_far differ flat ry out, hm]

end Wide

end Duo

/-- Opposite signs of the two strong charges, with the first at most the
factor 1 + 1/M^9 above the second in absolute value. The number of
equilibria is the number of active weak labels, plus one unless all charges
sum to zero. Nothing is assumed about the zero of the strong pair. -/
theorem flat_count (h : Duo.Wide p q a b M) (differ : q a * q b < 0)
    (flat : |q a| ≤ (1 + 1/M^9) * |q b|) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) +
        if ∑ j, q j = 0 then 0 else 1 := by
  have bg := fun i (ia : i ≠ a) (ib : i ≠ b) => h.flat_background differ flat ia ib
  by_cases neutral : ∑ j, q j = 0
  · rw [if_pos neutral, add_zero]
    exact h.count_inner bg fun y ry => h.flat_inner differ flat neutral ry
  · rw [if_neg neutral]
    obtain ⟨z, rz, -, oz, only⟩ := h.flat_outer differ flat neutral
    exact h.count_outer bg rz oz only

/-- Under the same hypotheses every equilibrium is regular. -/
theorem flat_regular (h : Duo.Wide p q a b M) (differ : q a * q b < 0)
    (flat : |q a| ≤ (1 + 1/M^9) * |q b|) (hx : Equilibrium p q x) :
    Nondegenerate p q x := by
  have bg := fun i (ia : i ≠ a) (ib : i ≠ b) => h.flat_background differ flat ia ib
  by_cases out : Duo.Outer p a b M x
  · by_cases neutral : ∑ j, q j = 0
    · exact absurd out (h.flat_inner differ flat neutral hx)
    · obtain ⟨z, -, reg, -, only⟩ := h.flat_outer differ flat neutral
      rw [only x hx out]
      exact reg
  · exact Duo.Wide.regular_inner bg hx out

end Max.Hypotheses.PolyMax.Annulus
