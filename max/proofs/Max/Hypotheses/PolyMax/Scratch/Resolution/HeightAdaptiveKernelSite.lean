import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernel

/-! # Per-site error in an arbitrary radial test

Nearest-site normalization keeps every ratio at most one. The error
per unit of unsigned reference slope is at most 16 C ε, uniformly in
the number of sites and the number of homogeneous orders in the test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelSite

open NormedSpace HeightAdaptiveKernel

set_option autoImplicit false
noncomputable section

variable {F : Kernel} {C ε t : ℝ} {u v x c a : Space}

theorem change (h : Control F C) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (dr : 1-t ≤ ε) (du : ‖u-v‖ ≤ 2*ε) :
    |t^3 * F t u - F 1 v| ≤ 16*C*ε := by
  have c0 := h.nonneg
  have e0 : 0 ≤ ε := (sub_nonneg.mpr t1).trans dr
  rw [show t^3*F t u - F 1 v = -(1-t^3)*F t u + (F t u - F 1 v) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr (show t^3 ≤ 1 from pow_le_one₀ t0 t1))]
  have d := deficit t0 t1 3
  norm_num only [Nat.cast_ofNat] at d
  have b := (h.size t t0 t1 u hu).trans (mul_le_of_le_one_right c0 t1)
  have r := mul_le_mul d b (abs_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr t1))
  have z := add_le_add r (h.change t t0 t1 u v hu hv)
  apply z.trans
  linarith only [mul_le_mul_of_nonneg_left dr c0,mul_le_mul_of_nonneg_left du c0,mul_nonneg c0 e0]

theorem near (h : Control F C) (ep : 0 < ε) (pos : 0 < dist x c) (closest : dist x c ≤ dist x a)
    (small : dist c a ≤ ε * dist x c) (b : ℝ) :
    |b / dist x a^3 * F (dist x c / dist x a) (normalize (x-a)) -
      b / dist x c^3 * F 1 (normalize (x-c))| ≤ 16*C*ε * (|b| / dist x c^3) := by
  have xp := pos.trans_le closest
  have xn := sub_ne_zero.mpr (dist_pos.mp xp)
  have cn := sub_ne_zero.mpr (dist_pos.mp pos)
  have dr : 1 - dist x c / dist x a ≤ ε := by
    rw [sub_le_comm,le_div_iff₀ xp]
    linarith only [mul_le_mul_of_nonneg_left closest ep.le,small,dist_triangle x c a]
  have du := BranchAngle.ray xn cn (ε := ε) (by
    rw [← dist_eq_norm,dist_sub_left,dist_comm a c,← dist_eq_norm]
    exact small)
  have z := change h (div_pos pos xp).le ((div_le_one xp).mpr closest)
    (norm_normalize xn) (norm_normalize cn) dr du
  rw [show b / dist x a^3 * F (dist x c / dist x a) (normalize (x-a)) =
    b / dist x c^3 * ((dist x c / dist x a)^3 * F (dist x c / dist x a) (normalize (x-a)))
      by field_simp,← mul_sub,abs_mul,abs_div,abs_of_pos (pow_pos pos 3),mul_comm]
  exact mul_le_mul_of_nonneg_right z (by positivity)

theorem far (h : Control F C) (ep : 0 < ε) (tiny : 8*ε ≤ 1) (pos : 0 < dist x c)
    (closest : dist x c ≤ dist x a) (large : dist x c ≤ ε * dist c a) (b : ℝ) :
    |b / dist x a^3 * F (dist x c / dist x a) (normalize (x-a))| ≤
      16*C*ε * (|b| / dist c a^3) := by
  have cp := pos_of_mul_pos_right (pos.trans_le large) ep.le
  have lo : dist c a ≤ 2*dist x a := by
    linarith only [large,cp,mul_le_mul_of_nonneg_right tiny cp.le,dist_triangle_left c a x]
  have xp := pos.trans_le closest
  have xn := sub_ne_zero.mpr (dist_pos.mp xp)
  have dr : dist x c / dist x a ≤ 2*ε := by
    rw [div_le_iff₀ xp]
    linarith only [large,mul_le_mul_of_nonneg_left lo ep.le]
  have weight : |b| / dist x a^3 ≤ 8*(|b| / dist c a^3) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le lo 3) (abs_nonneg b)]
  have hi := (h.size _ (div_pos pos xp).le ((div_le_one xp).mpr closest) _
    (norm_normalize xn)).trans (mul_le_mul_of_nonneg_left dr h.nonneg)
  rw [abs_mul,abs_div,abs_of_pos (pow_pos xp 3)]
  exact (mul_le_mul weight hi (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelSite
