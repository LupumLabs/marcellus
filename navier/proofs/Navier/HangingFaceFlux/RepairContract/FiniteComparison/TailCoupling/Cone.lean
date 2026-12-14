import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Basic
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor

/-! A detected core keeps a comparison under a small orthogonal tail. The tail
can cancel only the part of the detected core direction that leaves the core line. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tail pairing sees only the part of the detected core direction orthogonal to the core. -/
private theorem tail_pairing_sq (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) :
    (‖x‖ ^ 2 * inner ℝ (X.starProjection x) y) ^ 2 ≤
      ‖x‖ ^ 2 * ‖X.starProjection x‖ ^ 2 * (‖x‖ ^ 2 - ‖X.starProjection x‖ ^ 2) * ‖y‖ ^ 2 := by
  set w := (‖x‖ ^ 2) • X.starProjection x - (‖X.starProjection x‖ ^ 2) • x
  have hw : inner ℝ w y = ‖x‖ ^ 2 * inner ℝ (X.starProjection x) y := by
    simp only [w, inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]
  have hdiag : inner ℝ (X.starProjection x) x = ‖X.starProjection x‖ ^ 2 := by
    rw [← inner_projection_projection, real_inner_self_eq_norm_sq]
  have hnw : ‖w‖ ^ 2 =
      ‖x‖ ^ 2 * ‖X.starProjection x‖ ^ 2 * (‖x‖ ^ 2 - ‖X.starProjection x‖ ^ 2) := by
    simp only [w, norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hdiag, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [← hw, ← hnw]
  exact inner_sq_le_norm_sq_mul w y

/-- Square-root free cone bound. Coefficients `p` and `r` bracket `√a` and `√(1 - a)`. -/
theorem cone_projection_lower_of_coeffs (X : Submodule ℝ E) [X.HasOrthogonalProjection]
    {x y : E} (horth : inner ℝ x y = 0) {a p r : ℝ} (hr : 0 ≤ r) (hpa : p ^ 2 ≤ a)
    (hra : 1 - a ≤ r ^ 2) (hfloor : a * ‖x‖ ^ 2 ≤ ‖X.starProjection x‖ ^ 2) :
    p * ‖x‖ - r * ‖y‖ ≤ ‖X.starProjection (x + y)‖ := by
  set q := ‖X.starProjection x‖ with hq
  set s := inner ℝ (X.starProjection x) y with hs
  have hN := norm_nonneg (X.starProjection (x + y))
  have hry : 0 ≤ r * ‖y‖ := mul_nonneg hr (norm_nonneg _)
  have hpair : inner ℝ (X.starProjection (x + y)) (X.starProjection x) = q ^ 2 + s := by
    rw [map_add, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm,
      inner_projection_projection]
  have hle : q ^ 2 + s ≤ ‖X.starProjection (x + y)‖ * q :=
    hpair ▸ real_inner_le_norm _ _
  rcases (norm_nonneg x).eq_or_lt with hx0 | hxpos
  · rw [← hx0]
    linarith
  have hpq : p * ‖x‖ ≤ q := by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hpa (sq_nonneg ‖x‖)]
  have hmiss : ‖x‖ ^ 2 - q ^ 2 ≤ r ^ 2 * ‖x‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hra (sq_nonneg ‖x‖)]
  have hsq : s ^ 2 ≤ (q * r * ‖y‖) ^ 2 := by
    have h := tail_pairing_sq X horth
    have h' : (‖x‖ ^ 2) ^ 2 * s ^ 2 ≤ (‖x‖ ^ 2) ^ 2 * (q * r * ‖y‖) ^ 2 := by
      rw [← mul_pow]
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_left hmiss
        (mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg q))
      nlinarith [sq_nonneg ‖y‖]
    exact le_of_mul_le_mul_left h' (by positivity)
  have hslow := (abs_le_of_sq_le_sq' hsq (by positivity)).1
  rcases (norm_nonneg (X.starProjection x)).eq_or_lt with hq0 | hqpos
  · rw [← hq] at hq0
    linarith
  · rw [← hq] at hqpos
    have hqp := mul_le_mul_of_nonneg_left hpq hqpos.le
    refine le_of_mul_le_mul_left (a := q) ?_ hqpos
    nlinarith

/-- Cone lower bound with the exact coefficients `√a` and `√(1 - a)`. -/
theorem cone_projection_lower (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hfloor : a * ‖x‖ ^ 2 ≤ ‖X.starProjection x‖ ^ 2) :
    Real.sqrt a * ‖x‖ - Real.sqrt (1 - a) * ‖y‖ ≤ ‖X.starProjection (x + y)‖ :=
  cone_projection_lower_of_coeffs X horth (Real.sqrt_nonneg _)
    (Real.sq_sqrt ha0).le (Real.sq_sqrt (sub_nonneg.mpr ha1)).ge hfloor

/-- Square-root-free cone bound. The inherited floor `1/4` and the cone
`1600‖y‖² ≤ ‖x‖²` give squared constant `102464/23409`, norm factor about `2.0922`, from
`√3 ≤ 7/4`. This is below `21/10`. The sharp constant is `cone_comparison_sharp`. -/
theorem cone_comparison_twentyOne (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) (hcore : ‖x‖ ^ 2 ≤ 4 * ‖X.starProjection x‖ ^ 2)
    (hcone : 1600 * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2) :
    23409 * ‖x + y‖ ^ 2 ≤ 102464 * ‖X.starProjection (x + y)‖ ^ 2 ∧
      100 * ‖x + y‖ ^ 2 ≤ 441 * ‖X.starProjection (x + y)‖ ^ 2 := by
  have hlow := cone_projection_lower_of_coeffs X horth (a := 1 / 4) (p := 1 / 2) (r := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hy : 40 * ‖y‖ ≤ ‖x‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    nlinarith
  have hN : 153 / 320 * ‖x‖ ≤ ‖X.starProjection (x + y)‖ := by linarith
  have hN2 := pow_le_pow_left₀ (by positivity) hN 2
  rw [norm_sq_add_of_inner_eq_zero horth]
  constructor <;> nlinarith

/-- Cone bound at radius `1/40` with the sharp constant `6404/(1603 - 80√3)`, norm factor
about `2.091176`. -/
theorem cone_comparison_sharp (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) (hcore : ‖x‖ ^ 2 ≤ 4 * ‖X.starProjection x‖ ^ 2)
    (hcone : 1600 * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2) :
    (1603 - 80 * Real.sqrt 3) * ‖x + y‖ ^ 2 ≤ 6404 * ‖X.starProjection (x + y)‖ ^ 2 := by
  set t := Real.sqrt 3 with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg 3
  have ht2 : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht7 : t ≤ 7 / 4 := by nlinarith
  have hlow := cone_projection_lower_of_coeffs X horth (a := 1 / 4) (p := 1 / 2) (r := t / 2)
    (by positivity) (by norm_num) (by rw [div_pow, ht2]; norm_num) (by linarith)
  have hy : 40 * ‖y‖ ≤ ‖x‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    nlinarith
  have hN : (40 - t) / 80 * ‖x‖ ≤ ‖X.starProjection (x + y)‖ := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hy)]
  have hN2 := pow_le_pow_left₀ (by nlinarith [norm_nonneg x]) hN 2
  have hc : 0 ≤ 1603 - 80 * t := by linarith
  rw [norm_sq_add_of_inner_eq_zero horth]
  nlinarith [mul_le_mul_of_nonneg_left hcone hc]

/-- A residual-level detection test suffices for one target. The broken residual is
compared with the weak projection of the continuous residual. -/
theorem comparison_of_residual_detect (Zd Zc X : Submodule ℝ E)
    [Zd.HasOrthogonalProjection] [Zc.HasOrthogonalProjection] [X.HasOrthogonalProjection]
    (hZdZc : Zd ≤ Zc) (hmatch : Zc ≤ Xᗮ) {a q : E} {C : ℝ} (hC : 0 ≤ C)
    (detect : ‖q - affineMinimizer Zd a q‖ ^ 2 ≤
      C ^ 2 * ‖X.starProjection (q - affineMinimizer Zd a q)‖ ^ 2) :
    minimumError Zd a q ≤ C * minimumError Zc a q := by
  have hproj : X.starProjection (q - affineMinimizer Zd a q) =
      X.starProjection (q - affineMinimizer Zc a q) := by
    have hp (t : E) (ht : t - a ∈ Zc) : X.starProjection (t - a) = 0 :=
      (X.starProjection_apply_eq_zero_iff).2 (hmatch ht)
    have hpd := hp _ (hZdZc (affineMinimizer_feasible Zd a q))
    have hpc := hp _ (affineMinimizer_feasible Zc a q)
    simpa [map_sub] using hpd.trans hpc.symm
  have hrc : ‖X.starProjection (q - affineMinimizer Zd a q)‖ ≤ minimumError Zc a q := by
    rw [hproj]
    exact X.norm_starProjection_apply_le _
  change ‖q - affineMinimizer Zd a q‖ ≤ C * minimumError Zc a q
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  exact detect.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hrc 2) (sq_nonneg C))

/-- The cone gives factor `21/10` between the native and weak distances of one target whose
native residual splits into a detected core and a small orthogonal tail. -/
theorem cone_minimumError (Zd Zc X : Submodule ℝ E)
    [Zd.HasOrthogonalProjection] [Zc.HasOrthogonalProjection] [X.HasOrthogonalProjection]
    (hZdZc : Zd ≤ Zc) (hmatch : Zc ≤ Xᗮ) {a q x y : E}
    (hsplit : q - affineMinimizer Zd a q = x + y) (horth : inner ℝ x y = 0)
    (hcore : ‖x‖ ^ 2 ≤ 4 * ‖X.starProjection x‖ ^ 2) (hcone : 1600 * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2) :
    minimumError Zd a q ≤ 21 / 10 * minimumError Zc a q := by
  apply comparison_of_residual_detect Zd Zc X hZdZc hmatch (by norm_num)
  rw [hsplit]
  have h := (cone_comparison_twentyOne X horth hcore hcone).2
  nlinarith

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
