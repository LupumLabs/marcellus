import Max.Hypotheses.PolyMax.Annulus.Distance.Scale

/-! # Exclusion near one chosen site

A lower bound on the strength of that site relative to all other
strengths suffices, even if some other strengths vanish. -/

namespace Max.Hypotheses.PolyMax.Annulus.Distance

open Filter Topology Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {M : ℝ}

variable {x : Fin 3 → ℂ} {a r : Fin n → ℂ}

theorem norm_square {u : Space} {v : ℂ} (h : v ^ 2 = square x u) :
    ‖square x u‖ = ‖v‖ ^ 2 := by rw [← h, norm_pow]

theorem radius_le {u : Space} {v : ℂ} (h : v ^ 2 = square x u) :
    ‖v‖ ≤ 2 * ‖x - coords u‖ := by
  have e := square_le x u
  rw [norm_square h] at e
  nlinarith [norm_nonneg (x - coords u)]

private theorem square_at (u v : Space) :
    ‖square (coords u) v‖ = ‖u - v‖ ^ 2 := by
  have eq : coords (u-v) = coords u - coords v := by ext k; simp [coords]
  change ‖∑ k, ((coords u - coords v) k)^2‖ = _
  rw [← eq, coords_norm_sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

private theorem neighbor (u v : Space) (hM : 2 ≤ M)
    (close : 16 * M * ‖x - coords u‖ ≤ 1)
    (sep : 1 ≤ M * ‖coords u - coords v‖) {w : ℂ} (hw : w ^ 2 = square x v) :
    ‖x - coords v‖ ≤ 2 * ‖w‖ ∧ 1 ≤ 2 * M * ‖w‖ := by
  have mp : 0 < M := by linarith
  have small : 16 * ‖x - coords u‖ ≤ ‖coords u - coords v‖ :=
    le_of_mul_le_mul_left (by linarith) mp
  have bounds : ‖coords u - coords v‖ ≤ ‖u - v‖ := by
    have eq : coords (u-v) = coords u - coords v := by ext k; simp [coords]
    rw [← eq]
    exact coords_le _
  have dist : ‖x - coords v‖ ≤ 17/16 * ‖coords u - coords v‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub x (coords u) (coords v)]
  have err : ‖square x v - square (coords u) v‖ ≤ (1/2) * ‖coords u - coords v‖ ^ 2 := by
    refine (quad_difference (x - coords v) (coords u - coords v)).trans ?_
    rw [sub_sub_sub_cancel_right]
    calc
      _ ≤ 3 * ((17/16 * ‖coords u - coords v‖ + ‖coords u - coords v‖) *
          (‖coords u - coords v‖ / 16)) := by gcongr; linarith
      _ ≤ _ := by nlinarith [sq_nonneg ‖coords u - coords v‖]
  have step := (norm_sub_norm_le (square (coords u) v) (square x v))
  rw [norm_sub_rev, square_at, norm_square hw] at step
  have low : 17/16 * ‖coords u - coords v‖ ≤ 2 * ‖w‖ := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) bounds 2, norm_nonneg w,
      norm_nonneg (coords u - coords v)]
  refine ⟨dist.trans low, sep.trans ?_⟩
  rw [mul_right_comm 2 M, mul_comm _ M]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (coords u - coords v)]) mp.le

/-- The coordinate force written as a vector identity. -/
theorem vector_force (p : Fin n → Space)
    (force : ∀ k, ∑ i, a i * (x k - (p i k : ℂ)) / (r i)^3 = 0) :
    ∑ i, (a i / (r i)^3) • (x - coords (p i)) = 0 := by
  ext k : 1
  rw [Finset.sum_apply, Pi.zero_apply, ← force k]
  exact sum_congr rfl fun i _ => by
    simp only [Pi.smul_apply, Pi.sub_apply, coords, smul_eq_mul]
    ring

private theorem other_term {z w : ℂ} {u : Fin 3 → ℂ} {B : ℝ}
    (hw : w ≠ 0) (hz : ‖z‖ ≤ M * B) (hb : 0 ≤ B) (hM : 0 < M)
    (le : ‖u‖ ≤ 2 * ‖w‖) (low : 1 ≤ 2 * M * ‖w‖) :
    ‖(z / w^3) • u‖ ≤ 8 * M^3 * B := by
  have wp := norm_pos_iff.mpr hw
  rw [norm_smul, norm_div, norm_pow]
  calc
    _ ≤ (M * B / ‖w‖ ^ 3) * (2 * ‖w‖) := by gcongr
    _ = 2 * M * B * (1 / ‖w‖) ^ 2 := by field_simp
    _ ≤ 2 * M * B * (2 * M) ^ 2 := by gcongr; exact (div_le_iff₀ wp).mpr low
    _ = _ := by ring

/-- Near the chosen pole the squared radius pays only the first power
of the relative strength loss. The remaining labels may be inactive. -/
theorem pole_strength {B : ℝ} (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (j : Fin n) (m : Marked p M j) (hb : 0 ≤ B) (spread : ∀ i, ‖a i‖ ≤ M * B)
    (sq : ∀ i, r i ^ 2 = square x (p i)) (hr : ∀ i, r i ≠ 0)
    (force : ∑ i, (a i / (r i)^3) • (x - coords (p i)) = 0)
    (close : 16 * M * ‖x - coords (p j)‖ ≤ 1) :
    ‖a j‖ ≤ 16 * M^4 * B * ‖r j‖^2 := by
  let f (i : Fin n) := (a i / (r i)^3) • (x - coords (p i))
  have mp : 0 < M := by linarith
  have le : ‖f j‖ ≤ 8 * M^4 * B := by
    have eq : f j = - ∑ i ∈ univ.erase j, f i := by
      rw [eq_neg_iff_add_eq_zero, add_sum_erase _ _ (mem_univ j)]
      exact force
    rw [eq, norm_neg]
    refine (norm_sum_le_of_le _ (n := fun _ => 8 * M^3 * B) ?_).trans ?_
    · intro i hi
      obtain ⟨lu, lw⟩ := neighbor (p j) (p i) hM close
        (m.separation (mem_erase.mp hi).1.symm) (sq i)
      exact other_term (hr i) (spread i) hb mp lu lw
    rw [sum_const, nsmul_eq_mul]
    have card : ((univ.erase j).card : ℝ) ≤ M := by
      refine le_trans ?_ hn
      exact_mod_cast (card_le_univ (univ.erase j)).trans_eq (Fintype.card_fin n)
    exact (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq (by ring)
  have rp := norm_pos_iff.mpr (hr j)
  have up : ‖a j‖ / 2 ≤ 8 * M^4 * B * ‖r j‖^2 := by
    refine le_of_mul_le_mul_right ?_ rp
    calc
      _ ≤ ‖a j‖ * ‖x - coords (p j)‖ := by
        linarith only [mul_le_mul_of_nonneg_left (radius_le (sq j)) (norm_nonneg (a j))]
      _ = ‖f j‖ * ‖r j‖ ^ 3 := by
        simp only [f, norm_smul, norm_div, norm_pow]
        field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq (by ring)
  linarith only [up]

theorem pole_clearance (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (j : Fin n) (m : Marked p M j) (ha : a j ≠ 0) (spread : ∀ i, ‖a i‖ ≤ M * ‖a j‖)
    (sq : ∀ i, r i ^ 2 = square x (p i)) (hr : ∀ i, r i ≠ 0)
    (force : ∑ i, (a i / (r i)^3) • (x - coords (p i)) = 0) :
    1 ≤ 16 * M^2 * ‖x - coords (p j)‖ := by
  have mp : 0 < M := by linarith
  by_contra! small
  have close : 16 * M * ‖x - coords (p j)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 16 * M ≤ 16 * M^2)
      (norm_nonneg _)).trans small.le
  have up := pole_strength hM hn j m (norm_nonneg _) spread sq hr force close
  have aj := norm_pos_iff.mpr ha
  have bot : 1 ≤ 16 * M^4 * ‖r j‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ aj
    linarith
  have tiny : 4 * M^2 * ‖r j‖ < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (radius_le (sq j)) (sq_nonneg M),
      mul_nonneg (sq_nonneg M) (norm_nonneg (x - coords (p j)))]
  nlinarith [sq_lt_sq₀ (by positivity) (by norm_num) |>.mpr tiny]

theorem real_clearance {u : Space} (hM : 2 ≤ M) (hu : ‖u‖ ≤ M)
    (low : 1 ≤ 16 * M^2 * ‖x - coords u‖) : scale x ≤ M^8 * ‖x - coords u‖ := by
  have mp : 0 < M := by linarith
  have le : scale x ≤ ‖x - coords u‖ + M := by
    refine max_le (by linarith [norm_nonneg (x - coords u)]) ?_
    linarith [norm_sub_norm_le x (coords u), coords_le u]
  calc
    _ ≤ (1 + 16 * M^3) * ‖x - coords u‖ := by linarith [mul_le_mul_of_nonneg_left low mp.le]
    _ ≤ _ := by
      rw [show (8:ℕ) = 5 + 3 by decide, pow_add]
      have h5 : (2:ℝ)^5 ≤ M^5 := by gcongr
      have h3 : (2:ℝ)^3 ≤ M^3 := by gcongr
      exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

/-- The conjugate pair is transverse at a small distance label kept
away from its real site. -/
theorem polar_lower {u : Space} (hM : 2 ≤ M) (clear : scale x ≤ M^8 * ‖x - coords u‖)
    (small : M^90 * ‖square x u‖ ≤ scale x) :
    scale x ^ 2 ≤ M^17 * ‖gap x (lift (mirror x))‖ := by
  have mp : 0 < M := by linarith
  have su := scale_one x
  have hpow : 2 * M^16 ≤ M^90 := by
    exact (mul_le_mul_of_nonneg_right hM (by positivity)).trans
      ((pow_succ' M 16).symm.le.trans (pow_le_pow_right₀ (by linarith) (by decide)))
  have step := (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans small
  have dst := (pow_le_pow_left₀ (scale_pos x).le clear 2)
  rw [mul_pow, ← pow_mul] at dst
  have le := dst.trans (mul_le_mul_of_nonneg_left (dist_sq_le x u) (by positivity))
  norm_num at le
  rw [pow_succ' M 16]
  linarith [mul_le_mul_of_nonneg_right hM
    (show 0 ≤ M^16 * ‖gap x (lift (mirror x))‖ from by positivity),
    show scale x ≤ scale x ^ 2 by nlinarith]

end
end Max.Hypotheses.PolyMax.Annulus.Distance
