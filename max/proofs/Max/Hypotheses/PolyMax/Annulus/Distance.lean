import Max.Hypotheses.PolyMax.Annulus.Distance.Balance
import Max.Hypotheses.PolyMax.Annulus.Distance.Geometry

/-! # A uniform bound for complex Coulomb distance ratios

Normalize the affine scale by the maximum coordinate. A distance much
smaller than another would put the lifted point near the chosen site
hyperplane. Pole exclusion makes its conjugate transverse there. At
most three site hyperplanes can be close, and the force coefficients
cannot concentrate on them. Only the denominator strength needs a lower
bound relative to the other strengths. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {M : ℝ} {a r : Fin n → ℂ} {x : Fin 3 → ℂ}

namespace Distance

private theorem force_ratio (hM : 2 ≤ M) {u v b d : ℂ} {B : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : d ≠ 0) (base : ‖d‖ ≤ B)
    (spread : ‖b‖ ≤ M * B) (diff : M^100 * (B * ‖v‖^2) ≤ ‖d‖ * ‖u‖^2) :
    M^100 * ‖b / u^3‖ ≤ ‖d / v^3‖ := by
  have mp : 0 < M := by linarith
  have up := norm_pos_iff.mpr hu
  have vp := norm_pos_iff.mpr hv
  have dp := norm_pos_iff.mpr hd
  have bp := dp.trans_le base
  have order : M * ‖v‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ up.le
    apply le_of_mul_le_mul_left _ dp
    rw [mul_pow,mul_left_comm]
    exact le_trans (by gcongr <;> linarith) diff
  rw [norm_div, norm_div, norm_pow, norm_pow, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ M^100 * (M * B) * ‖v‖^3 := by gcongr
    _ = (M^100 * (B * ‖v‖^2)) * (M * ‖v‖) := by ring
    _ ≤ (‖d‖ * ‖u‖^2) * ‖u‖ := by gcongr
    _ = _ := by ring

/-- The relative strength loss enters linearly in the squared distance.
At a vanishing strength this allows only a square-root pole in the ratio. -/
theorem weighted_compare {B : ℝ} (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (sites : ∀ i, ‖p i‖ ≤ M) (j : Fin n) (margin : Marked p M j)
    (ha : a j ≠ 0) (base : ‖a j‖ ≤ B) (spread : ∀ i, ‖a i‖ ≤ M * B)
    (sq : ∀ i, r i ^ 2 = square x (p i)) (hr : ∀ i, r i ≠ 0)
    (force : ∑ i, (a i / (r i)^3) • (x - coords (p i)) = 0)
    (i : Fin n) : ‖a j‖ * ‖r i‖ ^ 2 ≤ M ^ 200 * (B * ‖r j‖ ^ 2) := by
  have mp : 0 < M := by linarith
  have one : 1 ≤ M := by linarith
  have aj := norm_pos_iff.mpr ha
  have bp := aj.trans_le base
  rw [← norm_square (sq i), ← norm_square (sq j)]
  by_contra! big
  have c2 : 2 * ‖square x (p j)‖ ≤ ‖square x (p i)‖ := by
    apply le_of_mul_le_mul_left _ aj
    rw [mul_left_comm]
    exact le_trans (mul_le_mul (hM.trans (le_self_pow₀ one (by decide)))
      (mul_le_mul_of_nonneg_right base (norm_nonneg _)) (by positivity) (by positivity)) big.le
  obtain ⟨size, bound⟩ := contact_scale hM (sites j) (sites i) c2
  have low : M^190 * (B * ‖square x (p j)‖) < ‖a j‖ * scale x := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ M^10)
    rw [← mul_assoc, ← pow_add,mul_left_comm _ ‖a j‖]
    exact big.trans_le (mul_le_mul_of_nonneg_left (bound (p i) (sites i)) aj.le)
  have weak : M^190 * ‖square x (p j)‖ ≤ scale x := by
    apply le_of_mul_le_mul_left _ aj
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right base (norm_nonneg _))
      (by positivity)).trans low.le
  have clear : scale x ≤ M^8 * ‖x - coords (p j)‖ := by
    apply real_clearance hM (sites j)
    by_contra! small
    have close : 16 * M * ‖x - coords (p j)‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by nlinarith : 16 * M ≤ 16 * M^2)
        (norm_nonneg _)).trans small.le
    have px : scale x ≤ 2*M := by
      have near : ‖x - coords (p j)‖ ≤ 1 :=
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith : 1 ≤ 16*M)).trans close
      refine max_le (by linarith) ?_
      linarith [norm_sub_norm_le x (coords (p j)),coords_le (p j),sites j]
    have hi := pole_strength hM hn j margin bp.le spread sq hr force close
    rw [norm_square (sq j)] at low
    apply low.not_ge
    refine (mul_le_mul hi px (scale_pos _).le (by positivity)).trans ?_
    calc
      _ = 32 * M^5 * (B * ‖r j‖^2) := by ring
      _ ≤ M^5 * M^5 * (B * ‖r j‖^2) := by
        have h5 : 32 ≤ M^5 := by
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hM 5)
        gcongr
      _ ≤ _ := by rw [← pow_add]; gcongr; norm_num
  let s := univ.filter fun k => M^90 * ‖square x (p k)‖ ≤ scale x
  have small : ∀ k ∈ s, M^90 * ‖square x (p k)‖ ≤ scale x :=
    fun _ hk => (mem_filter.mp hk).2
  have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _, (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) (by decide : 90 ≤ 190)) (norm_nonneg _)).trans weak⟩
  have ctx : Contact M x := ⟨size, polar_lower hM clear (small j hj)⟩
  obtain ⟨k, nk, heavy⟩ := ctx.dispersed hM hn sites j margin hj
    (div_ne_zero ha (pow_ne_zero 3 (hr j))) (fun k => bound _ (sites k)) force small
  have diff : M^100 * (B * ‖r j‖^2) ≤ ‖a j‖ * ‖r k‖^2 := by
    have far : scale x < M^90 * ‖square x (p k)‖ :=
      lt_of_not_ge fun le => nk (mem_filter.mpr ⟨mem_univ _, le⟩)
    rw [← norm_square (sq j), ← norm_square (sq k)]
    apply le_of_mul_le_mul_left _ (show 0 < M^90 by positivity)
    rw [← mul_assoc, ← pow_add,mul_left_comm _ ‖a j‖]
    exact low.le.trans (mul_le_mul_of_nonneg_left far.le aj.le)
  exact (force_ratio hM (hr k) (hr j) ha base (spread k) diff).not_gt heavy

theorem compare (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (sites : ∀ i, ‖p i‖ ≤ M) (j : Fin n) (margin : Marked p M j)
    (ha : a j ≠ 0) (spread : ∀ i, ‖a i‖ ≤ M * ‖a j‖)
    (sq : ∀ i, r i ^ 2 = square x (p i)) (hr : ∀ i, r i ≠ 0)
    (force : ∑ i, (a i / (r i)^3) • (x - coords (p i)) = 0)
    (i : Fin n) : ‖r i‖ ^ 2 ≤ M ^ 200 * ‖r j‖ ^ 2 := by
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ha)
  rw [mul_left_comm ‖a j‖]
  exact weighted_compare hM hn sites j margin ha le_rfl spread sq hr force i

end Distance

/-- Only impose the margin at lists containing the chosen label.
The strengths on the other labels may vanish. -/
theorem distance_bound_marked (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (sites : ∀ i, ‖p i‖ ≤ M) (j : Fin n) (margin : Distance.Marked p M j)
    (ha : a j ≠ 0) (spread : ∀ i, ‖a i‖ ≤ M * ‖a j‖)
    (squares : ∀ i, r i ^ 2 = ∑ k, (x k - (p i k : ℂ)) ^ 2)
    (hr : ∀ i, r i ≠ 0) (force : ∀ k, ∑ i, a i * (x k - (p i k : ℂ)) / (r i)^3 = 0)
    (i : Fin n) : ‖r i‖ ^ 2 ≤ M ^ 200 * ‖r j‖ ^ 2 :=
  Distance.compare hM hn sites j margin ha spread squares hr (Distance.vector_force p force) i

/-- A distance comparison relative to one active label. Strengths at
the other labels can be arbitrarily small or even zero. -/
theorem distance_bound_at (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (sites : ∀ i, ‖p i‖ ≤ M) (margin : Distance.Margin p M)
    (j : Fin n) (ha : a j ≠ 0) (spread : ∀ i, ‖a i‖ ≤ M * ‖a j‖)
    (squares : ∀ i, r i ^ 2 = ∑ k, (x k - (p i k : ℂ)) ^ 2)
    (hr : ∀ i, r i ≠ 0) (force : ∀ k, ∑ i, a i * (x k - (p i k : ℂ)) / (r i)^3 = 0)
    (i : Fin n) : ‖r i‖ ^ 2 ≤ M ^ 200 * ‖r j‖ ^ 2 :=
  distance_bound_marked hM hn sites j (margin.marked j) ha spread squares hr force i

/-- Uniform polynomial control of every pair of squared distance moduli. -/
theorem distance_bound (hM : 2 ≤ M) (hn : (n:ℝ) ≤ M)
    (sites : ∀ i, ‖p i‖ ≤ M) (margin : Distance.Margin p M)
    (ha : ∀ i, a i ≠ 0) (spread : ∀ i j, ‖a i‖ ≤ M * ‖a j‖)
    (squares : ∀ i, r i ^ 2 = ∑ k, (x k - (p i k : ℂ)) ^ 2)
    (hr : ∀ i, r i ≠ 0) (force : ∀ k, ∑ i, a i * (x k - (p i k : ℂ)) / (r i)^3 = 0)
    (i j : Fin n) : ‖r i‖ ^ 2 ≤ M ^ 200 * ‖r j‖ ^ 2 :=
  distance_bound_at hM hn sites margin j (ha j) (fun k => spread k j) squares hr force i

end
end Max.Hypotheses.PolyMax.Annulus
