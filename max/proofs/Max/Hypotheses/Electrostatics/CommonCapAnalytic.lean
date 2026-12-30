import Max.Hypotheses.Electrostatics.CommonCapAnalyticBounds

/-! # Quantitative propagation of a polynomial bound from the pole -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Metric Finset

variable {f : ℝ[X]}

/-- A dyadic three-circles estimate. Dividing by a monomial balances the
two boundary estimates on the annulus. -/
private theorem double_disk {c : ℂ} {e : ℕ}
    (outer : ∀ z : ℂ, ‖z - c‖ ≤ 1/8 → ‖aeval z f‖ ≤ 128)
    (inner : ∀ z : ℂ, ‖z - c‖ ≤ 1/32 → (2 : ℝ)^(e*2) * ‖aeval z f‖ ≤ 128)
    (z : ℂ) (hz : ‖z - c‖ ≤ 1/16) : (2 : ℝ)^e * ‖aeval z f‖ ≤ 128 := by
  by_cases hi : ‖z - c‖ ≤ 1/32
  · refine le_trans ?_ (inner z hi)
    gcongr
    · norm_num
    · omega
  let U := (fun w : ℂ => ‖w - c‖) ⁻¹' Set.Icc (1/32 : ℝ) (1/8)
  let F (w : ℂ) := aeval w f / (8 * (w - c)) ^ e
  have hcont : Continuous (fun w : ℂ => ‖w - c‖) := by fun_prop
  have hb : Bornology.IsBounded U := isBounded_closedBall (x := c) (r := 1/8) |>.subset
    fun _ hw => mem_closedBall_iff_norm.mpr hw.2
  have hd : DiffContOnCl ℂ F U := by
    rw [(isClosed_Icc.preimage hcont).diffContOnCl_iff]
    apply f.differentiableOn_aeval.div (by fun_prop)
    intro w hw
    have hn : 0 < ‖w - c‖ := lt_of_lt_of_le (by norm_num) hw.1
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) (norm_pos_iff.mp hn))
  have eq (w : ℂ) : ‖F w‖ = ((8 * ‖w - c‖)⁻¹)^e * ‖aeval w f‖ := by
    unfold F
    rw [norm_div, norm_pow, norm_mul, Complex.norm_ofNat, inv_pow, div_eq_inv_mul]
  have bound (w : ℂ) (hw : w ∈ frontier U) : ‖F w‖ ≤ 128 := by
    have h := hcont.frontier_preimage_subset _ hw
    rw [frontier_Icc (by norm_num : (1:ℝ)/32 ≤ 1/8), Set.mem_preimage,
      Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rw [eq]
    rcases h with h | h
    · change ‖w - c‖ = 1/32 at h
      rw [h, show ((8:ℝ)*(1/32))⁻¹ = 2^2 by norm_num, ← pow_mul, mul_comm 2 e]
      exact inner w h.le
    · change ‖w - c‖ = 1/8 at h
      rw [h, show ((8:ℝ)*(1/8))⁻¹ = 1 by norm_num, one_pow, one_mul]
      exact outer w h.le
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hd bound
    (z := z) (subset_closure (show z ∈ U from ⟨(not_le.mp hi).le, hz.trans (by norm_num)⟩))
  rw [eq] at h
  refine le_trans ?_ h
  have pos : 0 < ‖z - c‖ := by linarith
  have hle : 2 ≤ (8 * ‖z - c‖)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hle e) (norm_nonneg _)

/-- Walk from the pole in steps of length at most 1/32. Each doubling of the
disk radius allows us to move its center by the original radius. -/
private theorem propagate_disk
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ z : ℂ, ‖z - (x : ℂ)‖ ≤ 1/8 → ‖aeval z f‖ ≤ 128)
    (k e : ℕ)
    (h : ∀ z : ℂ, ‖z - 1‖ ≤ 1/32 → (2 : ℝ)^(e * 2^k) * ‖aeval z f‖ ≤ 128)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hd : 1 - x ≤ k / 32)
    (z : ℂ) (hz : ‖z - (x : ℂ)‖ ≤ 1/32) : (2 : ℝ)^e * ‖aeval z f‖ ≤ 128 := by
  induction k generalizing x z e with
  | zero =>
    have hx1 : x = 1 := by push_cast at hd; linarith [hx.2]
    subst x
    simpa using h z (by simpa using hz)
  | succ k ih =>
    let y := min 1 (x + 1/32)
    have hy : y ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_min (by norm_num) (by linarith [hx.1]), min_le_left _ _⟩
    have hyk : 1 - y ≤ k / 32 := by
      push_cast at hd
      unfold y
      rw [sub_le_comm]
      exact le_min (by linarith [(Nat.cast_nonneg (α := ℝ) k)]) (by linarith)
    have hxy : ‖(x : ℂ) - (y : ℂ)‖ ≤ 1/32 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h₁ := min_le_right (1 : ℝ) (x + 1/32)
      have h₂ : x ≤ y := le_min hx.2 (by linarith)
      unfold y at *
      constructor <;> linarith
    rw [pow_succ', ← mul_assoc] at h
    apply double_disk (hf y hy) (ih (e*2) h y hy hyk)
    have ht := dist_triangle z (x : ℂ) (y : ℂ)
    simp only [dist_eq_norm] at ht
    linarith

/-- When all low coefficients are small, the Cauchy bound on the remaining
terms gives a single summable majorant after multiplication by 2^m. -/
private theorem small_disk_of_coeff {p : ℝ[X]} {m : ℕ}
    (low : ∀ i ≤ m, (2 : ℝ)^m * |p.coeff i| < 1)
    (high : ∀ i, |p.coeff i| ≤ 128 * (8 : ℝ)^i)
    (z : ℂ) (hz : ‖z‖ ≤ 1/32) : (2 : ℝ)^m * ‖aeval z p‖ ≤ 256 := by
  have term (i : ℕ) : (2 : ℝ)^m * |p.coeff i| * ‖z‖^i ≤ 128 * (1/2 : ℝ)^i := by
    rcases le_total i m with h | h
    · have hl : (2 : ℝ)^m * |p.coeff i| ≤ 128 := (low i h).le.trans (by norm_num)
      gcongr
      linarith
    calc
      _ ≤ (2 : ℝ)^i * (128 * 8^i) * (1/32)^i := by
        gcongr
        · norm_num
        · exact high i
      _ = 128 * (1/2 : ℝ)^i := by
        rw [mul_left_comm, mul_assoc, ← mul_pow, ← mul_pow]
        norm_num
  rw [aeval_eq_sum_range]
  calc
    _ ≤ (2 : ℝ)^m * ∑ i ∈ range (p.natDegree + 1), ‖p.coeff i • z^i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ i ∈ range (p.natDegree + 1), 128 * (1/2 : ℝ)^i := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, norm_pow, ← mul_assoc]
      exact term i
    _ ≤ 256 := by rw [← Finset.mul_sum]; linarith [sum_geometric_two_le (p.natDegree + 1)]

/-- A real lower bound anywhere on the interval forces a moderately large
Taylor coefficient at the pole. All coefficients obey the disk estimate. -/
theorem exists_large_pole_coeff {n m : ℕ}
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ z : ℂ, ‖z - (x : ℂ)‖ ≤ 1/8 → ‖aeval z f‖ ≤ 128)
    (hl : ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ (2 : ℝ)^(8*n) * |f.eval x|)
    (hn : 4 ≤ n) (hm : m = 2^68 * n) :
    (∃ i ≤ m, 1 ≤ (2 : ℝ)^m * |(f.comp (1-X)).coeff i|) ∧
      ∀ j, |(f.comp (1-X)).coeff j| ≤ 128 * (8 : ℝ)^j := by
  have hp (z : ℂ) (hz : ‖z‖ = 1/8) : ‖aeval z (f.comp (1-X))‖ ≤ 128 := by
    rw [aeval_comp, map_sub, map_one, aeval_X]
    apply hf 1 (by norm_num)
    rw [Complex.ofReal_one, sub_right_comm, sub_self, zero_sub, norm_neg, hz]
  have high (j : ℕ) : |(f.comp (1-X)).coeff j| ≤ 128 * (8 : ℝ)^j := by
    have h := abs_coeff_mul_pow_le (by norm_num : (0 : ℝ) < 1/8) hp j
    rwa [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  refine ⟨?_, high⟩
  by_contra! low
  have budget : (8*n+8) * 2^64 + 1 ≤ m := by omega
  have pole (z : ℂ) (hz : ‖z - 1‖ ≤ 1/32) :
      (2 : ℝ)^((8*n+8) * 2^64) * ‖aeval z f‖ ≤ 128 := by
    have h := small_disk_of_coeff low high (1-z) (by rwa [norm_sub_rev])
    rw [aeval_comp, map_sub, map_one, aeval_X, sub_sub_cancel] at h
    have half : (2 : ℝ)^((8*n+8) * 2^64 + 1) * ‖aeval z f‖ ≤ 256 :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) budget)
        (norm_nonneg _)) h
    rw [pow_succ', mul_assoc] at half
    apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
    exact half.trans_eq (by norm_num)
  obtain ⟨x, hx, h⟩ := hl
  have small := propagate_disk hf 64 (8*n+8) pole x hx
    (by norm_num; linarith [hx.1]) x (by norm_num)
  rw [norm_aeval_real, pow_add] at small
  linarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
