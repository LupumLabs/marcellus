import Max.Hypotheses.Electrostatics.HarmonicJetGrid

/-! # Alternating Hessian signs at even first degree -/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

open Complex

variable {p q : ℕ}

theorem normSq_product_pos {u : V} (hy : u 1 ≠ 0) :
    0 < normSq (plane 0 1 u) * normSq (plane 1 2 u) := by
  apply mul_pos
  · apply normSq_pos.mpr
    intro h
    exact hy (by simpa [plane_apply] using congrArg Complex.im h)
  · apply normSq_pos.mpr
    intro h
    exact hy (by simpa [plane_apply] using congrArg Complex.re h)

theorem root_det (hp : 2 ≤ p) (hq : 2 ≤ q) (hadj : p + 1 = q ∨ q + 1 = p) (i : Label p q) :
    (hessian p q (root p q i)).det =
      (p - 1 : ℝ) * (q - 1 : ℝ) * (p - q : ℝ) * amplitude p q i ^ 3 * height p q i /
        (normSq (plane 0 1 (root p q i)) * normSq (plane 1 2 (root p q i))) := by
  apply (eq_div_iff (normSq_product_pos (u := root p q i) (height_ne hp hq i)).ne').mpr
  exact det_hessian_mul hp hq (first_root₁ p q i) (first_root₂ hp hq hadj i)

/-- Only the first label and the order of the degrees affect the sign. -/
theorem root_det_neg_iff (hp : 2 ≤ p) (hq : 2 ≤ q) (hadj : p + 1 = q ∨ q + 1 = p)
    (he : Even p) (i : Label p q) :
    (hessian p q (root p q i)).det < 0 ↔
      (p < q ∧ Even i.1.val) ∨ (q < p ∧ Odd i.1.val) := by
  let y := height p q i
  let M := amplitude p q i
  let c := (p - 1 : ℝ) * (q - 1 : ℝ) * M ^ 2 * (p / Real.sin (left i.1) ^ (p - 1)) * y ^ p
  have hy : y ≠ 0 := height_ne hp hq i
  have hM : M ≠ 0 := amplitude_ne hp hq i
  have hc : 0 < c := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    exact mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hp') (sub_pos.mpr hq'))
      (sq_pos_of_ne_zero hM)) (div_pos (by linarith) (pow_pos (sin_left_pos _) _))) (he.pow_pos hy)
  have e : (p - 1 : ℝ) * (q - 1 : ℝ) * (p - q : ℝ) * M ^ 3 * y =
      ((p - q : ℝ) * (-1) ^ i.1.val) * c := by
    have e₁ : y ^ p = y ^ (p - 1) * y := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p by omega)]
    have e₂ : M = (p * (-1 : ℝ) ^ i.1.val / Real.sin (left i.1) ^ (p - 1)) * y ^ (p - 1) := rfl
    unfold c
    rw [e₁, e₂]
    ring
  have hpos := normSq_product_pos (u := root p q i) hy
  rw [mul_lt_mul_iff_left₀ hpos |>.symm, zero_mul,
    det_hessian_mul hp hq (first_root₁ p q i) (first_root₂ hp hq hadj i)]
  change (p - 1 : ℝ) * (q - 1 : ℝ) * (p - q : ℝ) * M ^ 3 * y < 0 ↔ _
  rw [e, ← zero_mul c, mul_lt_mul_iff_left₀ hc]
  rcases Nat.even_or_odd i.1.val with h | h
  · simp [h.neg_one_pow, h, Nat.not_odd_iff_even.mpr h, sub_neg]
  · simp [h.neg_one_pow, h, Nat.not_even_iff_odd.mpr h]

end
end Max.Hypotheses.Electrostatics.HarmonicJet
