import Max.Hypotheses.PolyMax.Sheet.Packing.Metric

/-! # Packing at every distance scale in one unit ball

With r the least softened distance, send each displacement y to y/(r+d).
The image separation from any other label controls the product of the two
ratios in the test, up to an absolute factor. Only the nearest label needs
to be set aside.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {t r : ℝ}

/-- The compressed position centered at the observation point. -/
def shrink (p : Fin n → Space) (t : ℝ) (x : Space) (r : ℝ) (i : Fin n) : Space :=
  (r + d p t x i)⁻¹ • (p i - x)

private theorem shrink_norm (ht : 0 < t) (hr : 0 < r) (i : Fin n) :
    ‖shrink p t x r i‖ ≤ d p t x i / (r + d p t x i) := by
  have di := d_pos (p := p) (x := x) ht i
  rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div,
    ← dist_eq_norm, dist_comm]
  exact div_le_div_of_nonneg_right (d_dist ht i) (by positivity)

theorem shrink_le_one (ht : 0 < t) (hr : 0 < r) (i : Fin n) :
    ‖shrink p t x r i‖ ≤ 1 := by
  have di := d_pos (p := p) (x := x) ht i
  exact (shrink_norm ht hr i).trans ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left hr.le))

private theorem shrink_mul (ht : 0 < t) (hr : 0 < r) (i : Fin n) :
    (r + d p t x i) • shrink p t x r i = p i - x := by
  have di := d_pos (p := p) (x := x) ht i
  exact smul_inv_smul₀ (by positivity : r + d p t x i ≠ 0) _

private theorem shrink_lower (ht : 0 < t) (hr : 0 < r) (i j : Fin n) :
    dist (p i) (p j) * r ≤
      (r + d p t x i) * (r + d p t x j) * dist (shrink p t x r i) (shrink p t x r j) := by
  let y := shrink p t x r
  let a := d p t x
  have ha (l) : 0 < a l := d_pos ht l
  have diff : |a i - a j| ≤ dist (p i) (p j) := by
    have h₁ : a i ≤ a j + dist (p i) (p j) := d_triangle ht _ _
    have h₂ : a j ≤ a i + dist (p j) (p i) := d_triangle ht _ _
    rw [dist_comm] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have eq : p i - p j = (r + a i) • (y i - y j) + (a i - a j) • y j := by
    have h (l) : (r + a l) • y l = p l - x := shrink_mul ht hr _
    rw [smul_sub, h, sub_smul, add_smul, ← add_sub_assoc]
    have hj := h j
    rw [add_smul] at hj
    rw [← sub_sub_sub_cancel_right (p i) (p j) x, ← hj]
    abel
  have h := norm_add_le ((r + a i) • (y i - y j)) ((a i - a j) • y j)
  rw [← eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (add_pos hr (ha i)), ← dist_eq_norm, ← dist_eq_norm] at h
  have h' := mul_le_mul diff (show ‖y j‖ ≤ a j / (r + a j) from shrink_norm ht hr _)
    (norm_nonneg _) dist_nonneg
  have h'' := h.trans (add_le_add_right h' ((r + a i) * dist (y i) (y j)))
  have pos := add_pos hr (ha j)
  rw [← mul_div_assoc, ← sub_le_iff_le_add'] at h''
  have bd := (le_div_iff₀ pos).mp h''
  change dist (p i) (p j) * r ≤ (r + a i) * (r + a j) * dist (y i) (y j)
  linarith only [bd]

/-- A nearest-neighbor separation ρ at i controls its compressed radius
against every other label. -/
theorem shrink_sep (ht : 0 < t) (hr : 0 < r) (low : ∀ i, r ≤ d p t x i)
    (i j : Fin n) {ρ : ℝ} (nn : 0 ≤ ρ) (near : ρ ≤ dist (p i) (p j))
    (small : ρ ≤ 2 * d p t x i) :
    ρ / d p t x i * (r / d p t x i) / 16 ≤
      dist (shrink p t x r i) (shrink p t x r j) / 2 := by
  let D := dist (p i) (p j)
  let a := d p t x
  let z := dist (shrink p t x r i) (shrink p t x r j)
  have hi : 0 < a i := d_pos ht _
  have hp : 0 ≤ D := dist_nonneg
  have hz : 0 ≤ z := dist_nonneg
  have tri : a j ≤ a i + D := by
    simpa [a, D, dist_comm] using (d_triangle (x := x) (p := p) ht j i)
  have b₁ : ρ * (r + a j) ≤ 4 * a i * D := by
    have h : ρ * (r + a j) ≤ ρ * (2 * a i + D) :=
      mul_le_mul_of_nonneg_left (by linarith [show r ≤ a i from low i]) nn
    have h₁ := mul_le_mul_of_nonneg_right (show ρ ≤ D from near) hi.le
    have h₂ := mul_le_mul_of_nonneg_right (show ρ ≤ 2 * a i from small) hp
    linarith only [h, h₁, h₂]
  have b₂ : ρ * (r + a i) * (r + a j) ≤ 8 * a i ^ 2 * D := by
    have h₁ := mul_le_mul_of_nonneg_right (show r + a i ≤ 2 * a i by
      linarith [show r ≤ a i from low i]) (mul_nonneg nn (add_pos hr (show 0 < a j from d_pos ht j)).le)
    have h₂ := mul_le_mul_of_nonneg_left b₁ hi.le
    linarith only [h₁, h₂]
  have base : D * r ≤ (r + a i) * (r + a j) * z := shrink_lower ht hr _ _
  change ρ / a i * (r / a i) / 16 ≤ z / 2
  rcases hp.eq_or_lt with hD | hD
  · have : ρ = 0 := by linarith [show ρ ≤ D from near]
    simp [this]
    positivity
  field_simp
  apply le_of_mul_le_mul_right _ hD
  linarith only [mul_le_mul_of_nonneg_left base nn, mul_le_mul_of_nonneg_right b₂ hz]

end
end Max.Hypotheses.PolyMax.Sheet.Packing
