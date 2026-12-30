import Max.Hypotheses.PolyMax.Challenge.Gaps.Balance

/-! # Three radius classes indexed by pairs of sites

In an empty geometric annulus, a significant outer mass already
controls the radius by the ratio of two strengths. If there is no
such mass, use the signed inner charge and the outer field instead.
Every distance prefix can be indexed by its last site, including ties.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gaps

open Electrostatics Record Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x y : Space}

inductive Kind
  | distance
  | strength
  | residual
  deriving DecidableEq, Fintype

def Fits (L : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j i : Fin n) :
    Kind → Prop
  | .distance => ‖x-p j‖ ≤ factor n L * ‖p j-p i‖ ∧ ‖p j-p i‖ ≤ 2 * ‖x-p j‖
  | .strength => 2 * ‖x-p j‖ ≤ ‖p j-p i‖ ∧ mass p q x j ≤ factor n L * mass p q x i ∧
      mass p q x i ≤ mass p q x j
  | .residual =>
    let s := core p j ‖p j-p i‖
    0 < |net q s| ∧ |net q s| ≤ 2 * ‖outer p q j s‖ * ‖x-p j‖^2 ∧
      2 * ‖outer p q j s‖ * ‖x-p j‖^2 ≤ 3 * |net q s|

theorem prefix_site (p : Fin n → Space) (j : Fin n) {r : ℝ} (pos : 0 ≤ r) :
    ∃ i, core p j r = core p j ‖p j-p i‖ := by
  have nonempty : (core p j r).Nonempty := ⟨j,by simp [core,pos]⟩
  obtain ⟨i,hi,big⟩ := exists_max_image _ (fun i => ‖p j-p i‖) nonempty
  refine ⟨i,filter_congr fun l hl => ⟨fun le => big l (mem_filter.mpr ⟨hl,le⟩),
    fun le => le.trans (mem_filter.mp hi).2⟩⟩

theorem classify (active : q j ≠ 0) (hx : Equilibrium p q x) (pk : Peak L p q x j) :
    ∃ i k, Fits L p q x j i k := by
  by_cases geom : ∃ i, Fits L p q x j i .distance
  · exact ⟨_,_,geom.choose_spec⟩
  by_cases strong : ∃ i, Fits L p q x j i .strength
  · exact ⟨_,_,strong.choose_spec⟩
  have inside (i) (hi : i ∈ core p j ‖x-p j‖) : factor n L * ‖p j-p i‖ ≤ ‖x-p j‖ := by
    apply le_of_not_gt
    intro h
    exact geom ⟨i,h.le,(mem_filter.mp hi).2.trans (by linarith [norm_nonneg (x-p j)])⟩
  have outside (i) (hi : i ∉ core p j ‖x-p j‖) : factor n L * mass p q x i ≤ mass p q x j := by
    have far : ‖x-p j‖ ≤ ‖p j-p i‖ :=
      le_of_not_gt fun lt => hi (mem_filter.mpr ⟨mem_univ _,lt.le⟩)
    have far' : 2 * ‖x-p j‖ ≤ ‖p j-p i‖ := by
      apply le_of_not_gt
      exact fun lt => geom ⟨i,far.trans (le_mul_of_one_le_left (norm_nonneg _) factor_ge),lt.le⟩
    exact le_of_not_gt fun lt => strong ⟨i,far',lt.le,pk.big i⟩
  obtain ⟨i,eq⟩ := prefix_site p j (norm_nonneg (x-p j))
  have live : 0 < |net q (core p j ‖x-p j‖)| := pos_of_mul_pos_right
    ((abs_pos.mpr active).trans_le pk.live) (by positivity)
  refine ⟨i,.residual,?_⟩
  rw [Fits,← eq]
  exact ⟨live,balance hx pk inside outside⟩

private theorem distance_ratio (small : 2 * ‖x-p j‖ ≤ ‖p j-p i‖)
    (small' : 2 * ‖y-p j‖ ≤ ‖p j-p i‖) : ‖x-p i‖ ≤ 4 * ‖y-p i‖ := by
  have h₁ := norm_add_le (x-p j) (p j-p i)
  have h₂ := norm_sub_le (y-p i) (y-p j)
  rw [sub_add_sub_cancel] at h₁
  rw [show y-p i-(y-p j) = p j-p i by abel] at h₂
  linarith [norm_nonneg (y-p i)]

private theorem strength_ratio (live : q i ≠ 0) (hx : ∀ k, x ≠ p k) (hy : ∀ k, y ≠ p k)
    (h : Fits L p q x j i .strength) (g : Fits L p q y j i .strength) :
    ‖x-p j‖ ≤ 4 * factor n L * ‖y-p j‖ := by
  have dx (k) := norm_pos_iff.mpr (sub_ne_zero.mpr (hx k))
  have dy (k) := norm_pos_iff.mpr (sub_ne_zero.mpr (hy k))
  have first := h.2.2
  have second := g.2.1
  unfold mass at first second
  rw [div_le_div_iff₀ (pow_pos (dx _) _) (pow_pos (dx _) _)] at first
  rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos (dy _) _) (pow_pos (dy _) _)] at second
  have hf := factor_pos (n := n) (L := L)
  refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    (le_of_mul_le_mul_left ?_ (abs_pos.mpr live))
  calc
    _ ≤ |q j| * ‖x-p i‖^3 := first
    _ ≤ |q j| * (4 * ‖y-p i‖)^3 := by gcongr; exact distance_ratio h.1 g.1
    _ = 4^3 * (|q j| * ‖y-p i‖^3) := by ring
    _ ≤ 4^3 * (factor n L * |q i| * ‖y-p j‖^3) := by gcongr
    _ ≤ 4^3 * ((factor n L)^3 * |q i| * ‖y-p j‖^3) := by
      gcongr
      exact le_self_pow₀ factor_ge (by decide)
    _ = _ := by ring

private theorem residual_ratio {a b u v : ℝ} (pos : 0 < a) (nn : 0 ≤ v)
    (lo : a ≤ 2*b*v^2) (hi : 2*b*u^2 ≤ 3*a) : u ≤ 2*v := by
  have live := pos_of_mul_pos_left (pos.trans_le lo) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ live
  nlinarith only [pos,lo,hi]

/-- Any two radii carrying the same three labels differ by at most
the displayed factor, independent of the strength ratios. -/
theorem Fits.compare {k : Kind} (h : Fits L p q x j i k) (g : Fits L p q y j i k)
    (live : q i ≠ 0) (hx : ∀ l, x ≠ p l) (hy : ∀ l, y ≠ p l) :
    ‖x-p j‖ ≤ 4 * factor n L * ‖y-p j‖ := by
  have hf := factor_pos (n := n) (L := L)
  cases k with
  | distance =>
    refine h.1.trans ((mul_le_mul_of_nonneg_left g.2 hf.le).trans ?_)
    nlinarith only [mul_nonneg hf.le (norm_nonneg (y-p j))]
  | strength => exact strength_ratio live hx hy h g
  | residual =>
    refine (residual_ratio h.1 (norm_nonneg (y-p j)) g.2.1 h.2.2).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [factor_ge (n := n) (L := L)]) (norm_nonneg _)

end
end Max.Hypotheses.PolyMax.Challenge.Gaps
