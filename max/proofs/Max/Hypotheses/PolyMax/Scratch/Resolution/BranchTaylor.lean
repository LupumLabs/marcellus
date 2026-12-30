import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchMoment

/-! # Integrating a directional moment inequality

Two applications of the mean value theorem give the lower quadratic
remainder including the factor one half. Because the moment is even in
the chord direction, a lower bound on two forward directions suffices
for a fold on the full double cone.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchTaylor

open Electrostatics SplitScale BranchCone BranchFold BranchMoment Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem scalar (f g h : ℝ → ℝ) {b : ℝ}
    (first : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (second : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (h t) t)
    (low : ∀ t ∈ Icc (0:ℝ) 1, 2*b ≤ h t) : b ≤ f 1 - f 0 - g 0 := by
  let F (t : ℝ) := f t - g 0 * t - b * t^2
  let G (t : ℝ) := g t - g 0 - 2*b*t
  have fd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (G t) t := by
    have id := hasDerivAt_id' t
    apply (((first t ht).sub (id.const_mul (g 0))).sub
      ((id.fun_pow 2).const_mul b)).congr_deriv
    unfold G
    norm_num
    ring
  have gd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt G (h t - 2*b) t := by
    simpa only [mul_one] using!
      (((second t ht).sub_const (g 0)).sub ((hasDerivAt_id' t).const_mul (2*b)))
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun z hz => (fd z hz).continuousAt.continuousWithinAt)
    (fun z hz => fd z (Ioo_subset_Icc_self hz))
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2.le
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope G (fun z => h z - 2*b) ht.1
    (fun z hz => (gd z (sub hz)).continuousAt.continuousWithinAt)
    (fun z hz => gd z (sub (Ioo_subset_Icc_self hz)))
  have sign := sub_nonneg.mpr (low u (sub (Ioo_subset_Icc_self hu)))
  rw [e] at sign
  have mono : 0 ≤ G t - G 0 := by
    simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr ht.1)).mp sign
  rw [show G 0 = 0 by simp [G],sub_zero,eq] at mono
  simp [F] at mono
  linarith

variable {n L d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y z e v : Space} {κ b : ℝ}

theorem even (p : Fin n → Space) (q : Fin n → ℝ) (x v w : Space) :
    moment p q x (-v) w = moment p q x v w := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [angular,inner_neg_right,norm_neg]
  ring

theorem chord (off : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, y+t • (z-y) ≠ p i)
    (low : ∀ t ∈ Icc (0:ℝ) 1, 2*b ≤ moment p q (y+t • (z-y)) (z-y) v) :
    b ≤ ⟪v,field p q z - field p q y - fderiv ℝ (field p q) y (z-y)⟫ := by
  have h := scalar (fun t => ⟪v,field p q (y+t • (z-y))⟫)
    (fun t => first p q (y+t • (z-y)) (z-y) v)
    (fun t => moment p q (y+t • (z-y)) (z-y) v)
    (fun _ ht => derivative (off _ ht) q v) (fun _ ht => second (off _ ht) q v) low
  have hy := off 0 (left_mem_Icc.mpr zero_le_one)
  simp only [one_smul,zero_smul,add_zero,add_sub_cancel] at h hy
  rw [inner_sub_right,inner_sub_right,← first_eq hy]
  exact h

variable [NeZero n]

/-- A mixed-moment inequality on the forward cone implies the quantitative fold. -/
theorem fold (off : ∀ i, x ≠ p i)
    (low : ∀ y, dist x y ≤ reach p x (L+d) → ∀ u v, Forward e d u → Forward e d v →
      2 * (κ * ‖v‖ * ‖u‖^2) ≤ moment p q y u v) :
    Fold p q x e L d κ := by
  intro y z v hy hz hv dir
  have close (t) (ht : t ∈ Icc (0:ℝ) 1) : dist x (y+t • (z-y)) ≤ reach p x (L+d) := by
    have mem : y+t • (z-y) ∈ segment ℝ y z := by
      rw [segment_eq_image']
      exact ⟨t,ht,rfl⟩
    rw [dist_comm,← Metric.mem_closedBall]
    exact (convex_closedBall x _).segment_subset
      (by rwa [Metric.mem_closedBall,dist_comm]) (by rwa [Metric.mem_closedBall,dist_comm]) mem
  refine chord (fun t ht => off_near off (show dist x (y+t • (z-y)) ≤
    2 * reach p x (L+d) by linarith [close t ht,reach_pos off (L+d)])) ?_
  intro t ht
  rcases dir with h | h
  · exact low _ (close _ ht) _ _ h hv
  have le := low _ (close _ ht) _ _ h hv
  rwa [← neg_sub z y,norm_neg,even] at le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchTaylor
