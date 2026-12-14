import Mhd.Frontiers.RankOneKypMomentSplitPriceMove

/-! Price bounds at fixed and moving transverse ratios. -/

namespace Mhd.RankOneKypMomentRigidity.SplitSeed

/-- Keep the seed prices and move the transverse compression with t. -/
noncomputable def thaw (c : RankOneKypCollisionBase.Root) (t : ℝ) : SplitSeed :=
  { SplitSeed.anchor c with t₀ := t }

end Mhd.RankOneKypMomentRigidity.SplitSeed

namespace Mhd.RankOneKypMomentRigidity.Moments

open RankOneKypCollisionBase Survivors Split.Price
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {β ρ : ℝ}

private theorem directions_cap (c : Root) :
    let w := SplitSeed.anchor c
    w.x₁^2 ≤ 1 ∧ w.y^2 ≤ 1 := by
  have hw := c.W_pos
  have hz := c.z_pos
  have hx : (SplitSeed.anchor c).x₁ = 15*c.z/(4*c.W) := by
    simp only [SplitSeed.anchor, SplitSeed.x₁, collision]
    field_simp
  have hy : (SplitSeed.anchor c).y = 15*c.y/(4*c.W) := by
    simp only [SplitSeed.anchor, SplitSeed.y, collision]
    field_simp
  have hd : 0 < 4*c.W := by positivity
  intro w
  unfold w
  rw [hx,hy]
  refine ⟨pow_le_one₀ (by positivity) ((div_le_one hd).mpr ?_), ?_⟩
  · linarith only [c.W_bounds.1,c.z_bounds.2]
  · rw [← neg_sq, ← neg_div]
    apply pow_le_one₀ (div_nonneg (by linarith only [c.y_neg]) hd.le)
    apply (div_le_one hd).mpr
    linarith only [c.W_bounds.1,c.y_bounds.1]

private theorem fixed_pay {w : SplitSeed} (hd : w.d.Enclosed)
    (h : s.Nine β ρ w.t₀) (hb : 0 < β) :
    s.residual w β 1 w.t₀ ≤ -(s.tau β w.t₀ / 5) := by
  have h₁ : s.Nine β 1 w.t₀ :=
    ⟨h.lower, h.lower.left, h.lower.right, h.y14, h.y23, h.y14, h.y23, h.first, h.second⟩
  have hp : s.tau β w.t₀ / 5 ≤ s.psi w β 1 w.t₀ := by
    apply le_add_of_le_of_nonneg _ (h.lower.mixed_nonneg w)
    apply le_add_of_le_of_nonneg _ (Split.plane_nonneg h.lower.right)
    apply le_add_of_le_of_nonneg _ (div_nonneg (Split.plane_nonneg h.lower.left) (by norm_num))
    exact le_add_of_le_of_nonneg (schur_pay h.lower hb hd) (h₁.y_nonneg w)
  have hw : w.Valid w.t₀ (1/25) := SplitSeed.valid_of_enclosed hd (by norm_num) (by norm_num)
  have hg := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw.first h.first)
    (mul_nonpos_of_nonpos_of_nonneg hw.second h.second)
  simpa only [residual, zero_sub] using sub_le_sub hg hp

/-- Compare the moving lower-endpoint certificate to its value at the original pivot. -/
theorem Nine.thaw_bound {t : ℝ} (c : Root) (h : s.Nine β ρ t)
    (ht : |t-c.w/c.z| ≤ 1/1000) (hl : 4*c.W^2/15 ≤ β) (hu : β ≤ 1) :
    s.residual (SplitSeed.thaw c t) (4*c.W^2/15) 1 t + s.tau β t/5 ≤ 50*(β-4*c.W^2/15) := by
  let w := SplitSeed.thaw c t
  have hd : w.d.Enclosed := (seed_valid c).2
  have hg : 3/5 ≤ 4*c.W^2/15 := by nlinarith only [c.W_bounds.1]
  obtain ⟨hx,hy⟩ := directions_cap c
  have hz : w.x₂^2 ≤ 1 := by
    obtain ⟨ha,hb⟩ := (seed_valid c).1.ratio
    obtain ⟨hh,hk⟩ := abs_le.mp ht
    have hs : t^2 ≤ 1 := pow_le_one₀ (by linarith only [ha,hh]) (by linarith only [hb,hk])
    have he : w.x₂ = t*w.x₁ := by
      change w.v * (t*w.p.Z) = t*(w.v*w.p.Z)
      ring
    rw [he,mul_pow]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans ((one_mul _).trans_le hx)
  have h₁ := fixed_pay hd h (by linarith only [hl,hg])
  have h₂ := psi_change (w := w) h.lower hd hl hg hu hx hz hy
  change s.residual w (4*c.W^2/15) 1 w.t₀ + s.tau β w.t₀/5 ≤ _
  unfold residual at h₁ ⊢
  linarith only [h₁,h₂]

/-- The lower endpoint alone pays for both error and expected trace. -/
theorem Nine.price_bound (c : Root) (h : s.Nine β ρ (c.w/c.z)) (hb : 0 < β) (hu : β ≤ 1) :
    error (shift s (collision c))/8 + s.tau β (c.w/c.z)/5 ≤ 50*(β-4*c.W^2/15) := by
  have hm := collision_pivot c hb h.lower h.first h.second h.y14 h.y23
  exact (add_le_add (s.anchor_lower c) le_rfl).trans (h.thaw_bound c (by norm_num) hm hu)

theorem price_denominator (hl : 1 ≤ ρ) (hu : ρ ≤ 1 + 1/20000000000) :
    240 - 181/10^10 ≤ 120*ρ*(7-5*ρ) := by
  have hh := mul_self_le_mul_self (sub_nonneg.mpr hl)
    (show ρ-1 ≤ 1/20000000000 by linarith only [hu])
  linarith only [hh,hu]

/-- Fixed t★ and a one-sided speed interval, at every positive price through C₊. -/
theorem Nine.price_exclusion (c : Root) (h : s.Nine β ρ (c.w/c.z)) (hb : 0 < β)
    (hl : 1 ≤ ρ) (hu : ρ ≤ 1 + 1/20000000000)
    (hc : 120*ρ*(7-5*ρ)*β ≤ 229268907503/10^9) :
    s.tau β (c.w/c.z) < 1/50000000 := by
  have hβ := (mul_le_mul_of_nonneg_right (price_denominator hl hu) hb.le).trans hc
  have h₁ := h.price_bound c hb (by linarith only [hβ])
  have h₂ := c.cost_bounds.1
  change 22926890750208923/10^14 < 32*c.W^2*1*(7-5*1) at h₂
  have h₃ : 0 ≤ error (shift s (collision c)) := by
    unfold error
    repeat' first | apply add_nonneg | exact real_inner_self_nonneg
  linarith only [h₁,h₂,h₃,hβ]

end
end Mhd.RankOneKypMomentRigidity.Moments
