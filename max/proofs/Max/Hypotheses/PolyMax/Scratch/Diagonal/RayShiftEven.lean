import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSigned

/-! # A quadratic bound uniform in the continuous grid parameter

Keep the whole compact interval of admissible quartic shifts.
An even response vanishing at spacing zero has no linear term.
Two applications of the one-variable mean value theorem suffice
after bounding the second spacing derivative on the compact box.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftEven

open Filter Topology Set RayShiftFrame
set_option autoImplicit false
noncomputable section

abbrev Pair := ℝ × ℝ

def slope (g : Pair → ℝ) (z : Pair) := fderiv ℝ g z (0,1)

theorem rate {g : Pair → ℝ} {β t : ℝ} (reg : DifferentiableAt ℝ g (β,t)) :
    HasDerivAt (fun s => g (β,s)) (slope g (β,t)) t := by
  have path : HasDerivAt (fun s => (β,s)) ((0,1) : Pair) t :=
    (hasDerivAt_const t β).prodMk (hasDerivAt_id' t)
  exact reg.hasFDerivAt.comp_hasDerivAt t path

theorem zero {g : ℝ → ℝ} {a : ℝ} (even : ∀ s, g (-s) = g s)
    (reg : HasDerivAt g a 0) : a = 0 := by
  have h : HasDerivAt (fun s => g (-s)) (a * -1) 0 :=
    reg.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (neg_zero.symm)
  simp only [even] at h
  linarith only [reg.unique h]

theorem quadratic {g : Pair → ℝ}
    (reg : ∀ z : Pair, RayShiftFrame.Small z.1 → ContDiffAt ℝ 2 g z)
    (even : ∀ β t, g (β,-t) = g (β,t)) (nil : ∀ β, RayShiftFrame.Small β → g (β,0) = 0) :
    ∃ C > (0:ℝ), ∀ β, RayShiftFrame.Small β → ∀ t : ℝ, 0 < t → t ≤ 1 → |g (β,t)| ≤ C*t^2 := by
  let box := Icc (0:ℝ) (1/256) ×ˢ Icc (0:ℝ) 1
  have one (z : Pair) (sm : RayShiftFrame.Small z.1) : ContDiffAt ℝ 1 (slope g) z :=
    ((reg z sm).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have two (z : Pair) (sm : RayShiftFrame.Small z.1) : ContDiffAt ℝ 0 (slope (slope g)) z :=
    ((one z sm).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have ct : ContinuousOn (slope (slope g)) box :=
    fun z hz => (two z hz.1).continuousAt.continuousWithinAt
  obtain ⟨M,high⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ct
  refine ⟨|M|+1,by positivity,?_⟩
  intro β sm t tp t1
  let f (s : ℝ) := g (β,s)
  let d (s : ℝ) := slope g (β,s)
  let a (s : ℝ) := slope (slope g) (β,s)
  have fd (s) : HasDerivAt f (d s) s :=
    rate ((reg (β,s) sm).differentiableAt (by norm_num))
  have da (s) : HasDerivAt d (a s) s :=
    rate ((one (β,s) sm).differentiableAt (by norm_num))
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f d tp
    (fun s _ => (fd s).continuousAt.continuousWithinAt) (fun s _ => fd s)
  obtain ⟨u,hu,j⟩ := exists_hasDerivAt_eq_slope d a hs.1
    (fun s _ => (da s).continuousAt.continuousWithinAt) (fun s _ => da s)
  have dn : d 0 = 0 := zero (even β) (fd 0)
  have fn : f 0 = 0 := nil β sm
  rw [fn,sub_zero,sub_zero,eq_div_iff tp.ne'] at e
  rw [dn,sub_zero,sub_zero,eq_div_iff hs.1.ne'] at j
  change |f t| ≤ _
  rw [← e,← j,abs_mul,abs_mul,abs_of_pos hs.1,abs_of_pos tp,sq,← mul_assoc]
  have cap : |a u| ≤ |M|+1 := by
    rw [← Real.norm_eq_abs]
    exact (high (β,u) ⟨sm,hu.1.le,hu.2.le.trans (hs.2.le.trans t1)⟩).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact mul_le_mul_of_nonneg_right (mul_le_mul cap hs.2.le hs.1.le (by positivity)) tp.le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftEven
