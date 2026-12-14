import Navier.HangingFaceFlux.RepairContract.TargetGap.Moments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An elementary square Poincaré bound. Subtracting the integral along the diagonal
fixes the additive constant and keeps the estimate linear in the potential. -/

open Set MeasureTheory

namespace Navier.HangingFaceFlux.RepairContract.TargetGap

open FrozenTrace (gradient Square)

noncomputable section

private def avg (f : ℝ → ℝ) : ℝ := ∫ t : ℝ in 0..1, f t
private theorem avg_const (a : ℝ) : avg (fun _ => a) = a := by simp [avg]
private theorem avg_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x+g x) = avg f + avg g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
private theorem avg_scale (a : ℝ) (f : ℝ → ℝ) : avg (fun x => a*f x) = a*avg f :=
  intervalIntegral.integral_const_mul _ _
private theorem avg_const_sub (a : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    avg (fun x => a-f x) = a-avg f := by
  unfold avg
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
  simp
private theorem avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc 0 1, f t ≤ g t) : avg f ≤ avg g :=
  intervalIntegral.integral_mono_on (by norm_num) (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h

private theorem avg_square (f : ℝ → ℝ) (hf : Continuous f) : (avg f)^2 ≤ avg (fun t => (f t)^2) := by
  have h := avg_mono (f := fun t => 2*avg f * f t + (-(avg f)^2)) (g := fun t => (f t)^2)
    (by fun_prop) (hf.pow 2) (fun t _ => by nlinarith [sq_nonneg (f t - avg f)])
  rw [avg_add _ _ (by fun_prop) continuous_const, avg_scale, avg_const] at h
  linarith

private theorem oscillation {f d : ℝ → ℝ} (hd : Continuous d) (der : ∀ r, HasDerivAt f (d r) r)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : (f s-f t)^2 ≤ avg (fun x => d x^2) := by
  have ordered (a b : ℝ) (ha : (0:ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      |f b-f a| ≤ avg (fun x => |d x|) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (hd.intervalIntegrable _ _)]
    exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_interval ha hab hb (.of_forall (fun x => abs_nonneg (d x)))
        (hd.abs.intervalIntegrable _ _))
  have absBound : |f s-f t| ≤ avg (fun x => |d x|) := by
    rcases le_total t s with h | h
    · exact ordered _ _ ht.1 h hs.2
    · rw [abs_sub_comm]; exact ordered _ _ hs.1 h ht.2
  have sqBound := pow_le_pow_left₀ (abs_nonneg _) absBound 2
  have cs := avg_square _ hd.abs
  simpa only [sq_abs] using sqBound.trans cs

/-- Linear choice of the additive constant of a continuous scalar on the unit square. -/
def diagonalMean (u : ℂ → ℝ) : ℝ := avg (fun t => u ⟨t,t⟩)

private theorem axes (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun t => u ⟨t,y⟩) (gradient u ⟨x,y⟩).re x ∧
    HasDerivAt (fun t => u ⟨x,t⟩) (gradient u ⟨x,y⟩).im y := by
  have hx : HasDerivAt (fun t : ℝ => (⟨t,y⟩ : ℂ)) 1 x := by
    convert Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)) using 1 <;> rfl
  have hy : HasDerivAt (fun t : ℝ => (⟨x,t⟩ : ℂ)) Complex.I y := by
    convert Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)) using 1 <;> rfl
  exact ⟨(hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x hx,
         (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hy⟩

private theorem cont_gradient (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) : Continuous (gradient u) := by
  have h := hu.continuous_fderiv (by norm_num)
  change Continuous (fun z => Complex.equivRealProdCLM.symm (fderiv ℝ u z 1, fderiv ℝ u z Complex.I))
  fun_prop

private theorem cont_avg {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry) :
    Continuous (fun x => avg (F x)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1

private theorem square_iterated (F : ℂ → ℝ) (hF : Continuous F) :
    (∫ z in unitSquare.cell, F z) = avg (fun y => avg (fun x => F ⟨x,y⟩)) ∧
    (∫ z in unitSquare.cell, F z) = avg (fun x => avg (fun y => F ⟨x,y⟩)) := by
  let f := fun p : ℝ × ℝ => F ⟨p.1,p.2⟩
  have hf : Continuous f := hF.comp Complex.equivRealProdCLM.symm.continuous
  have h := (hf.continuousOn.integrableOn_compact (μ := volume.prod volume)
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  change Integrable f (volume.restrict (Ioc 0 1 ×ˢ Ioc 0 1)) at h
  have cell : unitSquare.cell = Ioc 0 1 ×ℂ Ioc 0 1 := by
    norm_num [unitSquare, Square.cell, Square.right, Square.top]
  rw [cell, RectGrid.integral_reProdIm_eq_prod]
  change (∫ p in Ioc 0 1 ×ˢ Ioc 0 1, f p ∂volume.prod volume) = _ ∧ _
  simp only [avg, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [← Measure.prod_restrict]
  change Integrable f ((volume.prod volume).restrict _) at h
  rw [← Measure.prod_restrict] at h
  refine ⟨integral_prod_symm f h, ?_⟩
  change (∫ p in Ioc 0 1 ×ˢ Ioc 0 1, f p ∂volume.prod volume) = _
  rw [← Measure.prod_restrict]
  exact integral_prod f h

theorem centered_bound (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    (∫ z in unitSquare.cell, (u z-diagonalMean u)^2) ≤ 4*∫ z in unitSquare.cell, ‖gradient u z‖^2 := by
  let G : ℂ → ℝ := fun z => ‖gradient u z‖^2
  have hg : Continuous G := (cont_gradient u hu).norm.pow 2
  let X := fun y => avg (fun x => G ⟨x,y⟩)
  let Y := fun x => avg (fun y => G ⟨x,y⟩)
  have mk : Continuous (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) := Complex.equivRealProdCLM.symm.continuous
  have mkX (x : ℝ) : Continuous (fun y : ℝ => (⟨x,y⟩ : ℂ)) := mk.comp (continuous_const.prodMk continuous_id)
  have mkY (y : ℝ) : Continuous (fun x : ℝ => (⟨x,y⟩ : ℂ)) := mk.comp (continuous_id.prodMk continuous_const)
  have mkD : Continuous (fun t : ℝ => (⟨t,t⟩ : ℂ)) := mk.comp (continuous_id.prodMk continuous_id)
  have hX : Continuous X := cont_avg ((hg.comp mk).comp continuous_swap)
  have hY : Continuous Y := cont_avg (hg.comp mk)
  have gx (x y t : ℝ) (hx : x ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      (u ⟨x,y⟩-u ⟨t,y⟩)^2 ≤ X y := by
    have hc := Complex.continuous_re.comp ((cont_gradient u hu).comp (mkY y))
    apply (oscillation hc (fun r => (axes u hu r y).1) hx ht).trans
    apply avg_mono (hc.pow 2) (hg.comp (mkY y))
    intro r _
    dsimp [G]
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (gradient u ⟨r,y⟩).im]
  have gy (t y : ℝ) (hy : y ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      (u ⟨t,y⟩-u ⟨t,t⟩)^2 ≤ Y t := by
    have hc := Complex.continuous_im.comp ((cont_gradient u hu).comp (mkX t))
    apply (oscillation hc (fun r => (axes u hu t r).2) hy ht).trans
    apply avg_mono (hc.pow 2) (hg.comp (mkX t))
    intro r _
    dsimp [G]
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (gradient u ⟨t,r⟩).re]
  have point (x y : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
      (u ⟨x,y⟩-diagonalMean u)^2 ≤ 2*X y + 2*avg Y := by
    rw [diagonalMean, ← avg_const_sub _ (fun t => u ⟨t,t⟩) (hu.continuous.comp mkD)]
    apply (avg_square _ (continuous_const.sub (hu.continuous.comp mkD))).trans
    rw [← avg_scale 2 Y, ← avg_const (2*X y), ← avg_add (fun _ => 2*X y) (fun t => 2*Y t) continuous_const (continuous_const.mul hY)]
    apply avg_mono ((continuous_const.sub (hu.continuous.comp mkD)).pow 2)
      (continuous_const.add (continuous_const.mul hY))
    intro t ht
    change (u ⟨x,y⟩ - u ⟨t,t⟩)^2 ≤ 2*X y + 2*Y t
    nlinarith [gx x y t hx ht, gy t y hy ht, sq_nonneg (u ⟨x,y⟩-2*u ⟨t,y⟩+u ⟨t,t⟩)]
  have hc : Continuous (fun z => (u z-diagonalMean u)^2) := (hu.continuous.sub continuous_const).pow 2
  let total := ∫ z in unitSquare.cell, G z
  have hxTot : total = avg X := (square_iterated G hg).1
  have hyTot : total = avg Y := (square_iterated G hg).2
  rw [(square_iterated _ hc).1]
  change _ ≤ 4*total
  calc
    _ ≤ avg (fun y => 2*X y + 2*avg Y) := by
      apply avg_mono (cont_avg (F := fun y x => (u ⟨x,y⟩-diagonalMean u)^2) ((hc.comp mk).comp continuous_swap)) (by fun_prop)
      intro y hy
      rw [← avg_const (2*X y + 2*avg Y)]
      exact avg_mono (hc.comp (mkY y)) continuous_const (fun x hx => point x y hx hy)
    _ = 4*total := by
      rw [avg_add (fun y => 2*X y) (fun _ => 2*avg Y) (continuous_const.mul hX) continuous_const, avg_scale, avg_const, ← hxTot, ← hyTot]
      ring

end
end Navier.HangingFaceFlux.RepairContract.TargetGap
