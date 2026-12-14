import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Smoothing

/-! Closure of classical gradients contains the gradients of continuous tensor-product pieces. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (Child Field field gradientField box conformingGradients)
open FrozenTrace (gradient)

noncomputable section

def tensor (f g : ℝ → ℝ) (z : ℂ) : ℝ := f z.re * g z.im

theorem tensor_smooth {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (tensor f g) := (hf.comp Complex.reCLM.contDiff).mul (hg.comp Complex.imCLM.contDiff)

theorem tensor_gradient {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : ℂ) :
    gradient (tensor f g) z = ⟨deriv f z.re * g z.im, f z.re * deriv g z.im⟩ := by
  have dx := ((hf.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have dy := ((hg.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hd := dx.mul dy
  change HasFDerivAt (tensor f g) _ z at hd
  apply Complex.ext <;> simp [gradient, hd.fderiv, add_apply, smul_apply, smul_eq_mul, mul_comm]

theorem gradient_cont {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (gradient u) := by
  have h := hu.continuous_fderiv (by norm_num)
  change Continuous (fun z => Complex.equivRealProdCLM.symm (fderiv ℝ u z 1, fderiv ℝ u z Complex.I))
  fun_prop

private theorem bounded_field_limit (f : ℕ → Child → ℂ → ℂ) (g : Child → ℂ → ℂ)
    (hf : ∀ n c, Continuous (f n c)) (hg : ∀ c, Continuous (g c)) (K : ℝ)
    (bound : ∀ n c z, z ∈ (box c).cell → ‖f n c z‖ ≤ K)
    (lim : ∀ c z, z ∈ (box c).cell → Tendsto (fun n => f n c z) atTop (𝓝 (g c z))) :
    Tendsto (fun n => field (f n) (hf n)) atTop (𝓝 (field g hg)) := by
  let Δ := fun n c z => f n c z - g c z
  have hΔ (n c) : Continuous (Δ n c) := (hf n c).sub (hg c)
  have eqn (n) : ‖field (f n) (hf n) - field g hg‖^2 = ∑ c, ∫ z in (box c).cell, ‖Δ n c z‖^2 := by
    change ‖field (Δ n) (hΔ n)‖^2 = _
    exact TargetGap.norm_field_sq _ _
  have onCell (c : Child) : Tendsto (fun n => ∫ z in (box c).cell, ‖Δ n c z‖^2) atTop (𝓝 0) := by
    have hmem : ∀ᵐ z ∂volume.restrict (box c).cell, z ∈ (box c).cell := ae_restrict_mem
      ((measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable)
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (box c).cell)
      (F := fun n z => ‖Δ n c z‖^2) (f := fun _ => (0:ℝ)) (fun _ => (2*K)^2)
      (fun n => ((hΔ n c).norm.pow 2).aestronglyMeasurable)
      ((box c).integrable_cell continuousOn_const) (fun n => ?_) ?_
    · simpa only [integral_zero] using h
    · filter_upwards [hmem] with z hz
      have hb := le_of_tendsto (lim c z hz).norm (.of_forall fun n => bound n c z hz)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by linarith [bound n c z hz])
    · filter_upwards [hmem] with z hz
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (((lim c z hz).sub_const (g c z)).norm.pow 2)
  have h := tendsto_finsetSum Finset.univ (fun c _ => onCell c)
  simp only [Finset.sum_const_zero] at h
  have hs : Tendsto (fun n => ‖field (f n) (hf n) - field g hg‖^2) atTop (𝓝 0) := by
    simpa only [eqn] using h
  exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa using hs.sqrt)

/-- A single global C¹ sequence approximates the broken gradient strongly in the
four physical L² cells. Only matching scalar values at the knot are required. -/
theorem tensor_gradient_mem (f g : TwoPiece) :
    field (fun c => gradient (tensor (f.val c.1) (g.val c.2)))
      (fun c => gradient_cont (tensor_smooth (f.smooth c.1) (g.smooth c.2))) ∈
      conformingGradients.topologicalClosure := by
  let u := fun n => tensor (f.approx n) (g.approx n)
  have hu (n) : ContDiff ℝ 1 (u n) := tensor_smooth (f.approx_smooth n) (g.approx_smooth n)
  let v := fun c : Child => tensor (f.val c.1) (g.val c.2)
  have hv (c) : ContDiff ℝ 1 (v c) := tensor_smooth (f.smooth c.1) (g.smooth c.2)
  obtain ⟨A,hA,hf⟩ := f.bounds
  obtain ⟨B,hB,hg⟩ := g.bounds
  have sub (i : Fin 2) : Ioc (TargetGap.lo i) (TargetGap.hi i) ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    fin_cases i <;> norm_num [TargetGap.lo, TargetGap.hi] at hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have comp (n z) : gradient (u n) z =
      ⟨f.slope n z.re * g.approx n z.im, f.approx n z.re * g.slope n z.im⟩ := by
    dsimp only [u]
    rw [tensor_gradient (f.approx_smooth n) (g.approx_smooth n),
      (f.approx_hasDerivAt _ _).deriv, (g.approx_hasDerivAt _ _).deriv]
  have bound (n) (c : Child) (z : ℂ) (hz : z ∈ (box c).cell) : ‖gradient (u n) z‖ ≤ 2*A*B := by
    obtain ⟨hfa,hfd⟩ := hf n _ (sub c.1 hz.1)
    obtain ⟨hga,hgd⟩ := hg n _ (sub c.2 hz.2)
    rw [comp]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    dsimp
    simp only [abs_mul, ← Real.norm_eq_abs]
    nlinarith [mul_le_mul hfd hga (norm_nonneg _) hA, mul_le_mul hfa hgd (norm_nonneg _) hA]
  have lim (c : Child) (z : ℂ) (hz : z ∈ (box c).cell) :
      Tendsto (fun n => gradient (u n) z) atTop (𝓝 (gradient (v c) z)) := by
    simp only [comp, v, tensor_gradient (f.smooth c.1) (g.smooth c.2)]
    have hx := (f.slope_tendsto c.1 hz.1).mul (g.approx_tendsto c.2 hz.2)
    have hy := (f.approx_tendsto c.1 hz.1).mul (g.slope_tendsto c.2 hz.2)
    exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hx.prodMk_nhds hy)
  exact mem_closure_of_tendsto (bounded_field_limit (fun n _ => gradient (u n))
    (fun c => gradient (v c)) (fun n _ => gradient_cont (hu n)) (fun c => gradient_cont (hv c))
    (2*A*B) bound lim) (.of_forall fun n => TargetGap.gradient_mem (u n) (hu n))

end
end Navier.HangingFaceFlux.RepairContract.PhysicalRT0
