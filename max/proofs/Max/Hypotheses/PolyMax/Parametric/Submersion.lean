import Max.Hypotheses.PolyMax.Parametric

/-! # Parameter transversality with at least as many equations as variables

Project the equation space onto the spatial variables. Pullback gives
a square system to which the joint submersion theorem applies. In the
strict dimension case the generic fiber is empty.
-/

namespace Max.Hypotheses.PolyMax.Parametric

open Module Filter Topology MeasureTheory ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : E × V → W} {U : Set (E × V)}

private theorem quotient (dim : finrank ℝ V ≤ finrank ℝ W) :
    ∃ L : W →L[ℝ] V, Function.Surjective L := by
  let T := Fin (finrank ℝ W - finrank ℝ V) → ℝ
  let e : W ≃ₗ[ℝ] V × T := LinearEquiv.ofFinrankEq W (V × T) (by
    rw [finrank_prod,show finrank ℝ T = finrank ℝ W - finrank ℝ V by simp [T]]
    omega)
  refine ⟨(fst ℝ V T).comp e.toLinearMap.toContinuousLinearMap,fun v => ⟨e.symm (v,0),?_⟩⟩
  change (e (e.symm (v,0))).1 = v
  rw [e.apply_symm_apply]

theorem ae_surjective (dim : finrank ℝ V ≤ finrank ℝ W)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ 1 F z)
    (rank : ∀ z ∈ U, F z = 0 → Function.Surjective (fderiv ℝ F z)) :
    ∀ᵐ t ∂μ, ∀ x, (t,x) ∈ U → F (t,x) = 0 →
      Function.Surjective (fderiv ℝ (fun y => F (t,y)) x) := by
  obtain ⟨L,onto⟩ := quotient dim
  let A := (ContinuousLinearMap.id ℝ E).prodMap L
  have full : Function.Surjective A := Function.Surjective.prodMap Function.surjective_id onto
  have sm (z) (hz : z ∈ A ⁻¹' U) : ContDiffAt ℝ 1 (F ∘ A) z :=
    (smooth _ hz).comp z A.contDiff.contDiffAt
  have rk (z) (hz : z ∈ A ⁻¹' U) (zero : (F ∘ A) z = 0) :
      Function.Surjective (fderiv ℝ (F ∘ A) z) := by
    rw [fderiv_comp _ ((smooth _ hz).differentiableAt one_ne_zero) A.differentiableAt,
      A.fderiv]
    exact (rank _ hz zero).comp full
  filter_upwards [ae_regular_joint μ sm rk] with t h x hx zero
  obtain ⟨w,rfl⟩ := onto x
  have d : DifferentiableAt ℝ (fun y => F (t,y)) (L w) :=
    ((smooth _ hx).differentiableAt one_ne_zero).comp (L w)
      (hasFDerivAt_prodMk_right t (L w)).differentiableAt
  have surj : Function.Surjective (fderiv ℝ ((fun y => F (t,y)) ∘ L) w) :=
    (h w hx zero).2
  rw [fderiv_comp _ d L.differentiableAt,L.fderiv] at surj
  exact fun v => by obtain ⟨u,hu⟩ := surj v; exact ⟨L u,hu⟩

theorem ae_avoid (dim : finrank ℝ V < finrank ℝ W)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ 1 F z)
    (rank : ∀ z ∈ U, F z = 0 → Function.Surjective (fderiv ℝ F z)) :
    ∀ᵐ t ∂μ, ∀ x, (t,x) ∈ U → F (t,x) ≠ 0 := by
  filter_upwards [ae_surjective μ dim.le smooth rank] with t h x hx zero
  exact dim.not_ge (LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (fun y => F (t,y)) x).toLinearMap) (h x hx zero))

end
end Max.Hypotheses.PolyMax.Parametric
