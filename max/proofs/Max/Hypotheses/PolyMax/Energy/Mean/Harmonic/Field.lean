import Max.Hypotheses.PolyMax.Energy.Mean.Harmonic.Test

/-! # Each scalar component of the Coulomb field is harmonic off the sites -/

namespace Max.Hypotheses.PolyMax.Energy.Mean

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q m : Fin n → ℝ} {M : ℝ}
  {x y z : Space} {R s B : ℝ} {f g : Space → ℝ}

private theorem component_gradient (q : Fin n → ℝ) (v : Space) (away : ∀ i, x ≠ p i) :
    HasGradientAt (fun z => ⟪field p q z, v⟫) (fderiv ℝ (field p q) x v) x := by
  have h := (innerSL ℝ v).hasFDerivAt.comp x
    (analyticAt_field away q).differentiableAt.hasFDerivAt
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! h using 1
  · exact funext fun z => real_inner_comm v (field p q z)
  apply ContinuousLinearMap.ext
  intro w
  exact symmetric_fderiv_field away q v w

/-- The Laplacian of the component is the directional derivative of the trace. -/
theorem laplacian_component (q : Fin n → ℝ) (v : Space) (away : ∀ i, x ≠ p i) :
    (Δ fun z => ⟪field p q z, v⟫) x = 0 := by
  let G := (ContinuousLinearMap.apply ℝ Space v) ∘ fderiv ℝ (field p q)
  have an := analyticAt_field away q
  have grad : ∀ᶠ z in 𝓝 x, HasGradientAt (fun w => ⟪field p q w, v⟫) (G z) z :=
    (eventually_all.mpr fun i => eventually_ne_nhds (away i)).mono
      fun _ hz => component_gradient q v hz
  have d := an.fderiv.differentiableAt.hasFDerivAt
  have dG := (ContinuousLinearMap.apply ℝ Space v).hasFDerivAt.comp x d
  have eq : fderiv ℝ G x = fderiv ℝ (fderiv ℝ (field p q)) x v := by
    unfold G
    rw [dG.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    exact an.contDiffAt.isSymmSndFDerivAt_of_omega.eq w v
  rw [laplacian_gradient grad dG.differentiableAt, eq]
  let T : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Curvature.tr.comp (ContinuousLinearMap.coeLM ℝ))
  have flat : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] T ∘ fderiv ℝ (field p q) := by
    filter_upwards [eventually_all.mpr fun i => eventually_ne_nhds (away i)] with y hy
    exact (trace_fderiv_field hy q).symm
  exact DFunLike.congr_fun (((T.hasFDerivAt.comp x d).congr_of_eventuallyEq flat).unique
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)) v

theorem away_of_dist (far : ∀ i, R < dist x (p i)) (near : dist x z ≤ R) :
    ∀ i, z ≠ p i := by
  rintro i rfl
  exact (far i).not_ge near

theorem component_integrable (q : Fin n → ℝ) (v : Space) (hr : 0 < R)
    (far : ∀ i, R < dist x (p i)) :
    Integrable (fun z => ⟪field p q z, v⟫ * weight x R z) :=
  average_integrable_of_continuous (f := fun z => ⟪field p q z, v⟫) hr fun _ hz =>
    (analyticAt_field (away_of_dist far hz) q).continuousAt.inner continuousAt_const

theorem average_component (q : Fin n → ℝ) (v : Space) (hr : 0 < R)
    (far : ∀ i, R < dist x (p i)) :
    average (fun z => ⟪field p q z, v⟫) x R = ⟪field p q x, v⟫ :=
  average_harmonic hr
    (fun _ hz => (analyticAt_field (away_of_dist far hz) q).contDiffAt.inner ℝ contDiffAt_const)
    (fun _ hz => laplacian_component q v (away_of_dist far hz))

theorem affine_integrable (q : Fin n → ℝ) (a b : ℝ) (v : Space) (hr : 0 < R)
    (far : ∀ i, R < dist x (p i)) :
    Integrable (fun z => (a + b * ⟪field p q z, v⟫) * weight x R z) :=
  average_integrable_of_continuous (f := fun z => a + b * ⟪field p q z, v⟫) hr fun _ hz =>
    continuousAt_const.add (continuousAt_const.mul
      ((analyticAt_field (away_of_dist far hz) q).continuousAt.inner continuousAt_const))

theorem average_affine (q : Fin n → ℝ) (a b : ℝ) (v : Space) (hr : 0 < R)
    (far : ∀ i, R < dist x (p i)) :
    average (fun z => a + b * ⟪field p q z, v⟫) x R = a + b * ⟪field p q x, v⟫ := by
  have eq := average_component q v hr far
  unfold average at eq ⊢
  simp_rw [add_mul, mul_assoc b]
  rw [integral_add ((weight_integrable x hr).const_mul a)
      ((component_integrable q v hr far).const_mul b),
    integral_const_mul, integral_const_mul, weight_mass x hr, add_div,
    mul_div_cancel_right₀ _ (by positivity), mul_div_assoc, eq]

end
end Max.Hypotheses.PolyMax.Energy.Mean
