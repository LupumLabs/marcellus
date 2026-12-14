import Navier.Semantics.FreeSurfaceWeakSlabLift

/-! Scalar time Cauchy--Schwarz with only measurable work and integrable
nonnegative square bounds. It derives work integrability rather than taking
it as an extra temporal regularity assumption.
-/
namespace Navier.Semantics.FreeSurfaceWeakTimeCauchy
open MeasureTheory FreeSurfaceWeakSlabLift
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

theorem sqrt_memLp {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    (nonnegative : ∀ᵐ t ∂μ, 0≤f t) : MemLp (fun t => Real.sqrt (f t)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
  apply hf.congr
  filter_upwards [nonnegative] with t ht
  exact (Real.sq_sqrt ht).symm

theorem sqrtL2_norm_sq {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : MemLp (fun t => Real.sqrt (f t)) 2 μ)
    (nonnegative : ∀ᵐ t ∂μ, 0≤f t) :
    ‖hf.toLp (fun t => Real.sqrt (f t))‖^2=∫ t,f t ∂μ := by
  rw [real_l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,nonnegative] with t ht hn
  rw [ht]
  exact Real.sq_sqrt hn

theorem sqrtL2_inner {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun t => Real.sqrt (f t)) 2 μ)
    (hg : MemLp (fun t => Real.sqrt (g t)) 2 μ) :
    inner ℝ (hf.toLp (fun t => Real.sqrt (f t))) (hg.toLp (fun t => Real.sqrt (g t)))=
      ∫ t,Real.sqrt (f t)*Real.sqrt (g t) ∂μ := by
  rw [real_l2_inner]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t ht hu
  rw [ht,hu]

/-- The two majorants are concrete scalar functions; the physical adapter
supplies the actual stress majorant and actual squared strain energy. -/
theorem integrable_and_square_integral_le {μ : Measure ℝ} {L A E : ℝ → ℝ}
    (hL : AEStronglyMeasurable L μ) (hA : Integrable A μ) (hE : Integrable E μ)
    (nonnegativeA : ∀ᵐ t ∂μ, 0≤A t) (nonnegativeE : ∀ᵐ t ∂μ, 0≤E t)
    (pointwise : ∀ᵐ t ∂μ, (L t)^2≤A t*E t) :
    Integrable L μ ∧ (∫ t,L t ∂μ)^2≤(∫ t,A t ∂μ)*(∫ t,E t ∂μ) := by
  have hAs := sqrt_memLp hA nonnegativeA
  have hEs := sqrt_memLp hE nonnegativeE
  have product_integrable : Integrable (fun t => Real.sqrt (A t)*Real.sqrt (E t)) μ :=
    hAs.integrable_mul hEs
  have domination : ∀ᵐ t ∂μ, |L t|≤Real.sqrt (A t)*Real.sqrt (E t) := by
    filter_upwards [pointwise,nonnegativeA,nonnegativeE] with t ht hAt hEt
    have root_nonnegative := mul_nonneg (Real.sqrt_nonneg (A t)) (Real.sqrt_nonneg (E t))
    apply (sq_le_sq₀ (abs_nonneg _) root_nonnegative).mp
    simpa only [sq_abs,mul_pow,Real.sq_sqrt hAt,Real.sq_sqrt hEt] using ht
  have integrableL : Integrable L μ := product_integrable.mono' hL (by
    simpa only [Real.norm_eq_abs] using domination)
  have cauchy : |∫ t,L t ∂μ|≤
      ‖hAs.toLp (fun t => Real.sqrt (A t))‖*‖hEs.toLp (fun t => Real.sqrt (E t))‖ := by
    calc
      |∫ t,L t ∂μ| ≤ ∫ t,|L t| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm L
      _ ≤ ∫ t,Real.sqrt (A t)*Real.sqrt (E t) ∂μ :=
        integral_mono_ae integrableL.norm product_integrable domination
      _ = inner ℝ (hAs.toLp (fun t => Real.sqrt (A t)))
          (hEs.toLp (fun t => Real.sqrt (E t))) := (sqrtL2_inner hAs hEs).symm
      _ ≤ ‖hAs.toLp (fun t => Real.sqrt (A t))‖*
          ‖hEs.toLp (fun t => Real.sqrt (E t))‖ := real_inner_le_norm _ _
  refine ⟨integrableL, ?_⟩
  have normProduct_nonnegative : 0≤
      ‖hAs.toLp (fun t => Real.sqrt (A t))‖*‖hEs.toLp (fun t => Real.sqrt (E t))‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have squared := (sq_le_sq₀ (abs_nonneg (∫ t,L t ∂μ)) normProduct_nonnegative).mpr cauchy
  simpa only [sq_abs,mul_pow,sqrtL2_norm_sq hAs nonnegativeA,
    sqrtL2_norm_sq hEs nonnegativeE] using squared

end
end Navier.Semantics.FreeSurfaceWeakTimeCauchy
