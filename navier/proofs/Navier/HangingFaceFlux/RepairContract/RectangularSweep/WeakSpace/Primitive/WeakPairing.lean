import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Pairing
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace.Primitive

/-! Passage from weak gradient tests to classical pointwise divergence, and the reverse
glued inclusion for smooth compactly supported members of the five-cell weak kernel. -/

open Set MeasureTheory Function InnerProductSpace
open scoped ContDiff Function

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace

noncomputable section

open Reflection
open FrozenTrace (dot gradient Square)

private theorem directional_cont {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (v : ℂ) :
    Continuous (fun z => fderiv ℝ f z v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem coordinate_ibp {φ g : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport φ) (v : ℂ) :
    Integrable (fun z => φ z * fderiv ℝ g z v) ∧
    Integrable (fun z => fderiv ℝ φ z v * g z) ∧
    (∫ z, φ z * fderiv ℝ g z v) = -(∫ z, fderiv ℝ φ z v * g z) := by
  have h₁ := (hφ.continuous.mul (directional_cont hg v)).integrable_of_hasCompactSupport
    (μ := volume) hc.mul_right
  have h₂ := ((directional_cont hφ v).mul hg.continuous).integrable_of_hasCompactSupport
    (μ := volume) ((hc.fderiv_apply ℝ v).mul_right)
  exact ⟨h₁, h₂, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₂ h₁
    ((hφ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun z _ => hφ.differentiable one_ne_zero z) (fun z _ => hg.differentiable one_ne_zero z)⟩

/-- On the plane, vanishing of the gradient pairing with every compact smooth scalar
test implies that a C¹ vector has pointwise zero physical divergence. -/
theorem planarDivergence_eq_zero_of_weak_pairing {w : ℂ → ℂ} (hw : ContDiff ℝ 1 w)
    (htest : ∀ (φ : ℂ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, dot (gradient φ z) (w z)) = 0) : ∀ z, planarDivergence w z = 0 := by
  let a := Complex.reCLM ∘ w
  let b := Complex.imCLM ∘ w
  have ha : ContDiff ℝ 1 a := Complex.reCLM.contDiff.comp hw
  have hb : ContDiff ℝ 1 b := Complex.imCLM.contDiff.comp hw
  have hdiv : planarDivergence w = fun z => fderiv ℝ a z 1 + fderiv ℝ b z Complex.I := by
    funext z
    have hd := (hw.differentiable one_ne_zero z).hasFDerivAt
    rw [(Complex.reCLM.hasFDerivAt.comp z hd).fderiv, (Complex.imCLM.hasFDerivAt.comp z hd).fderiv]
    rfl
  have hcont : Continuous (planarDivergence w) := hdiv ▸
    ((directional_cont ha 1).add (directional_cont hb Complex.I))
  have he : planarDivergence w =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable
    intro φ hφ hc
    have hφ' := hφ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    obtain ⟨ix, jx, hx⟩ := coordinate_ibp hφ' ha hc 1
    obtain ⟨iy, jy, hy⟩ := coordinate_ibp hφ' hb hc Complex.I
    have hz := htest φ hφ hc
    change (∫ z, fderiv ℝ φ z 1 * a z + fderiv ℝ φ z Complex.I * b z) = 0 at hz
    rw [integral_add jx jy] at hz
    simp only [smul_eq_mul, hdiv, mul_add, integral_add ix iy, hx, hy]
    linarith
  exact fun z => congrFun (Measure.eq_of_ae_eq he hcont continuous_zero) z

/-- The five half-open physical squares cover the open rectangle, including every
internal coarse–fine segment. -/
theorem patchInterior_subset_cells : patchInterior ⊆ ⋃ i, (square i).cell := by
  intro z hz
  obtain ⟨⟨hx₀, hx₂⟩, ⟨hy₀, hy₁⟩⟩ := hz
  rw [mem_iUnion]
  by_cases hx : z.re ≤ 1
  · exact ⟨0, ⟨⟨hx₀, by simpa [square, Square.right] using hx⟩,
      ⟨hy₀, by simpa [square, Square.top] using hy₁.le⟩⟩⟩
  · refine ⟨if z.re ≤ 3/2 then (if z.im ≤ 1/2 then 1 else 4)
        else (if z.im ≤ 1/2 then 2 else 3), ?_⟩
    by_cases hm : z.re ≤ 3/2 <;> by_cases hy : z.im ≤ 1/2 <;>
      simp only [hm, hy, if_true, if_false] <;>
      first
      | change (1 < z.re ∧ z.re ≤ 1 + 1/2) ∧ (0 < z.im ∧ z.im ≤ 0 + 1/2)
      | change (1 < z.re ∧ z.re ≤ 1 + 1/2) ∧ (1/2 < z.im ∧ z.im ≤ 1/2 + 1/2)
      | change (3/2 < z.re ∧ z.re ≤ 3/2 + 1/2) ∧ (0 < z.im ∧ z.im ≤ 0 + 1/2)
      | change (3/2 < z.re ∧ z.re ≤ 3/2 + 1/2) ∧ (1/2 < z.im ∧ z.im ≤ 1/2 + 1/2)
    all_goals exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem pairwise_disjoint_cells : Pairwise (Disjoint on fun i => (square i).cell) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  fin_cases i <;> fin_cases j <;>
    norm_num [square, Square.cell, Square.right, Square.top, Complex.mem_reProdIm] at hi hj hij <;>
    rcases hi with ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ <;> rcases hj with ⟨⟨hxj,hxj'⟩, ⟨hyj,hyj'⟩⟩ <;> linarith

theorem measurableSet_physicalCell (i : Cell) : MeasurableSet (square i).cell :=
  (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable

/-- The whole-plane pairing equals the physical pairing for any zero extension, including
merely L² representatives. Integrability of the product follows on each measured cell. -/
theorem plane_pairing_eq_physical_of_zero_extension {w : ℂ → ℂ} {v : Broken V}
    (hs : ∀ z ∉ ⋃ i, (square i).cell, w z = 0)
    (hrep : ∀ i, (v i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] w)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ z, dot (gradient φ z) (w z)) = inner ℝ (RT0Weak.gradientField φ hφ) v := by
  let f (z : ℂ) := dot (gradient φ z) (w z)
  have he (i : Cell) : (fun z => inner ℝ (RT0Weak.gradientField φ hφ i z) (v i z))
      =ᵐ[volume.restrict (square i).cell] f := by
    filter_upwards [RT0Weak.gradientField_ae φ hφ i, hrep i] with z hφz hwz
    rw [hφz, hwz]
    simp [f, dot, Complex.inner, Complex.mul_re, mul_comm]
  have hi (i : Cell) : IntegrableOn f (square i).cell :=
    (L2.integrable_inner (𝕜 := ℝ) (RT0Weak.gradientField φ hφ i) (v i)).congr (he i)
  have hsup (z : ℂ) (hz : z ∉ ⋃ i, (square i).cell) : f z = 0 := by simp [f, hs z hz, dot]
  rw [PiLp.inner_apply]
  change (∫ z, f z) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsup,
    integral_iUnion_fintype measurableSet_physicalCell pairwise_disjoint_cells hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  exact integral_congr_ae (he i).symm

/-- Specialization to a representative supported in the open rectangle. -/
theorem plane_pairing_eq_physical {w : ℂ → ℂ} (hs : tsupport w ⊆ patchInterior) {v : Broken V}
    (hrep : ∀ i, (v i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] w)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ z, dot (gradient φ z) (w z)) = inner ℝ (RT0Weak.gradientField φ hφ) v :=
  plane_pairing_eq_physical_of_zero_extension (fun _ hz => image_eq_zero_of_notMem_tsupport
    (fun h => hz (patchInterior_subset_cells (hs h)))) hrep φ hφ

/-- In the actual five-cell weak kernel, a C¹ representative supported in the patch
is pointwise divergence-free throughout the plane. -/
theorem planarDivergence_eq_zero_of_weakKernel {v : Broken V} {w : ℂ → ℂ}
    (hv : v ∈ RT0Weak.weakKernel)
    (hrep : ∀ i, (v i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] w)
    (hw : ContDiff ℝ 1 w) (hs : tsupport w ⊆ patchInterior) :
    ∀ z, planarDivergence w z = 0 := by
  apply planarDivergence_eq_zero_of_weak_pairing hw
  intro φ hφ _
  have hφ' : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  exact (plane_pairing_eq_physical hs hrep φ hφ').trans
    ((RT0Weak.weakKernel_iff v).mp hv φ hφ')

/-- A smooth compactly supported representative of a physical weak-kernel member
has a compact smooth glued stream. No classical divergence condition is assumed. -/
theorem mem_glued_image_of_smooth_weakKernel {v : Broken V} {w : ℂ → ℂ}
    (hv : v ∈ RT0Weak.weakKernel)
    (hrep : ∀ i, (v i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] w)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ patchInterior) :
    v ∈ Glued.map field :=
  mem_glued_image_of_solenoidal hrep hw
    (planarDivergence_eq_zero_of_weakKernel hv hrep (hw.of_le (by simp)) hs) hc hs

/-- A strong broken-L² limit of supported smooth weak-kernel fields belongs to the
glued closure. The remaining approximation obligation concerns only the vector fields. -/
theorem mem_gluedCurlClosure_of_smooth_weakKernel_approximation {v : Broken V}
    {vseq : ℕ → Broken V} {w : ℕ → ℂ → ℂ}
    (hlim : Filter.Tendsto vseq Filter.atTop (nhds v)) (hv : ∀ n, vseq n ∈ RT0Weak.weakKernel)
    (hrep : ∀ n i, (vseq n i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] w n)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hc : ∀ n, HasCompactSupport (w n))
    (hs : ∀ n, tsupport (w n) ⊆ patchInterior) : v ∈ PhysicalComparison.gluedCurlClosure :=
  mem_gluedCurlClosure_of_solenoidal_approximation hlim hrep hw
    (fun n => planarDivergence_eq_zero_of_weakKernel (hv n) (hrep n) ((hw n).of_le (by simp))
      (hs n)) hc hs

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace
