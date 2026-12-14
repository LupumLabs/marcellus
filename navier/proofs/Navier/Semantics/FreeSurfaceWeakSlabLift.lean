import Navier.Semantics.FreeSurfaceTriadTestClosure
import Navier.Semantics.FreeSurfaceWeakFTC
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Concrete product-profile lifts in the physical periodic slab L2 spaces.
Their bounded adjoints provide depth moments of arbitrary slab L2 fields.
No derivative, boundary, or Green relation is assumed by these operators.
-/
namespace Navier.Semantics.FreeSurfaceWeakSlabLift
open Set MeasureTheory FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPrimitive
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

abbrev DepthL2 := Lp ℝ 2 depthMeasure

theorem real_l2_inner {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (f g : Lp ℝ 2 μ) : inner ℝ f g = ∫ x, f x*g x ∂μ := by
  rw [L2.inner_def]
  simp [mul_comm]

theorem real_l2_norm_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (f : Lp ℝ 2 μ) : ‖f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, real_l2_inner]
  simp only [pow_two]

theorem real_l2_mul_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (f g : Lp ℝ 2 μ) : Integrable (fun x => f x*g x) μ := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    (L2.integrable_inner (𝕜 := ℝ) f g)

theorem product_memLp (h : TopL2) (q : DepthL2) :
    MemLp (fun p : Point => h p.1*q p.2) 2 slabMeasure := by
  have measurable : AEStronglyMeasurable (fun p : Point => h p.1*q p.2) slabMeasure :=
    (Lp.aestronglyMeasurable h).comp_fst.mul (Lp.aestronglyMeasurable q).comp_snd
  apply (memLp_two_iff_integrable_sq measurable).mpr
  have product := (Lp.memLp h).integrable_sq.mul_prod (Lp.memLp q).integrable_sq
  simpa only [slabMeasure, depthMeasure, mul_pow] using product

def product (h : TopL2) (q : DepthL2) : SlabL2 :=
  (product_memLp h q).toLp (fun p => h p.1*q p.2)

theorem product_coeFn (h : TopL2) (q : DepthL2) :
    product h q =ᵐ[slabMeasure] fun p => h p.1*q p.2 :=
  (product_memLp h q).coeFn_toLp

theorem product_norm_sq (h : TopL2) (q : DepthL2) :
    ‖product h q‖^2 = ‖h‖^2*‖q‖^2 := by
  rw [real_l2_norm_sq]
  calc
    (∫ p, (product h q p)^2 ∂slabMeasure) =
        ∫ p, (h p.1*q p.2)^2 ∂slabMeasure := by
      apply integral_congr_ae
      filter_upwards [product_coeFn h q] with p hp
      rw [hp]
    _ = (∫ x, (h x)^2 ∂horizontalMeasure)*(∫ r, (q r)^2 ∂depthMeasure) := by
      simp_rw [mul_pow]
      exact integral_prod_mul (μ := horizontalMeasure) (ν := depthMeasure)
        (fun x => (h x)^2) (fun r => (q r)^2)
    _ = ‖h‖^2*‖q‖^2 := by rw [← real_l2_norm_sq, ← real_l2_norm_sq]

theorem product_norm (h : TopL2) (q : DepthL2) :
    ‖product h q‖ = ‖q‖*‖h‖ := by
  have square := product_norm_sq h q
  have nonnegative := mul_nonneg (norm_nonneg q) (norm_nonneg h)
  nlinarith [norm_nonneg (product h q)]

theorem product_add_left (h k : TopL2) (q : DepthL2) :
    product (h+k) q = product h q+product k q := by
  apply Lp.ext
  have sum := (Measure.quasiMeasurePreserving_fst (μ := horizontalMeasure) (ν := depthMeasure)).ae_eq
    (Lp.coeFn_add h k)
  filter_upwards [product_coeFn (h+k) q, product_coeFn h q, product_coeFn k q,
    Lp.coeFn_add (product h q) (product k q), sum] with p hs hh hk hadd hsum
  change (h+k) p.1 = h p.1+k p.1 at hsum
  rw [hs, hadd]
  change (h+k) p.1*q p.2 = product h q p+product k q p
  rw [hh, hk, hsum]
  ring

theorem product_smul_left (c : ℝ) (h : TopL2) (q : DepthL2) :
    product (c • h) q = c • product h q := by
  apply Lp.ext
  have scalar := (Measure.quasiMeasurePreserving_fst (μ := horizontalMeasure) (ν := depthMeasure)).ae_eq
    (Lp.coeFn_smul c h)
  filter_upwards [product_coeFn (c • h) q, product_coeFn h q,
    Lp.coeFn_smul c (product h q), scalar] with p hs hh hsmul hscalar
  change (c • h) p.1 = c*h p.1 at hscalar
  rw [hs, hsmul]
  change (c • h) p.1*q p.2 = c*product h q p
  rw [hh, hscalar]
  ring

theorem product_add_right (h : TopL2) (q s : DepthL2) :
    product h (q+s) = product h q+product h s := by
  apply Lp.ext
  have sum := (Measure.quasiMeasurePreserving_snd (μ := horizontalMeasure) (ν := depthMeasure)).ae_eq
    (Lp.coeFn_add q s)
  filter_upwards [product_coeFn h (q+s), product_coeFn h q, product_coeFn h s,
    Lp.coeFn_add (product h q) (product h s), sum] with p hs hq hs' hadd hsum
  change (q+s) p.2 = q p.2+s p.2 at hsum
  rw [hs, hadd]
  change h p.1*(q+s) p.2 = product h q p+product h s p
  rw [hq, hs', hsum]
  ring

theorem product_smul_right (c : ℝ) (h : TopL2) (q : DepthL2) :
    product h (c • q) = c • product h q := by
  apply Lp.ext
  have scalar := (Measure.quasiMeasurePreserving_snd (μ := horizontalMeasure) (ν := depthMeasure)).ae_eq
    (Lp.coeFn_smul c q)
  filter_upwards [product_coeFn h (c • q), product_coeFn h q,
    Lp.coeFn_smul c (product h q), scalar] with p hs hq hsmul hscalar
  change (c • q) p.2 = c*q p.2 at hscalar
  rw [hs, hsmul]
  change h p.1*(c • q) p.2 = c*product h q p
  rw [hq, hscalar]
  ring

def profileLinear (q : DepthL2) : TopL2 →ₗ[ℝ] SlabL2 where
  toFun h := product h q
  map_add' h k := product_add_left h k q
  map_smul' c h := product_smul_left c h q

def profileLift (q : DepthL2) : TopL2 →L[ℝ] SlabL2 :=
  (profileLinear q).mkContinuous ‖q‖ (fun h => by
    change ‖product h q‖ ≤ ‖q‖*‖h‖
    rw [product_norm])

def horizontalLinear (h : TopL2) : DepthL2 →ₗ[ℝ] SlabL2 where
  toFun q := product h q
  map_add' q s := product_add_right h q s
  map_smul' c q := product_smul_right c h q

def horizontalLift (h : TopL2) : DepthL2 →L[ℝ] SlabL2 :=
  (horizontalLinear h).mkContinuous ‖h‖ (fun q => by
    change ‖product h q‖ ≤ ‖h‖*‖q‖
    rw [product_norm, mul_comm])

def moment (q : DepthL2) : SlabL2 →L[ℝ] TopL2 := (profileLift q).adjoint

def projection (h : TopL2) : SlabL2 →L[ℝ] DepthL2 := (horizontalLift h).adjoint

theorem moment_integral_pairing (q : DepthL2) (u : SlabL2) (h : TopL2) :
    inner ℝ h (moment q u) = ∫ p, h p.1*q p.2*u p ∂slabMeasure := by
  rw [moment, ContinuousLinearMap.adjoint_inner_right, real_l2_inner]
  apply integral_congr_ae
  filter_upwards [product_coeFn h q] with p hp
  change product h q p*u p = _
  rw [hp]

theorem projection_integral_pairing (h : TopL2) (u : SlabL2) (q : DepthL2) :
    inner ℝ q (projection h u) = ∫ p, h p.1*q p.2*u p ∂slabMeasure := by
  rw [projection, ContinuousLinearMap.adjoint_inner_right, real_l2_inner]
  apply integral_congr_ae
  filter_upwards [product_coeFn h q] with p hp
  change product h q p*u p = _
  rw [hp]

theorem moment_projection (q : DepthL2) (u : SlabL2) (h : TopL2) :
    inner ℝ h (moment q u) = inner ℝ q (projection h u) := by
  rw [moment_integral_pairing, projection_integral_pairing]

end
end Navier.Semantics.FreeSurfaceWeakSlabLift
