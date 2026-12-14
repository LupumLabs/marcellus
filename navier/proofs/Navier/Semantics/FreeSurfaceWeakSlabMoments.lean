import Navier.Semantics.FreeSurfaceWeakSlabLift
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Actual integral representatives for the physical slab L2 moment operators.
The endpoint formulas are independently defined bounded L2 moments. Their
weak-derivative trace interpretation is a separate theorem, not a premise here.
-/
namespace Navier.Semantics.FreeSurfaceWeakSlabMoments
open Set MeasureTheory FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPrimitive FreeSurfaceWeakSlabLift
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

theorem product_mul_integrable (h : TopL2) (q : DepthL2) (u : SlabL2) :
    Integrable (fun p : Point => h p.1*q p.2*u p) slabMeasure := by
  apply (real_l2_mul_integrable (product h q) u).congr
  filter_upwards [product_coeFn h q] with p hp
  rw [hp]

theorem profile_mul_integrable (q : DepthL2) (u : SlabL2) :
    Integrable (fun p : Point => q p.2*u p) slabMeasure := by
  have profile : MemLp (fun p : Point => q p.2) 2 slabMeasure := by
    exact (Lp.memLp q).comp_snd horizontalMeasure
  apply (real_l2_mul_integrable (profile.toLp (fun p => q p.2)) u).congr
  filter_upwards [profile.coeFn_toLp] with p hp
  rw [hp]

theorem horizontal_mul_integrable (h : TopL2) (u : SlabL2) :
    Integrable (fun p : Point => h p.1*u p) slabMeasure := by
  have horizontal : MemLp (fun p : Point => h p.1) 2 slabMeasure := by
    exact (Lp.memLp h).comp_fst depthMeasure
  apply (real_l2_mul_integrable (horizontal.toLp (fun p => h p.1)) u).congr
  filter_upwards [horizontal.coeFn_toLp] with p hp
  rw [hp]

def actualMoment (q : DepthL2) (u : SlabL2) (x : ℝ×ℝ) : ℝ :=
  ∫ r, q r*u (x,r) ∂depthMeasure

def actualProjection (h : TopL2) (u : SlabL2) (r : ℝ) : ℝ :=
  ∫ x, h x*u (x,r) ∂horizontalMeasure

theorem actualMoment_integrable (q : DepthL2) (u : SlabL2) :
    Integrable (actualMoment q u) horizontalMeasure :=
  (profile_mul_integrable q u).integral_prod_left

theorem actualProjection_integrable (h : TopL2) (u : SlabL2) :
    Integrable (actualProjection h u) depthMeasure :=
  (horizontal_mul_integrable h u).integral_prod_right

theorem moment_fubini_pairing (q : DepthL2) (u : SlabL2) (h : TopL2) :
    inner ℝ h (moment q u) = ∫ x, h x*actualMoment q u x ∂horizontalMeasure := by
  rw [moment_integral_pairing]
  change (∫ p, h p.1*q p.2*u p ∂horizontalMeasure.prod depthMeasure) = _
  rw [integral_prod (μ := horizontalMeasure) (ν := depthMeasure)
      (fun p : Point => h p.1*q p.2*u p) (product_mul_integrable h q u)]
  simp_rw [mul_assoc, integral_const_mul]
  rfl

theorem projection_fubini_pairing (h : TopL2) (u : SlabL2) (q : DepthL2) :
    inner ℝ q (projection h u) = ∫ r, q r*actualProjection h u r ∂depthMeasure := by
  rw [projection_integral_pairing]
  change (∫ p, h p.1*q p.2*u p ∂horizontalMeasure.prod depthMeasure) = _
  rw [integral_prod_symm (μ := horizontalMeasure) (ν := depthMeasure)
      (fun p : Point => h p.1*q p.2*u p) (product_mul_integrable h q u)]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [actualProjection, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem indicator_l2_pairing {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] (f : A → ℝ) (s : Set A) (hs : MeasurableSet s) :
    (∫ x, indicatorConstLp (μ := μ) 2 hs (measure_ne_top μ s) (1:ℝ) x*f x ∂μ) =
      ∫ x in s, f x ∂μ := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
    (hμs := measure_ne_top μ s) (c := (1:ℝ))] with x hx
  rw [hx]
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs, one_mul]
  · simp only [indicator_of_notMem hxs, zero_mul]

theorem moment_ae_integral (q : DepthL2) (u : SlabL2) :
    moment q u =ᵐ[horizontalMeasure] actualMoment q u := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq (fun x => moment q u x) (actualMoment q u)
    ((Lp.memLp (moment q u)).integrable (by norm_num)) (actualMoment_integrable q u)
  intro s hs _
  have identity := moment_fubini_pairing q u
    (indicatorConstLp 2 hs (measure_ne_top horizontalMeasure s) (1:ℝ))
  rw [real_l2_inner, indicator_l2_pairing, indicator_l2_pairing] at identity
  exact identity

theorem projection_ae_integral (h : TopL2) (u : SlabL2) :
    projection h u =ᵐ[depthMeasure] actualProjection h u := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq (fun r => projection h u r)
    (actualProjection h u) ((Lp.memLp (projection h u)).integrable (by norm_num))
    (actualProjection_integrable h u)
  intro s hs _
  have identity := projection_fubini_pairing h u
    (indicatorConstLp 2 hs (measure_ne_top depthMeasure s) (1:ℝ))
  rw [real_l2_inner, indicator_l2_pairing, indicator_l2_pairing] at identity
  exact identity

theorem moment_profile_ae {qf : ℝ → ℝ} (q : DepthL2)
    (same : q =ᵐ[depthMeasure] qf) (u : SlabL2) :
    moment q u =ᵐ[horizontalMeasure] fun x => ∫ r, qf r*u (x,r) ∂depthMeasure := by
  filter_upwards [moment_ae_integral q u] with x hx
  rw [hx, actualMoment]
  apply integral_congr_ae
  filter_upwards [same] with r hr
  rw [hr]

theorem projection_horizontal_ae {hf : (ℝ×ℝ) → ℝ} (h : TopL2)
    (same : h =ᵐ[horizontalMeasure] hf) (u : SlabL2) :
    projection h u =ᵐ[depthMeasure] fun r => ∫ x, hf x*u (x,r) ∂horizontalMeasure := by
  filter_upwards [projection_ae_integral h u] with r hr
  rw [hr, actualProjection]
  apply integral_congr_ae
  filter_upwards [same] with x hx
  rw [hx]

theorem depth_continuous_memLp {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 depthMeasure := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  exact (hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc

def depthL2 (f : ℝ → ℝ) (hf : Continuous f) : DepthL2 :=
  (depth_continuous_memLp hf).toLp f

theorem depthL2_coeFn (f : ℝ → ℝ) (hf : Continuous f) :
    depthL2 f hf =ᵐ[depthMeasure] f := (depth_continuous_memLp hf).coeFn_toLp

def oneProfile : DepthL2 := Lp.const 2 depthMeasure 1

def weightProfile : DepthL2 :=
  depthL2 (fun r => 1-r) (continuous_const.sub continuous_id)

theorem oneProfile_coeFn : oneProfile =ᵐ[depthMeasure] fun _ => (1:ℝ) :=
  Lp.coeFn_const 2 depthMeasure (1:ℝ)

theorem weightProfile_coeFn : weightProfile =ᵐ[depthMeasure] fun r => 1-r :=
  depthL2_coeFn _ _

def bottomTrace (u dz : SlabL2) : TopL2 := moment oneProfile u-moment weightProfile dz

def topTrace (u dz : SlabL2) : TopL2 := bottomTrace u dz+moment oneProfile dz

theorem bottomTrace_ae_formula (u dz : SlabL2) :
    bottomTrace u dz =ᵐ[horizontalMeasure] fun x =>
      (∫ r in (0:ℝ)..1, u (x,r))-(∫ r in (0:ℝ)..1, (1-r)*dz (x,r)) := by
  filter_upwards [Lp.coeFn_sub (moment oneProfile u) (moment weightProfile dz),
    moment_profile_ae oneProfile oneProfile_coeFn u,
    moment_profile_ae weightProfile weightProfile_coeFn dz] with x hsub hone hweight
  change (moment oneProfile u-moment weightProfile dz) x = _
  rw [hsub]
  change moment oneProfile u x-moment weightProfile dz x = _
  rw [hone, hweight]
  simp only [one_mul, depthIntegral_eq_interval]

theorem topTrace_ae_formula (u dz : SlabL2) :
    topTrace u dz =ᵐ[horizontalMeasure] fun x =>
      ((∫ r in (0:ℝ)..1, u (x,r))-(∫ r in (0:ℝ)..1, (1-r)*dz (x,r)))+
        ∫ r in (0:ℝ)..1, dz (x,r) := by
  filter_upwards [Lp.coeFn_add (bottomTrace u dz) (moment oneProfile dz),
    bottomTrace_ae_formula u dz, moment_profile_ae oneProfile oneProfile_coeFn dz]
      with x hadd hbottom hone
  change (bottomTrace u dz+moment oneProfile dz) x = _
  rw [hadd]
  change bottomTrace u dz x+moment oneProfile dz x = _
  rw [hbottom, hone]
  simp only [one_mul, depthIntegral_eq_interval]

end
end Navier.Semantics.FreeSurfaceWeakSlabMoments
