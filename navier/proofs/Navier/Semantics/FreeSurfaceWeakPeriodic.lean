import Navier.Semantics.FreeSurfaceWeakSlabMoments
import Navier.Semantics.FreeSurfaceWeakDepthGreen

/-! Independent componentwise distributional derivatives on the physical
periodic slab. Every smooth periodic depth-compact test is available. The
physical field and its weak derivatives are arbitrary L2 functions; Fourier
support is not a condition of admission. No boundary Green law is assumed.
-/
namespace Navier.Semantics.FreeSurfaceWeakPeriodic
open Set MeasureTheory FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakInterval FreeSurfaceWeakTrace FreeSurfaceWeakTestPrimitive
open FreeSurfaceWeakPrimitive FreeSurfaceWeakFTC FreeSurfaceWeakSlabLift
open FreeSurfaceWeakSlabMoments
open scoped Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

def testPartial (φ : Point → ℝ) (j : Fin 3) (p : Point) : ℝ :=
  if j=0 then deriv (fun x => φ ((x,p.1.2),p.2)) p.1.1
  else if j=1 then deriv (fun y => φ ((p.1.1,y),p.2)) p.1.2
  else deriv (fun r => φ (p.1,r)) p.2

def IsHorizontalTest (χ : (ℝ×ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧
    (∀ x y, χ (x+period,y)=χ (x,y)) ∧
    (∀ x y, χ (x,y+period)=χ (x,y))

def IsPeriodicTest (φ : Point → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧
    (∀ x y r, φ ((x+period,y),r)=φ ((x,y),r)) ∧
    (∀ x y r, φ ((x,y+period),r)=φ ((x,y),r)) ∧
    ∃ a b : ℝ, 0<a ∧ b<1 ∧ ∀ p, p.2 ∉ Icc a b → φ p=0

def HasWeakPartial (u g : SlabL2) (j : Fin 3) : Prop :=
  ∀ φ : Point → ℝ, IsPeriodicTest φ →
    (∫ p, u p*testPartial φ j p ∂slabMeasure) = -(∫ p, g p*φ p ∂slabMeasure)

structure WeakField where
  value : Fin 3 → SlabL2
  derivative : Fin 3 → Fin 3 → SlabL2
  weak : ∀ i j, HasWeakPartial (value i) (derivative i j) j

def horizontalL2 (χ : (ℝ×ℝ) → ℝ) (hχ : Continuous χ) : TopL2 := topL2 χ hχ

theorem horizontalL2_coeFn (χ : (ℝ×ℝ) → ℝ) (hχ : Continuous χ) :
    horizontalL2 χ hχ =ᵐ[horizontalMeasure] χ := (top_continuous_memLp hχ).coeFn_toLp

theorem product_test {χ : (ℝ×ℝ) → ℝ} {φ : ℝ → ℝ}
    (hχ : IsHorizontalTest χ) (hφ : IsTest φ) :
    IsPeriodicTest (fun p : Point => χ p.1*φ p.2) := by
  refine ⟨(hχ.1.comp contDiff_fst).mul (hφ.1.comp contDiff_snd), ?_, ?_, ?_⟩
  · intro x y r
    change χ (x+period,y)*φ r = χ (x,y)*φ r
    rw [hχ.2.1]
  · intro x y r
    change χ (x,y+period)*φ r = χ (x,y)*φ r
    rw [hχ.2.2]
  · obtain ⟨a,b,ha,hb,support⟩ := test_has_inner_support hφ
    refine ⟨a,b,ha,hb,?_⟩
    intro p hr
    have outside : p.2 ∉ tsupport φ := fun h => hr (Ioo_subset_Icc_self (support h))
    change χ p.1*φ p.2 = 0
    rw [image_eq_zero_of_notMem_tsupport outside, mul_zero]

theorem partial_product_depth {χ : (ℝ×ℝ) → ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (p : Point) :
    testPartial (fun z : Point => χ z.1*φ z.2) 2 p = χ p.1*deriv φ p.2 := by
  change deriv (fun r => χ p.1*φ r) p.2 = _
  exact (((hφ.differentiable (by simp)).differentiableAt.hasDerivAt).const_mul
    (χ p.1)).deriv

theorem depth_inner_profile {qf : ℝ → ℝ} (q : DepthL2)
    (same : q =ᵐ[depthMeasure] qf) (v : DepthL2) :
    inner ℝ q v = ∫ r in (0:ℝ)..1, qf r*v r := by
  rw [real_l2_inner, ← depthIntegral_eq_interval]
  apply integral_congr_ae
  filter_upwards [same] with r hr
  rw [hr]

theorem projection_profile_pairing (h : TopL2) (u : SlabL2)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    (∫ r, projection h u r*φ r ∂depthMeasure) =
      ∫ p, h p.1*φ p.2*u p ∂slabMeasure := by
  have identity := projection_integral_pairing h u (depthL2 φ hφ)
  have left : inner ℝ (depthL2 φ hφ) (projection h u) =
      ∫ r, projection h u r*φ r ∂depthMeasure := by
    rw [real_l2_inner]
    apply integral_congr_ae
    filter_upwards [depthL2_coeFn φ hφ] with r hr
    rw [hr]
    ring
  have right : (∫ p, h p.1*depthL2 φ hφ p.2*u p ∂slabMeasure) =
      ∫ p, h p.1*φ p.2*u p ∂slabMeasure := by
    apply integral_congr_ae
    have profile := (Measure.quasiMeasurePreserving_snd
      (μ := horizontalMeasure) (ν := depthMeasure)).ae_eq (depthL2_coeFn φ hφ)
    filter_upwards [profile] with p hp
    change depthL2 φ hφ p.2 = φ p.2 at hp
    rw [hp]
  rw [left, right] at identity
  exact identity

theorem projection_test_pairing (h : TopL2) (u : SlabL2) {φ : ℝ → ℝ}
    (hφ : IsTest φ) :
    (∫ r, projection h u r*φ r) = ∫ p, h p.1*φ p.2*u p ∂slabMeasure := by
  rw [integral_eq_interval (fun r hr => by rw [test_zero_outside hφ hr, mul_zero]),
    ← depthIntegral_eq_interval]
  exact projection_profile_pairing h u φ hφ.1.continuous

theorem projection_weak_depth {χ : (ℝ×ℝ) → ℝ} (hχ : IsHorizontalTest χ)
    {u dz : SlabL2} (weak : HasWeakPartial u dz 2) :
    HasWeakDerivative (projection (horizontalL2 χ hχ.1.continuous) u)
      (projection (horizontalL2 χ hχ.1.continuous) dz) := by
  let h := horizontalL2 χ hχ.1.continuous
  have iu : Integrable (projection h u) depthMeasure :=
    (Lp.memLp (projection h u)).integrable (by norm_num)
  have ig : Integrable (projection h dz) depthMeasure :=
    (Lp.memLp (projection h dz)).integrable (by norm_num)
  have uOn : IntegrableOn (projection h u) (Icc (0:ℝ) 1) := iu
  have gOn : IntegrableOn (projection h dz) (Icc (0:ℝ) 1) := ig
  refine ⟨uOn.locallyIntegrableOn.mono_set Ioo_subset_Icc_self,
    gOn.locallyIntegrableOn.mono_set Ioo_subset_Icc_self, ?_⟩
  intro φ hφ
  rw [projection_test_pairing h u hφ.deriv, projection_test_pairing h dz hφ]
  have identity := weak (fun p : Point => χ p.1*φ p.2) (product_test hχ hφ)
  simp_rw [partial_product_depth hφ.1] at identity
  have replace (v : SlabL2) (f : ℝ → ℝ) :
      (∫ p, h p.1*f p.2*v p ∂slabMeasure) =
        ∫ p, v p*(χ p.1*f p.2) ∂slabMeasure := by
    apply integral_congr_ae
    have horizontal := (Measure.quasiMeasurePreserving_fst
      (μ := horizontalMeasure) (ν := depthMeasure)).ae_eq
        (horizontalL2_coeFn χ hχ.1.continuous)
    filter_upwards [horizontal] with p hp
    change h p.1 = χ p.1 at hp
    rw [hp]
    ring
  rw [replace u, replace dz]
  exact identity

theorem projection_h1 {χ : (ℝ×ℝ) → ℝ} (hχ : IsHorizontalTest χ)
    {u dz : SlabL2} (weak : HasWeakPartial u dz 2) :
    IsH1Pair (projection (horizontalL2 χ hχ.1.continuous) u)
      (projection (horizontalL2 χ hχ.1.continuous) dz) := by
  exact ⟨Lp.memLp _, Lp.memLp _, projection_weak_depth hχ weak⟩

theorem projected_bottom_formula (h : TopL2) (u dz : SlabL2) :
    bottomFormula (projection h u) (projection h dz) = inner ℝ h (bottomTrace u dz) := by
  have one : inner ℝ oneProfile (projection h u) =
      ∫ r in (0:ℝ)..1, projection h u r := by
    rw [depth_inner_profile oneProfile oneProfile_coeFn]
    simp only [one_mul]
  rw [bottomTrace, inner_sub_right, moment_projection, moment_projection, one,
    depth_inner_profile weightProfile weightProfile_coeFn]
  rfl

theorem projected_top_formula (h : TopL2) (u dz : SlabL2) :
    topFormula (projection h u) (projection h dz) = inner ℝ h (topTrace u dz) := by
  have one : inner ℝ oneProfile (projection h dz) =
      ∫ r in (0:ℝ)..1, projection h dz r := by
    rw [depth_inner_profile oneProfile oneProfile_coeFn]
    simp only [one_mul]
  rw [topFormula, topTrace, inner_add_right, ← projected_bottom_formula,
    moment_projection, one]

theorem projected_representative_endpoints (h : TopL2) (u dz : SlabL2) :
    representative (projection h u) (projection h dz) 0 = inner ℝ h (bottomTrace u dz) ∧
    representative (projection h u) (projection h dz) 1 = inner ℝ h (topTrace u dz) := by
  constructor
  · rw [representative_bottom, projected_bottom_formula]
  · rw [representative_top, projected_top_formula]

theorem projected_weak_ftc {χ : (ℝ×ℝ) → ℝ} (hχ : IsHorizontalTest χ)
    {u dz : SlabL2} (weak : HasWeakPartial u dz 2) :
    projection (horizontalL2 χ hχ.1.continuous) u =ᵐ[depthMeasure]
      representative (projection (horizontalL2 χ hχ.1.continuous) u)
        (projection (horizontalL2 χ hχ.1.continuous) dz) :=
  weak_ftc (projection_h1 hχ weak)

end
end Navier.Semantics.FreeSurfaceWeakPeriodic
