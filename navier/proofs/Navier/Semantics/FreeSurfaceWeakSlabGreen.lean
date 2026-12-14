import Navier.Semantics.FreeSurfaceWeakPeriodic

/-! Projected physical Green identities derived from the independent periodic
distributional predicate. The weak field remains arbitrary. Vertical boundary
terms are the complete canonical projected top and bottom moment traces.
-/
namespace Navier.Semantics.FreeSurfaceWeakSlabGreen
open Set MeasureTheory FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakInterval FreeSurfaceWeakTrace FreeSurfaceWeakPrimitive
open FreeSurfaceWeakFTC FreeSurfaceWeakSlabLift FreeSurfaceWeakSlabMoments
open FreeSurfaceWeakPeriodic
open scoped Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

theorem actual_projection_pairing (χ : (ℝ×ℝ) → ℝ) (hχ : Continuous χ)
    (u : SlabL2) (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    (∫ r in (0:ℝ)..1, projection (horizontalL2 χ hχ) u r*ψ r) =
      ∫ p, χ p.1*ψ p.2*u p ∂slabMeasure := by
  rw [← depthIntegral_eq_interval,
    projection_profile_pairing (horizontalL2 χ hχ) u ψ hψ]
  apply integral_congr_ae
  have horizontal := (Measure.quasiMeasurePreserving_fst
    (μ := horizontalMeasure) (ν := depthMeasure)).ae_eq (horizontalL2_coeFn χ hχ)
  filter_upwards [horizontal] with p hp
  change horizontalL2 χ hχ p.1 = χ p.1 at hp
  rw [hp]

theorem actual_projection_test_pairing (χ : (ℝ×ℝ) → ℝ) (hχ : Continuous χ)
    (u : SlabL2) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    (∫ r, projection (horizontalL2 χ hχ) u r*φ r) =
      ∫ p, χ p.1*φ p.2*u p ∂slabMeasure := by
  rw [integral_eq_interval (fun r hr => by rw [test_zero_outside hφ hr, mul_zero])]
  exact actual_projection_pairing χ hχ u φ hφ.1.continuous

theorem vertical_green {χ : (ℝ×ℝ) → ℝ} (hχ : IsHorizontalTest χ)
    {u dz : SlabL2} (weak : HasWeakPartial u dz 2) {ψ ψ' : ℝ → ℝ}
    (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (derivative : ∀ r, HasDerivAt ψ (ψ' r) r) :
    (∫ p, χ p.1*ψ' p.2*u p ∂slabMeasure)+
      (∫ p, χ p.1*ψ p.2*dz p ∂slabMeasure) =
        inner ℝ (horizontalL2 χ hχ.1.continuous) (topTrace u dz)*ψ 1-
          inner ℝ (horizontalL2 χ hχ.1.continuous) (bottomTrace u dz)*ψ 0 := by
  have identity := FreeSurfaceWeakDepthGreen.weak_green (projection_h1 hχ weak)
    hψ hψ' derivative
  rw [actual_projection_pairing χ hχ.1.continuous u ψ' hψ',
    actual_projection_pairing χ hχ.1.continuous dz ψ hψ,
    projected_top_formula, projected_bottom_formula] at identity
  exact identity

theorem vertical_zero_bottom_top_stress {χ : (ℝ×ℝ) → ℝ} (hχ : IsHorizontalTest χ)
    {u dz : SlabL2} (weak : HasWeakPartial u dz 2) (bottom : bottomTrace u dz=0)
    {ψ ψ' : ℝ → ℝ} (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (derivative : ∀ r, HasDerivAt ψ (ψ' r) r) (topStress : ψ 1=0) :
    (∫ p, χ p.1*ψ' p.2*u p ∂slabMeasure)+
      (∫ p, χ p.1*ψ p.2*dz p ∂slabMeasure) = 0 := by
  have identity := vertical_green hχ weak hψ hψ' derivative
  rw [bottom, topStress, inner_zero_right, mul_zero, zero_mul, sub_self] at identity
  exact identity

theorem partial_product_horizontal {χ : (ℝ×ℝ) → ℝ} {φ : ℝ → ℝ}
    (j : Fin 3) (horizontal : j≠2) (p : Point) :
    testPartial (fun z : Point => χ z.1*φ z.2) j p =
      testPartial (fun z : Point => χ z.1) j p*φ p.2 := by
  fin_cases j
  · simp [testPartial, deriv_mul_const_field]
  · simp [testPartial, deriv_mul_const_field]
  · exact (horizontal rfl).elim

theorem horizontal_projection_relation {χ χ' : (ℝ×ℝ) → ℝ}
    (hχ : IsHorizontalTest χ) (hχ' : Continuous χ') (j : Fin 3) (horizontal : j≠2)
    (derivative : ∀ p, testPartial (fun z : Point => χ z.1) j p=χ' p.1)
    {u dj : SlabL2} (weak : HasWeakPartial u dj j) :
    projection (horizontalL2 χ' hχ') u =ᵐ[depthMeasure]
      fun r => -projection (horizontalL2 χ hχ.1.continuous) dj r := by
  let h := horizontalL2 χ hχ.1.continuous
  let hd := horizontalL2 χ' hχ'
  have uOn : IntegrableOn (projection hd u) (Icc (0:ℝ) 1) :=
    (Lp.memLp (projection hd u)).integrable (by norm_num)
  have dOn : IntegrableOn (projection h dj) (Icc (0:ℝ) 1) :=
    (Lp.memLp (projection h dj)).integrable (by norm_num)
  have relation : ∀ᵐ r, r ∈ depth → projection hd u r = -projection h dj r := by
    apply test_action_unique
      (uOn.locallyIntegrableOn.mono_set Ioo_subset_Icc_self)
      ((dOn.locallyIntegrableOn.mono_set Ioo_subset_Icc_self).neg)
    intro φ hφ
    have tested : (∫ r, projection hd u r*φ r) = ∫ r, (-projection h dj r)*φ r := by
      have negative : (∫ r, (-projection h dj r)*φ r) = -(∫ r, projection h dj r*φ r) := by
        simp_rw [neg_mul, integral_neg]
      rw [negative, actual_projection_test_pairing χ' hχ' u hφ,
        actual_projection_test_pairing χ hχ.1.continuous dj hφ]
      have identity := weak (fun p : Point => χ p.1*φ p.2) (product_test hχ hφ)
      simp_rw [partial_product_horizontal j horizontal, derivative] at identity
      simpa only [mul_comm, mul_left_comm, mul_assoc] using identity
    simpa only [mul_comm, Pi.neg_apply] using tested
  have openEquality : projection hd u =ᵐ[volume.restrict depth] fun r => -projection h dj r :=
    (ae_restrict_iff' isOpen_Ioo.measurableSet).mpr relation
  change projection hd u =ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun r => -projection h dj r
  rw [← Measure.restrict_congr_set
    (Ioo_ae_eq_Icc : Ioo (0:ℝ) 1 =ᵐ[volume] Icc 0 1)]
  exact openEquality

theorem horizontal_green {χ χ' : (ℝ×ℝ) → ℝ}
    (hχ : IsHorizontalTest χ) (hχ' : Continuous χ') (j : Fin 3) (horizontal : j≠2)
    (derivative : ∀ p, testPartial (fun z : Point => χ z.1) j p=χ' p.1)
    {u dj : SlabL2} (weak : HasWeakPartial u dj j) (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    (∫ p, χ' p.1*ψ p.2*u p ∂slabMeasure)+
      (∫ p, χ p.1*ψ p.2*dj p ∂slabMeasure) = 0 := by
  have relation := horizontal_projection_relation hχ hχ' j horizontal derivative weak
  have action : (∫ r, projection (horizontalL2 χ' hχ') u r*ψ r ∂depthMeasure) =
      -(∫ r, projection (horizontalL2 χ hχ.1.continuous) dj r*ψ r ∂depthMeasure) := by
    calc
      _ = ∫ r, (-projection (horizontalL2 χ hχ.1.continuous) dj r)*ψ r ∂depthMeasure := by
        apply integral_congr_ae
        filter_upwards [relation] with r hr
        rw [hr]
      _ = _ := by simp_rw [neg_mul, integral_neg]
  rw [depthIntegral_eq_interval, depthIntegral_eq_interval,
    actual_projection_pairing χ' hχ' u ψ hψ,
    actual_projection_pairing χ hχ.1.continuous dj ψ hψ] at action
  linarith

end
end Navier.Semantics.FreeSurfaceWeakSlabGreen
