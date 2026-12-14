import Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace.Primitive.WeakPairing

/-! Fubini cancellation for merely integrable weak fields. The tests are globally C¹,
so a univariate primitive of a compact test is itself an admissible plane test. -/

open Set MeasureTheory Function
open scoped ContDiff

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace

noncomputable section

open FrozenTrace (dot gradient)

/-- The vertical average of the horizontal weak flux vanishes almost everywhere.
Only global integrability of the horizontal component is needed. -/
theorem horizontal_marginal_eq_zero {w : ℂ → ℂ}
    (hw : Integrable (fun z => (w z).re))
    (htest : ∀ (φ : ℂ → ℝ), ContDiff ℝ 1 φ → (∫ z, dot (gradient φ z) (w z)) = 0) :
    ∀ᵐ x : ℝ, (∫ y : ℝ, (w ⟨x,y⟩).re) = 0 := by
  let F (p : ℝ × ℝ) := (w ⟨p.1,p.2⟩).re
  have hF : Integrable F (volume.prod volume) :=
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hw
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hF.integral_prod_left.locallyIntegrable
  intro g hg hc
  let q (x : ℝ) := ∫ t in 0..x, g t
  have hq (x : ℝ) : HasDerivAt q (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  let φ := q ∘ Complex.re
  have hp (z : ℂ) : HasFDerivAt φ (((ContinuousLinearMap.id ℝ ℝ).smulRight (g z.re)).comp
      Complex.reCLM) z := (hq z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  have hφ : ContDiff ℝ 1 φ := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    refine ⟨_, ?_, hp⟩
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      (hg.continuous.comp Complex.continuous_re)).clm_comp continuous_const
  have he (z : ℂ) : dot (gradient φ z) (w z) = g z.re * (w z).re := by
    simp [gradient, dot, (hp z).fderiv, ContinuousLinearMap.smulRight_apply]
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg.continuous
  have hi : Integrable (fun p : ℝ × ℝ => g p.1 * F p) (volume.prod volume) :=
    hF.bdd_mul (hg.continuous.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC p.1)
  have hz := htest φ hφ
  simp_rw [he] at hz
  calc
    (∫ x : ℝ, g x • ∫ y : ℝ, (w ⟨x,y⟩).re) =
        ∫ x : ℝ, ∫ y : ℝ, g x * F (x,y) := by simp [F, integral_const_mul]
    _ = ∫ p : ℝ × ℝ, g p.1 * F p := (integral_prod _ hi).symm
    _ = ∫ z : ℂ, g z.re * (w z).re :=
      Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding (fun z : ℂ => g z.re * (w z).re)
    _ = 0 := hz

/-- The same normalized coordinate primitive used for smooth fields vanishes below
and above the patch on almost every vertical line, including the entire upper tail. -/
theorem verticalPrimitive_zero_tails {w : ℂ → ℂ}
    (hw : Integrable (fun z => (w z).re))
    (hs : ∀ z : ℂ, z.im ∉ Ioc (0 : ℝ) 1 → (w z).re = 0)
    (htest : ∀ (φ : ℂ → ℝ), ContDiff ℝ 1 φ → (∫ z, dot (gradient φ z) (w z)) = 0) :
    ∀ᵐ x : ℝ, ∀ y : ℝ, y ≤ 0 ∨ 1 ≤ y → verticalPrimitive w ⟨x,y⟩ = 0 := by
  filter_upwards [horizontal_marginal_eq_zero hw htest] with x hx
  intro y hy
  rcases hy with hy | hy
  · unfold verticalPrimitive
    apply (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    rw [uIcc_of_ge hy] at ht
    exact hs _ (fun h => (not_lt_of_ge ht.2) h.1)
  · change (∫ t in 0..y, (w ⟨x,t⟩).re) = 0
    rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ y)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (0 : ℝ) y)
      (fun t ht => hs ⟨x,t⟩ (fun h => ht ⟨h.1, h.2.trans hy⟩))).trans hx

open Reflection
open FrozenTrace (Square)

/-- The representative assembled from the five physical half-open cells and set to zero
off their union. -/
def zeroExtension (v : Broken V) (z : ℂ) : ℂ :=
  ∑ i : Cell, (square i).cell.indicator (v i : ℂ → ℂ) z

theorem zeroExtension_on_cell (v : Broken V) {i : Cell} {z : ℂ} (hz : z ∈ (square i).cell) :
    zeroExtension v z = v i z := by
  unfold zeroExtension
  rw [Finset.sum_eq_single i, indicator_of_mem hz]
  · intro j _ hji
    exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (pairwise_disjoint_cells hji) hj hz) _
  · simp

theorem zeroExtension_off_cells (v : Broken V) (z : ℂ) (hz : z ∉ ⋃ i, (square i).cell) :
    zeroExtension v z = 0 :=
  Finset.sum_eq_zero (fun i _ => indicator_of_notMem (fun h => hz (mem_iUnion.mpr ⟨i,h⟩)) _)

theorem zeroExtension_ae (v : Broken V) (i : Cell) :
    (v i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] zeroExtension v := by
  filter_upwards [ae_restrict_mem (measurableSet_physicalCell i)] with z hz
  exact (zeroExtension_on_cell v hz).symm

theorem zeroExtension_memLp (v : Broken V) : MemLp (zeroExtension v) 2 volume :=
  memLp_finsetSum Finset.univ (fun i _ => (memLp_indicator_iff_restrict
    (measurableSet_physicalCell i)).mpr (Lp.memLp (v i)))

theorem zeroExtension_integrable (v : Broken V) : Integrable (zeroExtension v) := by
  apply integrable_finsetSum
  intro i _
  apply (integrable_indicator_iff (measurableSet_physicalCell i)).mpr
  letI : IsFiniteMeasure (volume.restrict (square i).cell) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (square i).cell_subset_closed).trans_lt
          (square i).compact_closed.measure_lt_top⟩
  exact (Lp.memLp (v i)).integrable (by norm_num)

/-- The broken vector energy is exactly the plane energy of its zero extension. -/
theorem zeroExtension_energy (v : Broken V) :
    (∫ z, ‖zeroExtension v z‖ ^ 2) = ‖v‖ ^ 2 := by
  have hsup (z : ℂ) (hz : z ∉ ⋃ i, (square i).cell) : ‖zeroExtension v z‖ ^ 2 = 0 := by
    simp [zeroExtension_off_cells v z hz]
  have hi := (memLp_two_iff_integrable_sq_norm (zeroExtension_memLp v).aestronglyMeasurable).mp
    (zeroExtension_memLp v)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsup,
    integral_iUnion_fintype measurableSet_physicalCell pairwise_disjoint_cells
      (fun _ => hi.integrableOn), PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [zeroExtension_ae v i] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

theorem zeroExtension_weak_pairing {v : Broken V} (hv : v ∈ RT0Weak.weakKernel)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) : (∫ z, dot (gradient φ z) (zeroExtension v z)) = 0 :=
  (plane_pairing_eq_physical_of_zero_extension (zeroExtension_off_cells v)
    (zeroExtension_ae v) φ hφ).trans ((RT0Weak.weakKernel_iff v).mp hv φ hφ)

private theorem cell_in_patch {z : ℂ} {i : Cell} (hz : z ∈ (square i).cell) :
    z ∈ Ioc (0 : ℝ) 2 ×ℂ Ioc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [square, Square.cell, Square.right, Square.top, Complex.mem_reProdIm] at hz <;>
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hz <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every actual weak-kernel vector, without a smoothness assumption, has a normalized
Fubini primitive vanishing off the rectangle on almost every vertical section. -/
theorem verticalPrimitive_zero_exterior_of_weakKernel {v : Broken V} (hv : v ∈ RT0Weak.weakKernel) :
    ∀ᵐ x : ℝ, ∀ y : ℝ, x ∉ Ioc (0 : ℝ) 2 ∨ y ≤ 0 ∨ 1 ≤ y →
      verticalPrimitive (zeroExtension v) ⟨x,y⟩ = 0 := by
  have hsup (z : ℂ) (hz : z ∉ Ioc (0 : ℝ) 2 ×ℂ Ioc (0 : ℝ) 1) : zeroExtension v z = 0 :=
    zeroExtension_off_cells _ _ (fun h => hz (let ⟨_, hi⟩ := mem_iUnion.mp h; cell_in_patch hi))
  have hzero (z : ℂ) (hz : z.im ∉ Ioc (0 : ℝ) 1) : (zeroExtension v z).re = 0 := by
    rw [hsup _ (fun h => hz h.2)]
    rfl
  have hi := Complex.reCLM.integrable_comp (zeroExtension_integrable v)
  filter_upwards [verticalPrimitive_zero_tails hi hzero (zeroExtension_weak_pairing hv)] with x hx
  intro y hy
  rcases hy with hy | hy
  · have h (t : ℝ) : zeroExtension v ⟨x,t⟩ = 0 := hsup _ (fun ht => hy ht.1)
    simp [verticalPrimitive, h]
  · exact hx y hy

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.WeakSpace
