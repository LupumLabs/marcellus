import Max.Remeshing.IndependentSlabGeometry

/-! The registered two-cell quadratic shear and its ambient physical measure. -/

namespace Max.CurvedSixthMoment

open MeasureTheory Set Matrix
open Max.IndependentSlabGeometry (jacobian inverseJacobian fieldPiola fieldPiola_coordinates)
open Max.MaskedGradientPatch (partialX partialY partialZ)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

abbrev Point := Max.CurvedSlabGeometry.Point
abbrev Vector3 := Max.CurvedSlabGeometry.Vector3

def height (x : ℝ) : ℝ := x ^ 2 / 4

private theorem height_continuous : Continuous height := by
  unfold height
  fun_prop

/-- The global shear uses the same physical (x) coordinate on both cells. -/
def chart : Point ≃ᵐ Point where
  toFun p := (p.1, p.2.1, p.2.2 + height p.1)
  invFun p := (p.1, p.2.1, p.2.2 - height p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.add (height_continuous.comp continuous_fst)))).measurable
  measurable_invFun := (continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.sub (height_continuous.comp continuous_fst)))).measurable

@[simp] theorem chart_apply (p : Point) : chart p = (p.1, p.2.1, p.2.2 + height p.1) := rfl

@[simp] theorem chart_symm_apply (p : Point) :
    chart.symm p = (p.1, p.2.1, p.2.2 - height p.1) := rfl

private theorem chart_continuous : Continuous chart :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.add (height_continuous.comp continuous_fst)))

theorem chart_measure_preserving : MeasurePreserving chart (volume : Measure Point) volume := by
  let assoc : (ℝ × ℝ) × ℝ ≃ᵐ Point := MeasurableEquiv.prodAssoc
  have assoc_preserving : MeasurePreserving assoc := volume_preserving_prodAssoc
  have shear_preserving : MeasurePreserving (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 + height p.1.1))
      volume volume :=
    (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
      (g := fun xy z => z + height xy.1)
      (continuous_snd.add (height_continuous.comp continuous_fst.fst)).measurable
      (ae_of_all _ fun xy => (measurePreserving_add_right (volume : Measure ℝ) (height xy.1)).map_eq)
  exact assoc_preserving.comp (shear_preserving.comp (MeasurePreserving.symm assoc assoc_preserving))

/-- Cell (j) uses unit reference coordinates and its own inverse. -/
def cellChart (j : ℝ) : Point ≃ Point where
  toFun p := chart (j + p.1, p.2.1, p.2.2)
  invFun p := (p.1 - j, p.2.1, p.2.2 - height p.1)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem cellChart_apply (j : ℝ) (p : Point) :
    cellChart j p = (j + p.1, p.2.1, p.2.2 + height (j + p.1)) := rfl

@[simp] theorem cellChart_symm_apply (j : ℝ) (p : Point) :
    (cellChart j).symm p = (p.1 - j, p.2.1, p.2.2 - height p.1) := rfl

theorem cellChart_partials (j : ℝ) (p : Point) (row column : Fin 3) :
    ![partialX, partialY, partialZ] column
      (fun q => ![(cellChart j q).1, (cellChart j q).2.1, (cellChart j q).2.2] row) p =
      jacobian ((j + p.1) / 2) row column := by
  have hx : HasDerivAt (fun t : ℝ => p.2.2 + height (j + t)) ((j + p.1) / 2) p.1 := by
    unfold height
    refine (((((hasDerivAt_id p.1).const_add j).pow 2).div_const 4).const_add p.2.2).congr_deriv ?_
    norm_num
    ring
  fin_cases row <;> fin_cases column <;>
    simp [jacobian, partialX, partialY, partialZ, hx.deriv]

theorem cellChart_det (j : ℝ) (p : Point) :
    (jacobian ((j + p.1) / 2)).det = 1 :=
  Max.IndependentSlabGeometry.jacobian_det _

/-- Half-open reference slabs allocate the shared interface once. -/
def refSlab (a b : ℝ) : Set Point :=
  Ioc a b ×ˢ (Ioc 0 1 ×ˢ Ioc 0 1)

def slab (a b : ℝ) : Set Point := chart '' refSlab a b

def domain : Set Point := slab 0 2

def central : Set Point := slab (1 / 2) (3 / 2)

def outer : Set Point := slab 0 (1 / 2) ∪ slab (3 / 2) 2

def physicalMeasure : Measure Point := volume.restrict domain

theorem mem_slab {a b : ℝ} {p : Point} :
    p ∈ slab a b ↔ p.1 ∈ Ioc a b ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧
      p.2.2 - height p.1 ∈ Ioc (0 : ℝ) 1 := by
  rw [slab, chart.image_eq_preimage_symm]
  rfl

theorem slab_measurable (a b : ℝ) : MeasurableSet (slab a b) :=
  chart.measurableSet_image.mpr
    (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))

theorem slab_mono {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) : slab a b ⊆ slab c d := by
  intro p hp
  rw [mem_slab] at hp ⊢
  exact ⟨⟨ha.trans_lt hp.1.1, hp.1.2.trans hb⟩, hp.2⟩

theorem slab_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    slab a c = slab a b ∪ slab b c := by
  unfold slab refSlab
  rw [← Set.image_union, ← Set.union_prod, Ioc_union_Ioc_eq_Ioc hab hbc]

theorem slab_disjoint {a b c d : ℝ} (hbc : b ≤ c) :
    Disjoint (slab a b) (slab c d) := by
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  exact Set.disjoint_left.mp (Ioc_disjoint_Ioc_of_le hbc) ((mem_slab.mp hp).1) ((mem_slab.mp hq).1)

theorem cellChart_image (j : ℝ) : cellChart j '' refSlab 0 1 = slab j (j + 1) := by
  ext p
  rw [Equiv.image_eq_preimage_symm, mem_preimage, mem_slab]
  simp only [cellChart_symm_apply, refSlab, mem_prod, mem_Ioc]
  constructor
  · intro h
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩
  · intro h
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩

theorem slab_volume (a b : ℝ) : volume (slab a b) = ENNReal.ofReal (b - a) := by
  have preserving := chart_measure_preserving.symm chart
  rw [slab, chart.image_eq_preimage_symm, preserving.measure_preimage_equiv]
  simp [refSlab, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]

theorem integrableOn_slab_of_continuous {f : Point → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntegrableOn f (slab a b) := by
  have compact : IsCompact (chart '' (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image chart_continuous
  exact (hf.continuousOn.integrableOn_compact compact).mono_set
    (Set.image_mono (Set.prod_mono Ioc_subset_Icc_self
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)))

/-- Both transverse fibers have measure one in the preserved physical volume. -/
theorem integral_slab (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ p in slab a b, f p.1) = ∫ x in a..b, f x := by
  rw [slab, chart_measure_preserving.setIntegral_image_emb chart.measurableEmbedding,
    intervalIntegral.integral_of_le hab]
  have tensor : (∫ p in refSlab a b, f p.1 * (fun _ : ℝ × ℝ => (1 : ℝ)) p.2
      ∂(volume.prod (volume : Measure (ℝ × ℝ)))) = ∫ x in Ioc a b, f x := by
    rw [refSlab, setIntegral_prod_mul f (fun _ : ℝ × ℝ => (1 : ℝ))]
    simp [Measure.volume_eq_prod, smul_eq_mul]
  simpa only [chart_apply, Measure.volume_eq_prod, mul_one] using tensor

end

end Max.CurvedSixthMoment

/-- info: 'Max.CurvedSixthMoment.cellChart_partials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSixthMoment.cellChart_partials

/-- info: 'Max.CurvedSixthMoment.integral_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSixthMoment.integral_slab
