import Navier.HangingFaceFlux.RepairContract.RectangularSweep.SquareLift.Traces

/-! The square partitions and volume-preserving changes of variables of the folds. -/

open MeasureTheory Set

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.SquareLift

noncomputable section

def unitSquare : Set ℂ := TargetGap.unitSquare.interior

@[simp] theorem mem_unitSquare {z : ℂ} :
    z ∈ unitSquare ↔ (0 < z.re ∧ z.re < 1) ∧ (0 < z.im ∧ z.im < 1) := by
  change (_ ∧ z.re < 0 + 1) ∧ (_ ∧ z.im < 0 + 1) ↔ _
  simp only [TargetGap.unitSquare, zero_add]

theorem unitSquare_open : IsOpen unitSquare := by
  rw [show unitSquare = Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    from Set.ext (fun _ => mem_unitSquare)]
  exact (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous

theorem unitSquare_integrable {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f unitSquare :=
  (hf.continuousOn.integrableOn_compact TargetGap.unitSquare.compact_closed).mono_set
    TargetGap.unitSquare.interior_subset_closed

def lowerHalf : Set ℂ := unitSquare ∩ {z | z.re + z.im < 1}
def upperHalf : Set ℂ := unitSquare ∩ {z | 1 < z.re + z.im}

def topTriangle : Set ℂ := upperHalf ∩ {z | z.re < z.im}
def leftTriangle : Set ℂ := lowerHalf ∩ {z | z.re < z.im}
def rightTriangle : Set ℂ := upperHalf ∩ {z | z.im < z.re}
def bottomTriangle : Set ℂ := lowerHalf ∩ {z | z.im < z.re}

theorem lowerHalf_open : IsOpen lowerHalf :=
  unitSquare_open.inter (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const)

theorem upperHalf_open : IsOpen upperHalf :=
  unitSquare_open.inter (isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im))

theorem topTriangle_open : IsOpen topTriangle :=
  upperHalf_open.inter (isOpen_lt Complex.continuous_re Complex.continuous_im)

theorem leftTriangle_open : IsOpen leftTriangle :=
  lowerHalf_open.inter (isOpen_lt Complex.continuous_re Complex.continuous_im)

theorem rightTriangle_open : IsOpen rightTriangle :=
  upperHalf_open.inter (isOpen_lt Complex.continuous_im Complex.continuous_re)

theorem bottomTriangle_open : IsOpen bottomTriangle :=
  lowerHalf_open.inter (isOpen_lt Complex.continuous_im Complex.continuous_re)

private theorem coordinateGraph_null {f : ℝ → ℝ} (hf : Continuous f) :
    volume {z : ℂ | z.im = f z.re} = 0 := by
  let s : Set (ℝ × ℝ) := {a | a.2 = f a.1}
  have hs : MeasurableSet s := measurableSet_eq_fun measurable_snd (hf.measurable.comp measurable_fst)
  change volume (Complex.measurableEquivRealProd ⁻¹' s) = 0
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hs.nullMeasurableSet]
  change (volume.prod volume) s = 0
  apply Measure.measure_prod_null_of_ae_null hs (ae_of_all _ fun x => ?_)
  change volume ({f x} : Set ℝ) = 0
  rw [measure_singleton]

private theorem ae_off_diagonal : ∀ᵐ z : ℂ ∂volume, z.re ≠ z.im := by
  rw [ae_iff]
  have h : {z : ℂ | z.re = z.im} = {z : ℂ | z.im = id z.re} :=
    Set.ext (fun _ => Eq.comm)
  simp only [not_not, h]
  exact coordinateGraph_null continuous_id

private theorem ae_off_antiDiagonal : ∀ᵐ z : ℂ ∂volume, z.re + z.im ≠ 1 := by
  rw [ae_iff]
  simp only [not_not]
  have h : {z : ℂ | z.re + z.im = 1} = {z : ℂ | z.im = 1 - z.re} := by
    ext z
    simp only [mem_setOf_eq]
    constructor <;> intro hz <;> linarith
  rw [h]
  exact coordinateGraph_null (continuous_const.sub continuous_id)

theorem unitSquare_ae_halves : unitSquare =ᵐ[volume] (lowerHalf ∪ upperHalf : Set ℂ) := by
  filter_upwards [ae_off_antiDiagonal] with z hz
  apply propext
  change (z ∈ unitSquare) ↔
    (z ∈ unitSquare ∧ z.re + z.im < 1) ∨ (z ∈ unitSquare ∧ 1 < z.re + z.im)
  constructor
  · intro h
    rcases lt_or_gt_of_ne hz with k | k
    · exact Or.inl ⟨h, k⟩
    · exact Or.inr ⟨h, k⟩
  · exact fun h => h.elim And.left And.left

theorem unitSquare_ae_triangles :
    unitSquare =ᵐ[volume] (topTriangle ∪ (leftTriangle ∪ (rightTriangle ∪ bottomTriangle)) : Set ℂ) := by
  filter_upwards [ae_off_antiDiagonal, ae_off_diagonal] with z ha hd
  apply propext
  change (z ∈ unitSquare) ↔
    ((z ∈ unitSquare ∧ 1 < z.re + z.im) ∧ z.re < z.im) ∨
    ((z ∈ unitSquare ∧ z.re + z.im < 1) ∧ z.re < z.im) ∨
    ((z ∈ unitSquare ∧ 1 < z.re + z.im) ∧ z.im < z.re) ∨
    ((z ∈ unitSquare ∧ z.re + z.im < 1) ∧ z.im < z.re)
  constructor
  · intro h
    rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hd with hd' | hd'
    · exact Or.inr (Or.inl ⟨⟨h, ha'⟩, hd'⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨⟨h, ha'⟩, hd'⟩))
    · exact Or.inl ⟨⟨h, ha'⟩, hd'⟩
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h, ha'⟩, hd'⟩))
  · rintro (h | h | h | h) <;> exact h.1.1

theorem integral_halves (f : ℂ → ℝ)
    (hl : IntegrableOn f lowerHalf) (hu : IntegrableOn f upperHalf) :
    (∫ z in unitSquare, f z) = (∫ z in lowerHalf, f z) + ∫ z in upperHalf, f z := by
  rw [setIntegral_congr_set unitSquare_ae_halves]
  refine setIntegral_union ?_ upperHalf_open.measurableSet hl hu
  exact Set.disjoint_left.mpr fun z ha hb =>
    lt_asymm (show z.re + z.im < 1 from ha.2) (show 1 < z.re + z.im from hb.2)

theorem integral_triangles (f : ℂ → ℝ) (ht : IntegrableOn f topTriangle)
    (hl : IntegrableOn f leftTriangle) (hr : IntegrableOn f rightTriangle)
    (hb : IntegrableOn f bottomTriangle) :
    (∫ z in unitSquare, f z) = (∫ z in topTriangle, f z) + ((∫ z in leftTriangle, f z) +
      ((∫ z in rightTriangle, f z) + ∫ z in bottomTriangle, f z)) := by
  have htl : Disjoint topTriangle leftTriangle :=
    Set.disjoint_left.mpr fun z ha hb' =>
      lt_asymm (show 1 < z.re + z.im from ha.1.2) (show z.re + z.im < 1 from hb'.1.2)
  have htr : Disjoint topTriangle rightTriangle :=
    Set.disjoint_left.mpr fun z ha hb' =>
      lt_asymm (show z.re < z.im from ha.2) (show z.im < z.re from hb'.2)
  have htb : Disjoint topTriangle bottomTriangle :=
    Set.disjoint_left.mpr fun z ha hb' =>
      lt_asymm (show 1 < z.re + z.im from ha.1.2) (show z.re + z.im < 1 from hb'.1.2)
  have hlr : Disjoint leftTriangle rightTriangle :=
    Set.disjoint_left.mpr fun z ha hb' =>
      lt_asymm (show z.re + z.im < 1 from ha.1.2) (show 1 < z.re + z.im from hb'.1.2)
  have hlb : Disjoint leftTriangle bottomTriangle :=
    Set.disjoint_left.mpr fun z ha hb' =>
      lt_asymm (show z.re < z.im from ha.2) (show z.im < z.re from hb'.2)
  have hrb : Disjoint rightTriangle bottomTriangle :=
    Set.disjoint_left.mpr fun z ha hb' =>
      lt_asymm (show 1 < z.re + z.im from ha.1.2) (show z.re + z.im < 1 from hb'.1.2)
  have hs := rightTriangle_open.measurableSet.union bottomTriangle_open.measurableSet
  rw [setIntegral_congr_set unitSquare_ae_triangles,
    setIntegral_union (disjoint_union_right.mpr ⟨htl, disjoint_union_right.mpr ⟨htr, htb⟩⟩)
      (leftTriangle_open.measurableSet.union hs) ht (hl.union (hr.union hb)),
    setIntegral_union (disjoint_union_right.mpr ⟨hlr, hlb⟩) hs hl (hr.union hb),
    setIntegral_union hrb bottomTriangle_open.measurableSet hr hb]

@[simp] theorem diagonal_re (z : ℂ) : (diagonal z).re = z.im := rfl
@[simp] theorem diagonal_im (z : ℂ) : (diagonal z).im = z.re := rfl
@[simp] theorem halfTurn_re (z : ℂ) : (halfTurn z).re = 1 - z.re := rfl
@[simp] theorem halfTurn_im (z : ℂ) : (halfTurn z).im = 1 - z.im := rfl
@[simp] theorem antiDiagonal_re (z : ℂ) : (antiDiagonal z).re = 1 - z.im := rfl
@[simp] theorem antiDiagonal_im (z : ℂ) : (antiDiagonal z).im = 1 - z.re := rfl

@[simp] theorem diagonal_mem_unitSquare {z : ℂ} :
    diagonal z ∈ unitSquare ↔ z ∈ unitSquare := by
  simp only [mem_unitSquare, diagonal_re, diagonal_im]
  exact and_comm

@[simp] theorem halfTurn_mem_unitSquare {z : ℂ} :
    halfTurn z ∈ unitSquare ↔ z ∈ unitSquare := by
  simp only [mem_unitSquare, halfTurn_re, halfTurn_im]
  constructor <;> rintro ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

@[simp] theorem antiDiagonal_mem_unitSquare {z : ℂ} :
    antiDiagonal z ∈ unitSquare ↔ z ∈ unitSquare := by
  simp only [antiDiagonal, halfTurn_mem_unitSquare, diagonal_mem_unitSquare]

theorem antiDiagonal_preimage_lowerHalf : antiDiagonal ⁻¹' lowerHalf = upperHalf := by
  ext z
  simp only [mem_preimage, lowerHalf, upperHalf, mem_inter_iff, mem_setOf_eq,
    antiDiagonal_mem_unitSquare, antiDiagonal_re, antiDiagonal_im]
  constructor <;> rintro ⟨hz, h⟩ <;> exact ⟨hz, by linarith⟩

theorem antiDiagonal_preimage_leftTriangle : antiDiagonal ⁻¹' leftTriangle = topTriangle := by
  ext z
  simp only [mem_preimage, leftTriangle, topTriangle, mem_inter_iff, mem_setOf_eq,
    show (antiDiagonal z ∈ lowerHalf) ↔ z ∈ upperHalf by
      rw [← antiDiagonal_preimage_lowerHalf]; rfl, antiDiagonal_re, antiDiagonal_im]
  constructor <;> rintro ⟨hz, h⟩ <;> exact ⟨hz, by linarith⟩

theorem diagonal_preimage_rightTriangle : diagonal ⁻¹' rightTriangle = topTriangle := by
  ext z
  simp only [rightTriangle, topTriangle, upperHalf, mem_preimage, mem_inter_iff, mem_setOf_eq,
    diagonal_mem_unitSquare, diagonal_re, diagonal_im, add_comm]

theorem halfTurn_preimage_bottomTriangle : halfTurn ⁻¹' bottomTriangle = topTriangle := by
  ext z
  simp only [mem_preimage, bottomTriangle, topTriangle, upperHalf, lowerHalf, mem_inter_iff,
    mem_setOf_eq, halfTurn_mem_unitSquare, halfTurn_re, halfTurn_im]
  constructor <;> rintro ⟨⟨hz, h⟩, k⟩ <;> exact ⟨⟨hz, by linarith⟩, by linarith⟩

private def diagonalEquiv : ℂ ≃ᵐ ℂ :=
  (Complex.measurableEquivRealProd.trans (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))).trans
    Complex.measurableEquivRealProd.symm

theorem diagonal_measurableEmbedding : MeasurableEmbedding diagonal :=
  diagonalEquiv.measurableEmbedding

theorem halfTurn_measurableEmbedding : MeasurableEmbedding halfTurn :=
  (Reflection.chart_isometry (some 1) (some 1)).isClosedEmbedding.measurableEmbedding

theorem antiDiagonal_measurableEmbedding : MeasurableEmbedding antiDiagonal :=
  halfTurn_measurableEmbedding.comp diagonal_measurableEmbedding

theorem diagonal_measurePreserving : MeasurePreserving diagonal :=
  Complex.volume_preserving_equiv_real_prod.symm.comp
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
      Complex.volume_preserving_equiv_real_prod)

theorem halfTurn_measurePreserving : MeasurePreserving halfTurn := by
  have hneg : MeasurePreserving (fun x : ℝ => -1 * x) :=
    ⟨(continuous_const.mul continuous_id).measurable, by
      rw [Real.map_volume_mul_left (by norm_num)]
      norm_num⟩
  have h : MeasurePreserving (fun x : ℝ => 1 - x) := by
    simpa only [Function.comp_def, neg_one_mul, ← sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) 1).comp hneg
  exact Complex.volume_preserving_equiv_real_prod.symm.comp
    ((h.prod h).comp Complex.volume_preserving_equiv_real_prod)

theorem antiDiagonal_measurePreserving : MeasurePreserving antiDiagonal :=
  halfTurn_measurePreserving.comp diagonal_measurePreserving

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.SquareLift
