import Max.Remeshing.CurvedSlabGeometry

/-! A conductor and a field cell have separate vertical shear charts. Their
intersection is defined in ambient Cartesian volume and integrated on its
actual fibers. -/

namespace Max.IndependentSlabGeometry

open MeasureTheory Set Matrix
open Max.MaskedGradientPatch (partialX partialY partialZ divergence gradient)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

abbrev Point := Max.CurvedSlabGeometry.Point
abbrev Vector3 := Max.CurvedSlabGeometry.Vector3

def currentHeight (x : ℝ) : ℝ := x ^ 2
def fieldHeight (x : ℝ) : ℝ := x ^ 2 + x ^ 3 / 2

def currentSlope (x : ℝ) : ℝ := 2 * x
def fieldSlope (x : ℝ) : ℝ := 2 * x + 3 * x ^ 2 / 2

theorem current_height_derivative (x : ℝ) :
    HasDerivAt currentHeight (currentSlope x) x := by
  change HasDerivAt (fun y : ℝ => y ^ 2) _ _
  simpa [currentSlope, Pi.pow_def] using (hasDerivAt_id x).pow 2

theorem field_height_derivative (x : ℝ) :
    HasDerivAt fieldHeight (fieldSlope x) x := by
  change HasDerivAt (fun y : ℝ => y ^ 2 + y ^ 3 / 2) _ _
  simpa [fieldSlope, Pi.add_def, Pi.pow_def] using
    ((hasDerivAt_id x).pow 2).add (((hasDerivAt_id x).pow 3).div_const 2)

private def verticalChart (height : ℝ → ℝ) (continuous_height : Continuous height) : Point ≃ᵐ Point where
  toFun p := (p.1, p.2.1, p.2.2 + height p.1)
  invFun p := (p.1, p.2.1, p.2.2 - height p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.add (continuous_height.comp continuous_fst)))).measurable
  measurable_invFun := (continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.sub (continuous_height.comp continuous_fst)))).measurable

private theorem verticalChart_measure_preserving (height : ℝ → ℝ) (continuous_height : Continuous height) :
    MeasurePreserving (verticalChart height continuous_height) (volume : Measure Point) volume := by
  let assoc : (ℝ × ℝ) × ℝ ≃ᵐ Point := MeasurableEquiv.prodAssoc
  have assoc_preserving : MeasurePreserving assoc := volume_preserving_prodAssoc
  have shear_preserving : MeasurePreserving (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 + height p.1.1))
      volume volume := by
    exact (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
      (g := fun xy z => z + height xy.1)
      (continuous_snd.add (continuous_height.comp continuous_fst.fst)).measurable
      (ae_of_all _ fun xy => (measurePreserving_add_right (volume : Measure ℝ) (height xy.1)).map_eq)
  exact assoc_preserving.comp (shear_preserving.comp (MeasurePreserving.symm assoc assoc_preserving))

private theorem currentHeight_continuous : Continuous currentHeight := by
  unfold currentHeight
  fun_prop

private theorem fieldHeight_continuous : Continuous fieldHeight := by
  unfold fieldHeight
  fun_prop

def currentChart : Point ≃ᵐ Point := verticalChart currentHeight currentHeight_continuous
def fieldChart : Point ≃ᵐ Point := verticalChart fieldHeight fieldHeight_continuous

@[simp] theorem currentChart_apply (p : Point) :
    currentChart p = (p.1, p.2.1, p.2.2 + currentHeight p.1) := rfl

@[simp] theorem fieldChart_apply (p : Point) :
    fieldChart p = (p.1, p.2.1, p.2.2 + fieldHeight p.1) := rfl

@[simp] theorem currentChart_symm_apply (p : Point) :
    currentChart.symm p = (p.1, p.2.1, p.2.2 - currentHeight p.1) := rfl

@[simp] theorem fieldChart_symm_apply (p : Point) :
    fieldChart.symm p = (p.1, p.2.1, p.2.2 - fieldHeight p.1) := rfl

theorem current_chart_measure_preserving :
    MeasurePreserving currentChart (volume : Measure Point) volume :=
  verticalChart_measure_preserving currentHeight currentHeight_continuous

theorem field_chart_measure_preserving :
    MeasurePreserving fieldChart (volume : Measure Point) volume :=
  verticalChart_measure_preserving fieldHeight fieldHeight_continuous

theorem charts_distinct : currentChart ≠ fieldChart := by
  intro equal
  have heights := congrArg (fun e : Point ≃ᵐ Point => (e (1, 1, 1)).2.2) equal
  norm_num [currentHeight, fieldHeight] at heights

/-- The lower faces have the same height and tangent plane at the crossing. -/
theorem branches_tangent : currentHeight 0 = fieldHeight 0 ∧
    deriv currentHeight 0 = deriv fieldHeight 0 := by
  rw [(current_height_derivative 0).deriv, (field_height_derivative 0).deriv]
  norm_num [currentHeight, fieldHeight, currentSlope, fieldSlope]

theorem field_height_lt_current {x : ℝ} (hx : x < 0) : fieldHeight x < currentHeight x := by
  have cube := pow_pos (neg_pos.mpr hx) 3
  unfold fieldHeight currentHeight
  nlinarith only [cube]

theorem current_height_lt_field {x : ℝ} (hx : 0 < x) : currentHeight x < fieldHeight x := by
  unfold fieldHeight currentHeight
  linarith only [pow_pos hx 3]

/-- One vertical shift, with horizontal coordinates fixed, cannot make both
bottom graphs affine. Their difference on the overlap in x is cubic. -/
theorem no_common_vertical_shear :
    ¬ ∃ (shift : ℝ → ℝ) (a b c d : ℝ),
      (∀ x ∈ Ioc (-1 : ℝ) 1, currentHeight x - shift x = a * x + b) ∧
      (∀ x ∈ Ioc (-1 : ℝ) 1, fieldHeight x - shift x = c * x + d) := by
  rintro ⟨shift, a, b, c, d, current_affine, field_affine⟩
  have gap (x : ℝ) (hx : x ∈ Ioc (-1 : ℝ) 1) : x ^ 3 / 2 = (c - a) * x + (d - b) := by
    have hl := current_affine x hx
    have hr := field_affine x hx
    unfold currentHeight at hl
    unfold fieldHeight at hr
    nlinarith only [hl, hr]
  have zero := gap 0 (by norm_num)
  have half := gap (1 / 2) (by norm_num)
  have one := gap 1 (by norm_num)
  norm_num at zero half one
  linarith only [zero, half, one]

def referenceCell : Set Point := Ioc (-1 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)

def currentDomain : Set Point := currentChart '' referenceCell
def fieldDomain : Set Point := fieldChart '' referenceCell

def fiberCell (lo hi : ℝ) (lower upper : ℝ → ℝ) : Set Point :=
  {p | p.1 ∈ Ioc lo hi ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.2 ∈ Ioc (lower p.1) (upper p.1)}

private theorem verticalChart_image (height : ℝ → ℝ) (hc : Continuous height) :
    verticalChart height hc '' referenceCell = fiberCell (-1) 1 height (fun x => 1 + height x) := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  ext p
  change p.1 ∈ Ioc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧
    p.2.2 - height p.1 ∈ Ioc (0 : ℝ) 1 ↔
      p.1 ∈ Ioc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧
        p.2.2 ∈ Ioc (height p.1) (1 + height p.1)
  simp only [and_congr_right_iff, mem_Ioc]
  intro _ _
  constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith

theorem mem_currentDomain (p : Point) : p ∈ currentDomain ↔
    p.1 ∈ Ioc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧
      p.2.2 ∈ Ioc (currentHeight p.1) (1 + currentHeight p.1) := by
  rw [currentDomain, currentChart, verticalChart_image]
  rfl

theorem mem_fieldDomain (p : Point) : p ∈ fieldDomain ↔
    p.1 ∈ Ioc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧
      p.2.2 ∈ Ioc (fieldHeight p.1) (1 + fieldHeight p.1) := by
  rw [fieldDomain, fieldChart, verticalChart_image]
  rfl

private theorem referenceCell_measurable : MeasurableSet referenceCell :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)

theorem currentDomain_measurable : MeasurableSet currentDomain :=
  currentChart.measurableSet_image.mpr referenceCell_measurable

theorem fieldDomain_measurable : MeasurableSet fieldDomain :=
  fieldChart.measurableSet_image.mpr referenceCell_measurable

def intersection : Set Point := currentDomain ∩ fieldDomain

def intersectionLeft : Set Point := fiberCell (-1) 0 currentHeight (fun x => 1 + fieldHeight x)
def intersectionRight : Set Point := fiberCell 0 1 fieldHeight (fun x => 1 + currentHeight x)

theorem intersection_fibers : intersection = fiberCell (-1) 1
    (fun x => max (currentHeight x) (fieldHeight x))
    (fun x => 1 + min (currentHeight x) (fieldHeight x)) := by
  ext p
  simp only [intersection, mem_inter_iff, mem_currentDomain, mem_fieldDomain, fiberCell, mem_setOf_eq,
    mem_Ioc, max_lt_iff, ← min_add_add_left, le_min_iff]
  tauto

theorem intersection_partition : intersection = intersectionLeft ∪ intersectionRight ∧
    Disjoint intersectionLeft intersectionRight := by
  constructor
  · rw [intersection_fibers]
    ext p
    by_cases left : p.1 ≤ 0
    · have ordered : fieldHeight p.1 ≤ currentHeight p.1 := by
        rcases left.lt_or_eq with neg | zero
        · exact (field_height_lt_current neg).le
        · simp [zero, currentHeight, fieldHeight]
      simp only [intersectionLeft, intersectionRight, fiberCell, mem_setOf_eq, mem_union,
        max_eq_left ordered, min_eq_right ordered]
      simp [left, not_lt_of_ge left, left.trans (by norm_num : (0 : ℝ) ≤ 1)]
    · have pos := lt_of_not_ge left
      have ordered := (current_height_lt_field pos).le
      simp only [intersectionLeft, intersectionRight, fiberCell, mem_setOf_eq, mem_union,
        max_eq_right ordered, min_eq_left ordered]
      simp [left, pos, (by norm_num : (-1 : ℝ) < 0).trans pos]
  · rw [Set.disjoint_left]
    intro p left right
    exact (not_lt_of_ge left.1.2) right.1.1

theorem intersection_measurable : MeasurableSet intersection :=
  currentDomain_measurable.inter fieldDomain_measurable

private theorem fiberCell_measurable (lo hi : ℝ) {lower upper : ℝ → ℝ}
    (hl : Continuous lower) (hu : Continuous upper) : MeasurableSet (fiberCell lo hi lower upper) :=
  (continuous_fst.measurable measurableSet_Ioc).inter
    ((continuous_snd.fst.measurable measurableSet_Ioc).inter
      ((measurableSet_lt (hl.comp continuous_fst).measurable continuous_snd.snd.measurable).inter
        (measurableSet_le continuous_snd.snd.measurable (hu.comp continuous_fst).measurable)))

theorem intersectionLeft_measurable : MeasurableSet intersectionLeft :=
  fiberCell_measurable (-1) 0 currentHeight_continuous (continuous_const.add fieldHeight_continuous)

theorem intersectionRight_measurable : MeasurableSet intersectionRight :=
  fiberCell_measurable 0 1 fieldHeight_continuous (continuous_const.add currentHeight_continuous)

theorem integral_current_parent (f : Point → ℝ) :
    (∫ p in currentDomain, f p) = ∫ p in referenceCell, f (currentChart p) :=
  current_chart_measure_preserving.setIntegral_image_emb currentChart.measurableEmbedding f referenceCell

theorem integral_field_parent (f : Point → ℝ) :
    (∫ p in fieldDomain, f p) = ∫ p in referenceCell, f (fieldChart p) :=
  field_chart_measure_preserving.setIntegral_image_emb fieldChart.measurableEmbedding f referenceCell

private theorem integral_reference_x (f : ℝ → ℝ) :
    (∫ p in referenceCell, f p.1) = ∫ x in (-1 : ℝ)..1, f x := by
  calc
    _ = ∫ p in referenceCell, f p.1 * (fun _ : ℝ × ℝ => (1 : ℝ)) p.2 := by simp
    _ = _ := by
      change (∫ p in Ioc (-1 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1),
        f p.1 * (fun _ : ℝ × ℝ => (1 : ℝ)) p.2 ∂(volume.prod volume)) = _
      rw [setIntegral_prod_mul f (fun _ : ℝ × ℝ => (1 : ℝ)), setIntegral_const,
        Measure.volume_eq_prod, measureReal_prod_prod,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      norm_num [Real.volume_real_Ioc, smul_eq_mul]

theorem integral_current_x (f : ℝ → ℝ) :
    (∫ p in currentDomain, f p.1) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [integral_current_parent]
  exact integral_reference_x f

theorem integral_field_x (f : ℝ → ℝ) :
    (∫ p in fieldDomain, f p.1) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [integral_field_parent]
  exact integral_reference_x f

private theorem fiberCell_integrable (lo hi : ℝ) {lower upper : ℝ → ℝ} {f : Point → ℝ}
    (hl : Continuous lower) (hu : Continuous upper) (hf : Continuous f) :
    IntegrableOn f (fiberCell lo hi lower upper) := by
  obtain ⟨bottom, hb⟩ := (isCompact_Icc.image hl).bddBelow (s := lower '' Icc lo hi)
  obtain ⟨top, ht⟩ := (isCompact_Icc.image hu).bddAbove (s := upper '' Icc lo hi)
  apply (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
  intro p hp
  have horizontal : p.1 ∈ Icc lo hi := Ioc_subset_Icc_self hp.1
  exact ⟨horizontal, Ioc_subset_Icc_self hp.2.1,
    (hb (mem_image_of_mem lower horizontal)).trans hp.2.2.1.le,
    hp.2.2.2.trans (ht (mem_image_of_mem upper horizontal))⟩

/-- The unit y sections reduce ambient work to iterated x and z integrals. -/
theorem integral_fiberCell_xz (lo hi : ℝ) {lower upper : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hl : Continuous lower) (hu : Continuous upper) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (limits : lo ≤ hi)
    (ordered : ∀ x ∈ Ioc lo hi, lower x ≤ upper x) :
    (∫ p in fiberCell lo hi lower upper, f p.1 p.2.2) =
      ∫ x in lo..hi, ∫ z in lower x..upper x, f x z := by
  let s := fiberCell lo hi lower upper
  have measurable : MeasurableSet s := fiberCell_measurable lo hi hl hu
  have integrable : Integrable (s.indicator (fun p : Point => f p.1 p.2.2))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
    (integrable_indicator_iff measurable).mpr
      (fiberCell_integrable lo hi hl hu (hf.comp (continuous_fst.prodMk continuous_snd.snd)))
  change (∫ p in s, f p.1 p.2.2) = _
  rw [intervalIntegral.integral_of_le limits, ← integral_indicator measurable,
    ← integral_indicator measurableSet_Ioc, Measure.volume_eq_prod, integral_prod _ integrable]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ioc lo hi
  · rw [indicator_of_mem hx]
    have fiber_indicator : (fun q : ℝ × ℝ => s.indicator (fun p : Point => f p.1 p.2.2) (x, q)) =
        (Ioc (0 : ℝ) 1 ×ˢ Ioc (lower x) (upper x)).indicator (fun q => f x q.2) := by
      funext q
      have membership : (x, q) ∈ s ↔ q ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (lower x) (upper x) := by
        change x ∈ Ioc lo hi ∧ q.1 ∈ Ioc (0 : ℝ) 1 ∧ q.2 ∈ Ioc (lower x) (upper x) ↔ _
        simp only [hx, true_and, mem_prod]
      by_cases in_section : q ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (lower x) (upper x)
      · rw [indicator_of_mem (membership.mpr in_section), indicator_of_mem in_section]
      · rw [indicator_of_notMem (fun hp => in_section (membership.mp hp)), indicator_of_notMem in_section]
    rw [fiber_indicator, integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
      intervalIntegral.integral_of_le (ordered x hx)]
    calc
      _ = ∫ q in (Ioc (0 : ℝ) 1 ×ˢ Ioc (lower x) (upper x)),
          (fun _ : ℝ => (1 : ℝ)) q.1 * f x q.2 := by simp
      _ = _ := by
        rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun _ : ℝ => (1 : ℝ)) (f x), setIntegral_const]
        norm_num [Real.volume_real_Ioc, smul_eq_mul]
  · rw [indicator_of_notMem hx]
    have fiber_indicator :
        (fun q : ℝ × ℝ => s.indicator (fun p : Point => f p.1 p.2.2) (x, q)) = fun _ => 0 := by
      funext q
      exact indicator_of_notMem (fun belongs => hx belongs.1) _
    simp [fiber_indicator]

/-- An x-only density is multiplied by the pointwise width of the z section. -/
theorem integral_fiberCell (lo hi : ℝ) {lower upper f : ℝ → ℝ}
    (hl : Continuous lower) (hu : Continuous upper) (hf : Continuous f) (limits : lo ≤ hi)
    (ordered : ∀ x ∈ Ioc lo hi, lower x ≤ upper x) :
    (∫ p in fiberCell lo hi lower upper, f p.1) =
      ∫ x in lo..hi, f x * (upper x - lower x) := by
  rw [integral_fiberCell_xz lo hi (f := fun x _ => f x) hl hu (hf.comp continuous_fst) limits ordered]
  simp_rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (upper _ - lower _)]

private theorem left_ordered (x : ℝ) (hx : x ∈ Ioc (-1 : ℝ) 0) :
    currentHeight x ≤ 1 + fieldHeight x := by
  have cube := pow_le_pow_left₀ (neg_nonneg.mpr hx.2) (by linarith only [hx.1] : -x ≤ 1) 3
  unfold currentHeight fieldHeight
  nlinarith only [cube]

private theorem right_ordered (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    fieldHeight x ≤ 1 + currentHeight x := by
  have cube := pow_le_pow_left₀ hx.1.le hx.2 3
  unfold currentHeight fieldHeight
  nlinarith only [cube]

theorem integral_intersection_left_xz (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ p in intersectionLeft, f p.1 p.2.2) =
      ∫ x in (-1 : ℝ)..0, ∫ z in currentHeight x..(1 + fieldHeight x), f x z :=
  integral_fiberCell_xz (-1) 0 currentHeight_continuous (continuous_const.add fieldHeight_continuous)
    hf (by norm_num) left_ordered

theorem integral_intersection_right_xz (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ p in intersectionRight, f p.1 p.2.2) =
      ∫ x in (0 : ℝ)..1, ∫ z in fieldHeight x..(1 + currentHeight x), f x z :=
  integral_fiberCell_xz 0 1 fieldHeight_continuous (continuous_const.add currentHeight_continuous)
    hf (by norm_num) right_ordered

theorem integral_intersection_left (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in intersectionLeft, f p.1) = ∫ x in (-1 : ℝ)..0, f x * (1 + x ^ 3 / 2) := by
  rw [intersectionLeft, integral_fiberCell (-1) 0 (upper := fun x => 1 + fieldHeight x) currentHeight_continuous
    (continuous_const.add fieldHeight_continuous) hf (by norm_num) left_ordered]
  apply intervalIntegral.integral_congr
  intro x _
  unfold currentHeight fieldHeight
  ring

theorem integral_intersection_right (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in intersectionRight, f p.1) = ∫ x in (0 : ℝ)..1, f x * (1 - x ^ 3 / 2) := by
  rw [intersectionRight, integral_fiberCell 0 1 (upper := fun x => 1 + currentHeight x) fieldHeight_continuous
    (continuous_const.add currentHeight_continuous) hf (by norm_num) right_ordered]
  apply intervalIntegral.integral_congr
  intro x _
  unfold currentHeight fieldHeight
  ring

theorem intersection_integrable_of_continuous {f : Point → ℝ} (hf : Continuous f) :
    IntegrableOn f intersection := by
  rw [intersection_partition.1, integrableOn_union]
  exact ⟨fiberCell_integrable (-1) 0 currentHeight_continuous (continuous_const.add fieldHeight_continuous) hf,
    fiberCell_integrable 0 1 fieldHeight_continuous (continuous_const.add currentHeight_continuous) hf⟩

theorem intersection_integrable (f : ℝ → ℝ) (hf : Continuous f) :
    IntegrableOn (fun p : Point => f p.1) intersection :=
  intersection_integrable_of_continuous (hf.comp continuous_fst)

theorem integral_intersection_partition {f : Point → ℝ} (hf : IntegrableOn f intersection) :
    (∫ p in intersection, f p) = (∫ p in intersectionLeft, f p) + ∫ p in intersectionRight, f p := by
  rw [intersection_partition.1, integrableOn_union] at hf
  rw [intersection_partition.1, setIntegral_union intersection_partition.2 intersectionRight_measurable hf.1 hf.2]

theorem integral_intersection (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in intersection, f p.1) =
      (∫ x in (-1 : ℝ)..0, f x * (1 + x ^ 3 / 2)) +
        (∫ x in (0 : ℝ)..1, f x * (1 - x ^ 3 / 2)) := by
  rw [integral_intersection_partition (intersection_integrable f hf),
    integral_intersection_left f hf, integral_intersection_right f hf]

/-- Jacobian of a vertical shear at a point where its bottom slope is given. -/
def jacobian (slope : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; slope, 0, 1]

def inverseJacobian (slope : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := jacobian (-slope)

theorem jacobian_det (slope : ℝ) : (jacobian slope).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [jacobian]

theorem jacobian_inverse (slope : ℝ) : jacobian slope * inverseJacobian slope = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jacobian, inverseJacobian, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]

private theorem verticalChart_partials (height : ℝ → ℝ) (hc : Continuous height)
    (p : Point) (row column : Fin 3) :
    ![partialX, partialY, partialZ] column
      (fun q => ![(verticalChart height hc q).1, (verticalChart height hc q).2.1,
        (verticalChart height hc q).2.2] row) p = jacobian (deriv height p.1) row column := by
  fin_cases row <;> fin_cases column <;> simp [verticalChart, jacobian, partialX, partialY, partialZ]

theorem current_chart_partials (p : Point) (row column : Fin 3) :
    ![partialX, partialY, partialZ] column
      (fun q => ![(currentChart q).1, (currentChart q).2.1, (currentChart q).2.2] row) p =
      jacobian (currentSlope p.1) row column := by
  rw [currentChart, verticalChart_partials, (current_height_derivative p.1).deriv]

theorem field_chart_partials (p : Point) (row column : Fin 3) :
    ![partialX, partialY, partialZ] column
      (fun q => ![(fieldChart q).1, (fieldChart q).2.1, (fieldChart q).2.2] row) p =
      jacobian (fieldSlope p.1) row column := by
  rw [fieldChart, verticalChart_partials, (field_height_derivative p.1).deriv]

private def fluxPiola (slope : ℝ) (v : Vector3) : Vector3 :=
  WithLp.toLp 2 (jacobian slope *ᵥ WithLp.ofLp v)

/-- The covariant Piola transform uses the inverse transpose of the shear Jacobian. -/
def fieldPiola (slope : ℝ) (v : Vector3) : Vector3 :=
  WithLp.toLp 2 ((inverseJacobian slope)ᵀ *ᵥ WithLp.ofLp v)

private theorem fluxPiola_coordinates (slope : ℝ) (v : Vector3) :
    fluxPiola slope v = !₂[v 0, v 1, slope * v 0 + v 2] := by
  ext k
  fin_cases k <;> simp [fluxPiola, jacobian, dotProduct, Fin.sum_univ_three]

theorem fieldPiola_coordinates (slope : ℝ) (v : Vector3) :
    fieldPiola slope v = !₂[v 0 - slope * v 2, v 1, v 2] := by
  ext k
  fin_cases k <;> simp [fieldPiola, jacobian, inverseJacobian, mulVec, dotProduct, Fin.sum_univ_three]
  ring

def referenceCurrent (i : Fin 1 → ℝ) (_ : Point) : Vector3 := !₂[i 0, 0, 0]
def referenceField (e : Fin 2 → ℝ) (p : Point) : Vector3 := !₂[e 0, 0, e 1 * (1 + p.1)]
def referenceCurl (e : Fin 2 → ℝ) (_ : Point) : Vector3 := !₂[0, -e 1, 0]

/-- The conductor field uses the current chart's own inverse and derivative. -/
def current (i : Fin 1 → ℝ) (p : Point) : Vector3 :=
  let q := currentChart.symm p
  fluxPiola (currentSlope q.1) (referenceCurrent i q)

/-- The edge field uses the field chart's own inverse and inverse transpose. -/
def field (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  let q := fieldChart.symm p
  fieldPiola (fieldSlope q.1) (referenceField e q)

def curl (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  let q := fieldChart.symm p
  fluxPiola (fieldSlope q.1) (referenceCurl e q)

theorem current_coordinates (i : Fin 1 → ℝ) (p : Point) :
    current i p = !₂[i 0, 0, 2 * p.1 * i 0] := by
  simp [current, fluxPiola_coordinates, currentSlope, referenceCurrent]

theorem field_coordinates (e : Fin 2 → ℝ) (p : Point) :
    field e p = !₂[e 0 - e 1 * (1 + p.1) * (2 * p.1 + 3 * p.1 ^ 2 / 2), 0, e 1 * (1 + p.1)] := by
  ext k
  fin_cases k <;> simp [field, fieldPiola_coordinates, fieldSlope, referenceField]
  ring

theorem curl_coordinates (e : Fin 2 → ℝ) (p : Point) : curl e p = !₂[0, -e 1, 0] := by
  simp [curl, fluxPiola_coordinates, referenceCurl]

theorem current_chart (i : Fin 1 → ℝ) (p : Point) :
    current i (currentChart p) = !₂[i 0, 0, 2 * p.1 * i 0] := current_coordinates i (currentChart p)

theorem field_chart (e : Fin 2 → ℝ) (p : Point) :
    field e (fieldChart p) =
      !₂[e 0 - e 1 * (1 + p.1) * (2 * p.1 + 3 * p.1 ^ 2 / 2), 0, e 1 * (1 + p.1)] :=
  field_coordinates e (fieldChart p)

theorem curl_chart (e : Fin 2 → ℝ) (p : Point) : curl e (fieldChart p) = !₂[0, -e 1, 0] :=
  curl_coordinates e (fieldChart p)

private theorem continuous_vector {a b c : Point → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun p => !₂[a p, b p, c p]) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  rw [continuous_pi_iff]
  intro k
  fin_cases k
  · exact ha
  · exact hb
  · exact hc

theorem current_continuous (i : Fin 1 → ℝ) : Continuous (current i) := by
  rw [funext (current_coordinates i)]
  apply continuous_vector <;> fun_prop

theorem field_continuous (e : Fin 2 → ℝ) : Continuous (field e) := by
  rw [funext (field_coordinates e)]
  apply continuous_vector <;> fun_prop

theorem curl_continuous (e : Fin 2 → ℝ) : Continuous (curl e) := by
  rw [funext (curl_coordinates e)]
  exact continuous_const

theorem current_divergence_free (i : Fin 1 → ℝ) (p : Point) : divergence (current i) p = 0 := by
  simp [divergence, current_coordinates, partialX, partialY, partialZ]

theorem field_curl (e : Fin 2 → ℝ) (p : Point) :
    Max.MaskedGradientPatch.curl (field e) p = curl e p := by
  ext k
  fin_cases k <;> simp [Max.MaskedGradientPatch.curl, field_coordinates, curl_coordinates,
    partialX, partialY, partialZ]

theorem field_gradient (a : ℝ) (p : Point) :
    field ![a, 0] p = gradient (fun q => a * q.1) p := by
  simp [field_coordinates, gradient, partialX, partialY, partialZ]

private theorem coordinate_inner (u v : Vector3) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]

/-- The physical dot product depends on the difference between the two chart slopes. -/
theorem pairing_density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, field e p⟫_ℝ = i 0 * (e 0 - (3 / 2) * e 1 * (p.1 ^ 2 + p.1 ^ 3)) := by
  rw [current_coordinates, field_coordinates]
  simp [coordinate_inner, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

/-- Control for a reconstruction that incorrectly uses the conductor chart
for the field. The reference fields here are independent of vertical position. -/
def fieldUsingCurrentChart (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  let q := currentChart.symm p
  fieldPiola (currentSlope q.1) (referenceField e q)

theorem wrong_chart_pairing (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, fieldUsingCurrentChart e p⟫_ℝ = i 0 * e 0 := by
  rw [current_coordinates]
  simp [fieldUsingCurrentChart, fieldPiola_coordinates, currentSlope, referenceField,
    coordinate_inner, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

end

end Max.IndependentSlabGeometry

/-- info: 'Max.IndependentSlabGeometry.current_chart_measure_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabGeometry.current_chart_measure_preserving

/-- info: 'Max.IndependentSlabGeometry.field_chart_measure_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabGeometry.field_chart_measure_preserving

/-- info: 'Max.IndependentSlabGeometry.integral_fiberCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabGeometry.integral_fiberCell

/-- info: 'Max.IndependentSlabGeometry.integral_fiberCell_xz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabGeometry.integral_fiberCell_xz

/-- info: 'Max.IndependentSlabGeometry.integral_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabGeometry.integral_intersection

/-- info: 'Max.IndependentSlabGeometry.no_common_vertical_shear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabGeometry.no_common_vertical_shear

/-- info: 'Max.IndependentSlabGeometry.field_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabGeometry.field_curl

/-- info: 'Max.IndependentSlabGeometry.pairing_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabGeometry.pairing_density

/-- info: 'Max.IndependentSlabGeometry.wrong_chart_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabGeometry.wrong_chart_pairing
