import Max.Remeshing.IndependentSlabGeometry

/-! A vertical translation moves the crossing of the independent slab charts
inside one dyadic strip. The stored rule retains both exterior regions. -/

namespace Max.NearTangentSlabGeometry

open MeasureTheory Set
open Max.MaskedGradientPatch (partialX partialY partialZ)
open scoped InnerProductSpace
open Max.IndependentSlabGeometry (Point Vector3 referenceCell currentHeight fiberCell)

set_option autoImplicit false

noncomputable section

def delta : ℝ := 3 / 1048576
def gamma : ℝ := 15 / 4194304
def stripLower : ℝ := 2 / 128
def stripUpper : ℝ := 3 / 128

def gap (x : ℝ) : ℝ := x ^ 3 / 2 - delta
def fieldHeight (x : ℝ) : ℝ := Max.IndependentSlabGeometry.fieldHeight x - delta

theorem height_gap (x : ℝ) : fieldHeight x - currentHeight x = gap x := by
  simp [fieldHeight, Max.IndependentSlabGeometry.fieldHeight, Max.IndependentSlabGeometry.currentHeight, gap]
  ring

theorem gap_continuous : Continuous gap := by
  unfold gap
  fun_prop

theorem gap_strictMono : StrictMono gap := by
  have cubic : StrictMono (fun x : ℝ => x ^ 3) := (by decide : Odd 3).strictMono_pow
  intro x y h
  unfold gap
  linarith only [cubic h]

/-- At a grid point the integer sign test uses the exact numerator. -/
theorem gap_grid (q : ℤ) : gap ((q : ℝ) / 128) = ((q : ℝ) ^ 3 - 12) / 4194304 := by
  unfold gap delta
  ring

theorem gap_grid_nonpositive (q : ℤ) : gap ((q : ℝ) / 128) ≤ 0 ↔ q ^ 3 ≤ 12 := by
  rw [gap_grid, div_le_iff₀ (by norm_num : (0 : ℝ) < 4194304), zero_mul, sub_nonpos]
  norm_cast

theorem gap_lower : gap stripLower = -4 / 4194304 := by norm_num [gap, stripLower, delta]
theorem gap_upper : gap stripUpper = gamma := by norm_num [gap, stripUpper, delta, gamma]

theorem strip_endpoints : gap stripLower < 0 ∧ 0 < gap stripUpper := by
  rw [gap_lower, gap_upper]
  norm_num [gamma]

theorem strip_order : stripLower < stripUpper := by norm_num [stripLower, stripUpper]

theorem crossing_in_strip : ∃ x ∈ Ioo stripLower stripUpper, gap x = 0 :=
  intermediate_value_Ioo strip_order.le gap_continuous.continuousOn strip_endpoints

theorem gap_left_neg {x : ℝ} (hx : x ≤ stripLower) : gap x < 0 :=
  (gap_strictMono.monotone hx).trans_lt strip_endpoints.1

theorem gap_right_pos {x : ℝ} (hx : stripUpper ≤ x) : 0 < gap x :=
  strip_endpoints.2.trans_le (gap_strictMono.monotone hx)

theorem gap_strip_closed (x : ℝ) (hx : x ∈ Icc stripLower stripUpper) : |gap x| ≤ gamma := by
  have bottom := gap_strictMono.monotone hx.1
  have top := gap_strictMono.monotone hx.2
  rw [gap_lower] at bottom
  rw [gap_upper] at top
  refine abs_le.mpr ⟨?_, top⟩
  exact (by norm_num [gamma] : -gamma ≤ -4 / 4194304).trans bottom

theorem gap_strip (x : ℝ) (hx : x ∈ Ioc stripLower stripUpper) : |gap x| ≤ gamma :=
  gap_strip_closed x (Ioc_subset_Icc_self hx)

theorem gap_at_positive_test : gap (5 / 256) = 29 / 33554432 := by norm_num [gap, delta]

theorem strip_has_both_signs :
    ∃ l r : ℝ, l ∈ Ioo stripLower stripUpper ∧ r ∈ Ioo stripLower stripUpper ∧
      l < r ∧ gap l < 0 ∧ 0 < gap r := by
  refine ⟨17 / 1024, 5 / 256, ?_⟩
  norm_num [stripLower, stripUpper, gap, delta]

private def shift (offset : ℝ) : Point ≃ᵐ Point where
  toFun p := (p.1, p.2.1, p.2.2 + offset)
  invFun p := (p.1, p.2.1, p.2.2 - offset)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.add continuous_const))).measurable
  measurable_invFun := (continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.sub continuous_const))).measurable

private theorem shift_measure_preserving (offset : ℝ) :
    MeasurePreserving (shift offset) (volume : Measure Point) volume := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_add_right volume offset))

abbrev currentChart := Max.IndependentSlabGeometry.currentChart
def fieldChart : Point ≃ᵐ Point := Max.IndependentSlabGeometry.fieldChart.trans (shift (-delta))

@[simp] theorem fieldChart_apply (p : Point) :
    fieldChart p = (p.1, p.2.1, p.2.2 + fieldHeight p.1) := by
  change (p.1, p.2.1, p.2.2 + Max.IndependentSlabGeometry.fieldHeight p.1 + -delta) = _
  simp [fieldHeight, sub_eq_add_neg, add_assoc]

@[simp] theorem fieldChart_symm_apply (p : Point) :
    fieldChart.symm p = (p.1, p.2.1, p.2.2 - fieldHeight p.1) := by
  change (p.1, p.2.1, p.2.2 - -delta - Max.IndependentSlabGeometry.fieldHeight p.1) = _
  simp [fieldHeight, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

theorem field_chart_measure_preserving :
    MeasurePreserving fieldChart (volume : Measure Point) volume :=
  (shift_measure_preserving (-delta)).comp Max.IndependentSlabGeometry.field_chart_measure_preserving

theorem field_height_derivative (x : ℝ) :
    HasDerivAt fieldHeight (Max.IndependentSlabGeometry.fieldSlope x) x :=
  (Max.IndependentSlabGeometry.field_height_derivative x).sub_const delta

theorem field_chart_partials (p : Point) (row column : Fin 3) :
    ![partialX, partialY, partialZ] column
      (fun q => ![(fieldChart q).1, (fieldChart q).2.1, (fieldChart q).2.2] row) p =
      Max.IndependentSlabGeometry.jacobian (Max.IndependentSlabGeometry.fieldSlope p.1) row column := by
  fin_cases row <;> fin_cases column <;>
    simp [Max.IndependentSlabGeometry.jacobian, partialX, partialY, partialZ, (field_height_derivative p.1).deriv]

abbrev currentDomain := Max.IndependentSlabGeometry.currentDomain
def fieldDomain : Set Point := fieldChart '' referenceCell

private theorem fieldDomain_shift : fieldDomain = shift (-delta) '' Max.IndependentSlabGeometry.fieldDomain := by
  rw [fieldDomain, Max.IndependentSlabGeometry.fieldDomain, Set.image_image]
  rfl

theorem mem_fieldDomain (p : Point) :
    p ∈ fieldDomain ↔ p.1 ∈ Ioc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧
      p.2.2 ∈ Ioc (fieldHeight p.1) (1 + fieldHeight p.1) := by
  rw [fieldDomain, MeasurableEquiv.image_eq_preimage_symm]
  simp [referenceCell]

theorem fieldDomain_measurable : MeasurableSet fieldDomain :=
  fieldChart.measurableSet_image.mpr (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))

theorem integral_field_parent (f : Point → ℝ) :
    (∫ p in fieldDomain, f p) = ∫ p in referenceCell, f (fieldChart p) :=
  field_chart_measure_preserving.setIntegral_image_emb fieldChart.measurableEmbedding f referenceCell

theorem integral_current_x (f : ℝ → ℝ) :
    (∫ p in currentDomain, f p.1) = ∫ x in (-1 : ℝ)..1, f x :=
  Max.IndependentSlabGeometry.integral_current_x f

theorem integral_field_x (f : ℝ → ℝ) :
    (∫ p in fieldDomain, f p.1) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [fieldDomain_shift, (shift_measure_preserving (-delta)).setIntegral_image_emb
    (shift (-delta)).measurableEmbedding (fun p => f p.1) Max.IndependentSlabGeometry.fieldDomain]
  exact Max.IndependentSlabGeometry.integral_field_x f

def intersection : Set Point := currentDomain ∩ fieldDomain
def overlapLower (x : ℝ) : ℝ := max (currentHeight x) (fieldHeight x)
def overlapUpper (x : ℝ) : ℝ := 1 + min (currentHeight x) (fieldHeight x)

def retainedLeft : Set Point := intersection ∩ Prod.fst ⁻¹' Ioc (-1 : ℝ) stripLower
def retainedRight : Set Point := intersection ∩ Prod.fst ⁻¹' Ioc stripUpper (1 : ℝ)
def omittedStrip : Set Point := intersection ∩ Prod.fst ⁻¹' Ioc stripLower stripUpper
def retained : Set Point := retainedLeft ∪ retainedRight

theorem intersection_fibers : intersection = fiberCell (-1) 1 overlapLower overlapUpper := by
  ext p
  simp only [intersection, mem_inter_iff, Max.IndependentSlabGeometry.mem_currentDomain,
    mem_fieldDomain, fiberCell, mem_setOf_eq, mem_Ioc, overlapLower, overlapUpper, max_lt_iff,
    ← min_add_add_left, le_min_iff]
  tauto

theorem overlap_width (x : ℝ) : overlapUpper x - overlapLower x = 1 - |gap x| := by
  rw [← height_gap]
  rcases le_total (currentHeight x) (fieldHeight x) with h | h
  · simp [overlapLower, overlapUpper, max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · simp [overlapLower, overlapUpper, max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

theorem strip_width_bounds (x : ℝ) (hx : x ∈ Ioc stripLower stripUpper) :
    1 - gamma ≤ 1 - |gap x| ∧ 1 - |gap x| ≤ 1 :=
  ⟨sub_le_sub_left (gap_strip x hx) 1, sub_le_self 1 (abs_nonneg _)⟩

theorem intersection_partition : intersection = retained ∪ omittedStrip ∧
    Disjoint retained omittedStrip := by
  constructor
  · ext p
    constructor
    · intro hp
      have bounds := ((Max.IndependentSlabGeometry.mem_currentDomain p).mp hp.1).1
      by_cases left : p.1 ≤ stripLower
      · exact Or.inl (Or.inl ⟨hp, bounds.1, left⟩)
      · by_cases right : stripUpper < p.1
        · exact Or.inl (Or.inr ⟨hp, right, bounds.2⟩)
        · exact Or.inr ⟨hp, lt_of_not_ge left, le_of_not_gt right⟩
    · rintro ((left | right) | strip)
      · exact left.1
      · exact right.1
      · exact strip.1
  · rw [Set.disjoint_left]
    intro p keep omitted
    rcases keep with left | right
    · exact (not_lt_of_ge left.2.2) omitted.2.1
    · exact (not_lt_of_ge omitted.2.2) right.2.1

theorem retained_disjoint : Disjoint retainedLeft retainedRight := by
  rw [Set.disjoint_left]
  intro p left right
  exact (not_lt_of_ge (left.2.2.trans strip_order.le)) right.2.1

theorem intersection_measurable : MeasurableSet intersection :=
  Max.IndependentSlabGeometry.currentDomain_measurable.inter fieldDomain_measurable

private theorem slice_measurable (lo hi : ℝ) :
    MeasurableSet (intersection ∩ Prod.fst ⁻¹' Ioc lo hi) :=
  intersection_measurable.inter (measurable_fst measurableSet_Ioc)

theorem retainedLeft_measurable : MeasurableSet retainedLeft := slice_measurable (-1) stripLower
theorem retainedRight_measurable : MeasurableSet retainedRight := slice_measurable stripUpper 1
theorem omittedStrip_measurable : MeasurableSet omittedStrip := slice_measurable stripLower stripUpper

theorem retained_measurable : MeasurableSet retained :=
  retainedLeft_measurable.union retainedRight_measurable

/-- The retained rule omits each point of the strip once. -/
def multiplicity : Point → ℝ := omittedStrip.indicator (fun _ => -1)

theorem multiplicity_supported {p : Point} (outside : p ∉ omittedStrip) : multiplicity p = 0 :=
  indicator_of_notMem outside _

theorem multiplicity_on_strip {p : Point} (inside : p ∈ omittedStrip) : multiplicity p = -1 :=
  indicator_of_mem inside _

theorem signed_ownership (p : Point) :
    retained.indicator (fun _ => (1 : ℝ)) p - intersection.indicator (fun _ => 1) p = multiplicity p := by
  by_cases keep : p ∈ retained
  · have in_overlap : p ∈ intersection := intersection_partition.1.symm ▸ (Or.inl keep)
    have outside : p ∉ omittedStrip := Set.disjoint_left.mp intersection_partition.2 keep
    rw [indicator_of_mem keep, indicator_of_mem in_overlap, multiplicity_supported outside, sub_self]
  · by_cases strip : p ∈ omittedStrip
    · have in_overlap : p ∈ intersection := intersection_partition.1.symm ▸ (Or.inr strip)
      rw [indicator_of_notMem keep, indicator_of_mem in_overlap, multiplicity_on_strip strip, zero_sub]
    · have outside : p ∉ intersection := by
        rw [intersection_partition.1]
        exact fun h => h.elim keep strip
      rw [indicator_of_notMem keep, indicator_of_notMem outside, multiplicity_supported strip, sub_self]

private theorem slice_fibers {lo hi : ℝ} (inside : Ioc lo hi ⊆ Ioc (-1 : ℝ) 1) :
    intersection ∩ Prod.fst ⁻¹' Ioc lo hi = fiberCell lo hi overlapLower overlapUpper := by
  rw [intersection_fibers]
  ext p
  constructor
  · rintro ⟨⟨_, y, z⟩, x⟩
    exact ⟨x, y, z⟩
  · rintro ⟨x, y, z⟩
    exact ⟨⟨inside x, y, z⟩, x⟩

private theorem left_horizontal : Ioc (-1 : ℝ) stripLower ⊆ Ioc (-1 : ℝ) 1 :=
  Ioc_subset_Ioc le_rfl (by norm_num [stripLower])

private theorem right_horizontal : Ioc stripUpper (1 : ℝ) ⊆ Ioc (-1 : ℝ) 1 :=
  Ioc_subset_Ioc (by norm_num [stripUpper]) le_rfl

private theorem strip_horizontal : Ioc stripLower stripUpper ⊆ Ioc (-1 : ℝ) 1 :=
  Ioc_subset_Ioc (by norm_num [stripLower]) (by norm_num [stripUpper])

theorem retainedLeft_fibers : retainedLeft = fiberCell (-1) stripLower overlapLower overlapUpper :=
  slice_fibers left_horizontal

theorem retainedRight_fibers : retainedRight = fiberCell stripUpper 1 overlapLower overlapUpper :=
  slice_fibers right_horizontal

theorem omittedStrip_fibers : omittedStrip = fiberCell stripLower stripUpper overlapLower overlapUpper :=
  slice_fibers strip_horizontal

private theorem currentHeight_continuous : Continuous currentHeight := by
  unfold currentHeight
  fun_prop

private theorem fieldHeight_continuous : Continuous fieldHeight := by
  unfold fieldHeight Max.IndependentSlabGeometry.fieldHeight
  fun_prop

private theorem overlap_ordered (x : ℝ) (hx : x ∈ Ioc (-1 : ℝ) 1) : overlapLower x ≤ overlapUpper x := by
  have bottom := gap_strictMono.monotone hx.1.le
  have top := gap_strictMono.monotone hx.2
  have bounded : |gap x| ≤ 1 := abs_le.mpr
    ⟨(by norm_num [gap, delta] : (-1 : ℝ) ≤ gap (-1)).trans bottom,
      top.trans (by norm_num [gap, delta] : gap 1 ≤ 1)⟩
  apply sub_nonneg.mp
  rw [overlap_width]
  exact sub_nonneg.mpr bounded

private theorem integral_overlap_fibers (lo hi : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (limits : lo ≤ hi) (inside : Ioc lo hi ⊆ Ioc (-1 : ℝ) 1) :
    (∫ p in fiberCell lo hi overlapLower overlapUpper, f p.1) =
      ∫ x in lo..hi, f x * (1 - |gap x|) := by
  have hl : Continuous overlapLower := currentHeight_continuous.max fieldHeight_continuous
  have hu : Continuous overlapUpper := continuous_const.add (currentHeight_continuous.min fieldHeight_continuous)
  rw [Max.IndependentSlabGeometry.integral_fiberCell lo hi hl hu hf limits (fun x hx => overlap_ordered x (inside hx))]
  simp_rw [overlap_width]

/-- Integrate a continuous x/z density over the ordered physical overlap fibers. -/
theorem integral_intersection_xz (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ p in intersection, f p.1 p.2.2) =
      ∫ x in (-1 : ℝ)..1, ∫ z in overlapLower x..overlapUpper x, f x z := by
  have hl : Continuous overlapLower := currentHeight_continuous.max fieldHeight_continuous
  have hu : Continuous overlapUpper := continuous_const.add (currentHeight_continuous.min fieldHeight_continuous)
  rw [intersection_fibers]
  exact Max.IndependentSlabGeometry.integral_fiberCell_xz (-1) 1 hl hu hf (by norm_num) overlap_ordered

theorem integral_intersection (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in intersection, f p.1) = ∫ x in (-1 : ℝ)..1, f x * (1 - |gap x|) := by
  rw [intersection_fibers]
  exact integral_overlap_fibers (-1) 1 f hf (by norm_num) Subset.rfl

theorem integral_retained_left (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in retainedLeft, f p.1) = ∫ x in (-1 : ℝ)..stripLower, f x * (1 - delta + x ^ 3 / 2) := by
  have limits : (-1 : ℝ) ≤ stripLower := by norm_num [stripLower]
  rw [retainedLeft_fibers, integral_overlap_fibers (-1) stripLower f hf limits left_horizontal]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le limits] at hx
  dsimp only
  rw [abs_of_neg (gap_left_neg hx.2), gap]
  ring

theorem integral_retained_right (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in retainedRight, f p.1) = ∫ x in stripUpper..(1 : ℝ), f x * (1 + delta - x ^ 3 / 2) := by
  have limits : stripUpper ≤ (1 : ℝ) := by norm_num [stripUpper]
  rw [retainedRight_fibers, integral_overlap_fibers stripUpper 1 f hf limits right_horizontal]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le limits] at hx
  dsimp only
  rw [abs_of_pos (gap_right_pos hx.1), gap]
  ring

theorem integral_omitted_strip (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in omittedStrip, f p.1) = ∫ x in stripLower..stripUpper, f x * (1 - |gap x|) := by
  rw [omittedStrip_fibers]
  exact integral_overlap_fibers stripLower stripUpper f hf strip_order.le strip_horizontal

abbrev current := Max.IndependentSlabGeometry.current

/-- Compose the old field inverse with the inverse translation. The
inverse Jacobian is unchanged. -/
def field (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  Max.IndependentSlabGeometry.field e ((shift (-delta)).symm p)

def curl (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  Max.IndependentSlabGeometry.curl e ((shift (-delta)).symm p)

theorem field_chart (e : Fin 2 → ℝ) (p : Point) :
    field e (fieldChart p) = Max.IndependentSlabGeometry.field e (Max.IndependentSlabGeometry.fieldChart p) := by
  rw [field, fieldChart, MeasurableEquiv.trans_apply, MeasurableEquiv.symm_apply_apply]

theorem field_eq_unshifted (e : Fin 2 → ℝ) : field e = Max.IndependentSlabGeometry.field e := by
  funext p
  rw [field, Max.IndependentSlabGeometry.field_coordinates, Max.IndependentSlabGeometry.field_coordinates]
  rfl

theorem curl_eq_unshifted (e : Fin 2 → ℝ) : curl e = Max.IndependentSlabGeometry.curl e := by
  funext p
  rw [curl, Max.IndependentSlabGeometry.curl_coordinates, Max.IndependentSlabGeometry.curl_coordinates]

theorem current_coordinates (i : Fin 1 → ℝ) (p : Point) :
    current i p = !₂[i 0, 0, 2 * p.1 * i 0] :=
  Max.IndependentSlabGeometry.current_coordinates i p

theorem field_coordinates (e : Fin 2 → ℝ) (p : Point) :
    field e p = !₂[e 0 - e 1 * (1 + p.1) * (2 * p.1 + 3 * p.1 ^ 2 / 2), 0, e 1 * (1 + p.1)] := by
  rw [field_eq_unshifted, Max.IndependentSlabGeometry.field_coordinates]

theorem curl_coordinates (e : Fin 2 → ℝ) (p : Point) : curl e p = !₂[0, -e 1, 0] := by
  rw [curl_eq_unshifted, Max.IndependentSlabGeometry.curl_coordinates]

theorem pairing_density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, field e p⟫_ℝ = i 0 * (e 0 - (3 / 2) * e 1 * (p.1 ^ 2 + p.1 ^ 3)) := by
  rw [field_eq_unshifted]
  exact Max.IndependentSlabGeometry.pairing_density i e p

end

end Max.NearTangentSlabGeometry

/-- info: 'Max.NearTangentSlabGeometry.crossing_in_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabGeometry.crossing_in_strip

/-- info: 'Max.NearTangentSlabGeometry.field_chart_measure_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabGeometry.field_chart_measure_preserving

/-- info: 'Max.NearTangentSlabGeometry.intersection_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabGeometry.intersection_partition

/-- info: 'Max.NearTangentSlabGeometry.integral_omitted_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabGeometry.integral_omitted_strip

/-- info: 'Max.NearTangentSlabGeometry.integral_intersection_xz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabGeometry.integral_intersection_xz

/-- info: 'Max.NearTangentSlabGeometry.pairing_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabGeometry.pairing_density
