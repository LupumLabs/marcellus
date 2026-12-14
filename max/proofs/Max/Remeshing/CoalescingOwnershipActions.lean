import Max.Remeshing.CoalescingOwnershipGeometry
import Max.Remeshing.IndependentSlabGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Signed ambient work of the explicit constant-density exterior rules. -/

namespace Max.CoalescingOwnership

open MeasureTheory Set MaxCoalescingOwnershipSource
open Max.IndependentSlabGeometry (fiberCell integral_fiberCell_xz)

set_option autoImplicit false

noncomputable section

def unitWork (region : Set Point) : ℝ := ∫ _ in region, (1 : ℝ)

private def closedFiber (lower upper : ℝ → ℝ) : Set Point :=
  {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.2 ∈ Ioc (lower p.1) (upper p.1)}

def shearPositiveRule (profile : ShearProfile) : Set Point :=
  closedFiber (fieldHeight profile) (fun x => currentHeight x + 1)

def foldHull : Set Point :=
  {p | p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2.2 ^ 2 < p.1}

private theorem unitWork_fiber {lower upper : ℝ → ℝ}
    (hl : Continuous lower) (hu : Continuous upper)
    (ordered : ∀ x ∈ Ioc (-1 : ℝ) 1, lower x ≤ upper x) :
    unitWork (fiberCell (-1) 1 lower upper) = ∫ x in (-1 : ℝ)..1, upper x - lower x := by
  unfold unitWork
  rw [integral_fiberCell_xz (-1) 1 hl hu (f := fun _ _ => (1 : ℝ)) continuous_const (by norm_num) ordered]
  simp

private theorem unitWork_closedFiber {lower upper : ℝ → ℝ}
    (hl : Continuous lower) (hu : Continuous upper)
    (ordered : ∀ x ∈ Ioc (-1 : ℝ) 1, lower x ≤ upper x) :
    unitWork (closedFiber lower upper) = ∫ x in (-1 : ℝ)..1, upper x - lower x := by
  have away : ∀ᵐ p : Point ∂volume, p.1 ≠ -1 := by
    rw [ae_iff]
    have plane : {p : Point | ¬ p.1 ≠ -1} =
        ({-1} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by
      ext p
      simp
    rw [plane, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have equivalent : closedFiber lower upper =ᵐ[volume] fiberCell (-1) 1 lower upper := by
    filter_upwards [away] with p hp
    have left : -1 ≤ p.1 ↔ -1 < p.1 := ⟨fun h => lt_of_le_of_ne h (Ne.symm hp), le_of_lt⟩
    change (p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.2 ∈ Ioc (lower p.1) (upper p.1)) =
      (p.1 ∈ Ioc (-1 : ℝ) 1 ∧ p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2.2 ∈ Ioc (lower p.1) (upper p.1))
    simp only [mem_Icc, mem_Ioc, left]
  exact (setIntegral_congr_set equivalent).trans (unitWork_fiber hl hu ordered)

private theorem continuous_currentHeight : Continuous currentHeight := continuous_id.pow 2

private theorem continuous_shearGap (profile : ShearProfile) : Continuous (shearGap profile) :=
  (continuous_id.pow 2).sub continuous_const

private theorem continuous_fieldHeight (profile : ShearProfile) : Continuous (fieldHeight profile) :=
  continuous_currentHeight.add (continuous_shearGap profile)

private theorem base_square {x : ℝ} (hx : x ∈ Ioc (-1 : ℝ) 1) : x ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr ⟨hx.1.le, hx.2⟩)

private theorem shear_gap_bound (profile : ShearProfile) {x : ℝ} (hx : x ∈ Ioc (-1 : ℝ) 1) :
    -1 ≤ shearGap profile x ∧ shearGap profile x ≤ 1 := by
  cases profile <;> simp only [shearGap, shearEpsilon] <;> constructor <;>
    linarith [sq_nonneg x, base_square hx]

private theorem shear_unitWork_true (profile : ShearProfile) :
    unitWork (shearOverlap profile) =
      ∫ x in (-1 : ℝ)..1, shearUpper profile x - shearLower profile x := by
  have eq : shearOverlap profile = closedFiber (shearLower profile) (shearUpper profile) := by
    ext p
    exact shear_overlap_iff profile p
  rw [eq]
  apply unitWork_closedFiber
  · exact continuous_currentHeight.max (continuous_fieldHeight profile)
  · exact (continuous_currentHeight.add continuous_const).min
      ((continuous_fieldHeight profile).add continuous_const)
  · intro x hx
    obtain ⟨lo, hi⟩ := shear_gap_bound profile hx
    simp only [shearLower, shearUpper, fieldHeight, max_le_iff, le_min_iff]
    constructor <;> constructor <;> linarith

private theorem shear_unitWork_rule (profile : ShearProfile) :
    unitWork (shearPositiveRule profile) = ∫ x in (-1 : ℝ)..1, 1 - shearGap profile x := by
  rw [shearPositiveRule,
    unitWork_closedFiber (upper := fun x => currentHeight x + 1) (continuous_fieldHeight profile)
      (continuous_currentHeight.add continuous_const) ?_]
  · apply intervalIntegral.integral_congr
    intro x _
    unfold fieldHeight
    ring
  · intro x hx
    unfold fieldHeight
    linarith [(shear_gap_bound profile hx).2]

private def pocket (x : ℝ) : ℝ := max 0 (1 / 4 - x ^ 2)

private theorem continuous_pocket : Continuous pocket :=
  continuous_const.max (continuous_const.sub (continuous_id.pow 2))

private theorem interval_quad (a b c : ℝ) :
    (∫ x in a..b, c - x ^ 2) = c * (b - a) - (b ^ 3 - a ^ 3) / 3 := by
  have sq : IntervalIntegrable (fun x : ℝ => x ^ 2) volume a b :=
    (continuous_id.pow 2).intervalIntegrable a b
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b) sq,
    integral_pow]
  norm_num [mul_comm]

private theorem integral_pocket : (∫ x in (-1 : ℝ)..1, pocket x) = 1 / 6 := by
  have left : (∫ x in (-1 : ℝ)..(-1 / 2), pocket x) = 0 := by
    rw [show (0 : ℝ) = ∫ _ in (-1 : ℝ)..(-1 / 2), (0 : ℝ) by simp]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2)] at hx
    have square : (1 / 2 : ℝ) ^ 2 ≤ x ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonpos (by linarith [hx.2])]
      linarith [hx.2]
    exact max_eq_left (by linarith)
  have middle : (∫ x in (-1 / 2 : ℝ)..(1 / 2), pocket x) = 1 / 6 := by
    rw [← show (∫ x in (-1 / 2 : ℝ)..(1 / 2), 1 / 4 - x ^ 2) = 1 / 6 by
      rw [interval_quad]
      norm_num]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
    have square : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith [hx.1]) hx.2
    exact max_eq_right (by linarith)
  have right : (∫ x in (1 / 2 : ℝ)..1, pocket x) = 0 := by
    rw [show (0 : ℝ) = ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) by simp]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    have square : (1 / 2 : ℝ) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith [hx.1]) hx.1
    exact max_eq_left (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_pocket.intervalIntegrable (-1) (1 / 2))
    (continuous_pocket.intervalIntegrable (1 / 2) 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_pocket.intervalIntegrable (-1) (-1 / 2))
    (continuous_pocket.intervalIntegrable (-1 / 2) (1 / 2))]
  rw [left, middle, right]
  simp

private theorem shear_excess_integral (profile : ShearProfile) :
    unitWork (shearPositiveRule profile) - unitWork (shearOverlap profile) =
      ∫ x in (-1 : ℝ)..1, 2 * max 0 (-shearGap profile x) := by
  have cUpper : Continuous (shearUpper profile) := (continuous_currentHeight.add continuous_const).min
    ((continuous_fieldHeight profile).add continuous_const)
  have cLower : Continuous (shearLower profile) := continuous_currentHeight.max (continuous_fieldHeight profile)
  rw [shear_unitWork_rule, shear_unitWork_true, ← intervalIntegral.integral_sub
    ((continuous_const.sub (continuous_shearGap profile)).intervalIntegrable (-1) 1)
    ((cUpper.sub cLower).intervalIntegrable (-1) 1)]
  apply intervalIntegral.integral_congr
  intro x _
  change 1 - shearGap profile x - (shearUpper profile x - shearLower profile x) =
    2 * max 0 (-shearGap profile x)
  unfold shearUpper shearLower fieldHeight
  by_cases h : 0 ≤ shearGap profile x
  · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · have h' := le_of_not_ge h
    rw [max_eq_right (neg_nonneg.mpr h'), max_eq_left (by linarith), min_eq_right (by linarith)]
    ring

/-- The explicit positive-branch extension counts two exterior strips. -/
theorem shear_split_signed_excess :
    unitWork (shearPositiveRule .Split) - unitWork (shearOverlap .Split) = 1 / 3 := by
  rw [shear_excess_integral]
  have eq : (fun x => 2 * max 0 (-shearGap .Split x)) = fun x => 2 * pocket x := by
    funext x
    simp only [shearGap, shearEpsilon, pocket, neg_sub]
  rw [eq, intervalIntegral.integral_const_mul, integral_pocket]
  norm_num

theorem shear_touch_signed_excess :
    unitWork (shearPositiveRule .Touch) - unitWork (shearOverlap .Touch) = 0 := by
  rw [shear_excess_integral]
  have eq : (fun x => 2 * max 0 (-shearGap .Touch x)) = fun _ => 0 := by
    funext x
    simp only [shearGap, shearEpsilon, sub_zero, max_eq_left (neg_nonpos.mpr (sq_nonneg x)), mul_zero]
  rw [eq]
  simp

private def swapXZ : Point ≃ᵐ Point :=
  (MeasurableEquiv.prodComm : Point ≃ᵐ (ℝ × ℝ) × ℝ).trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc)

private theorem swapXZ_preserves_volume :
    MeasurePreserving swapXZ (volume : Measure Point) volume := by
  let v : Measure ℝ := volume
  have outside : MeasurePreserving (Prod.swap : Point → (ℝ × ℝ) × ℝ)
      (v.prod (v.prod v)) ((v.prod v).prod v) := Measure.measurePreserving_swap
  have inside : MeasurePreserving (Prod.map (Prod.swap : ℝ × ℝ → ℝ × ℝ) (id : ℝ → ℝ))
      ((v.prod v).prod v) ((v.prod v).prod v) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id v)
  have assoc := measurePreserving_prodAssoc v v v
  have vol : (volume : Measure Point) = v.prod (v.prod v) := by simp [v, Measure.volume_eq_prod]
  rw [vol]
  exact assoc.comp (inside.comp outside)

private theorem swap_unitWork (s : Set Point) : unitWork (swapXZ ⁻¹' s) = unitWork s :=
  swapXZ_preserves_volume.setIntegral_preimage_emb swapXZ.measurableEmbedding (fun _ => (1 : ℝ)) s

private theorem fold_horizontal :
    foldOverlap = swapXZ ⁻¹' fiberCell (-1) 1 (fun z => z ^ 2) (fun z => min 1 (z ^ 2 + foldLambda)) := by
  ext p
  rcases p with ⟨x, y, z⟩
  rw [fold_overlap_iff]
  change y ∈ Ioc (0 : ℝ) 1 ∧ FoldMember x z ↔
    z ∈ Ioc (-1 : ℝ) 1 ∧ y ∈ Ioc (0 : ℝ) 1 ∧ z ^ 2 < x ∧ x ≤ min 1 (z ^ 2 + foldLambda)
  rw [le_min_iff]
  constructor
  · rintro ⟨hy, _, hx1, hinner, houter⟩
    have hz := abs_lt_of_sq_lt_sq' (by simpa using houter.trans_le hx1) (zero_le_one (α := ℝ))
    exact ⟨⟨hz.1, hz.2.le⟩, hy, houter, hx1, by linarith⟩
  · rintro ⟨_, hy, houter, hx1, hx2⟩
    exact ⟨hy, (sq_nonneg z).trans_lt houter, hx1, by linarith, houter⟩

private theorem hull_horizontal :
    foldHull = swapXZ ⁻¹' fiberCell (-1) 1 (fun z => z ^ 2) (fun _ => 1) := by
  ext p
  rcases p with ⟨x, y, z⟩
  change y ∈ Ioc (0 : ℝ) 1 ∧ 0 < x ∧ x ≤ 1 ∧ z ^ 2 < x ↔
    z ∈ Ioc (-1 : ℝ) 1 ∧ y ∈ Ioc (0 : ℝ) 1 ∧ z ^ 2 < x ∧ x ≤ 1
  constructor
  · rintro ⟨hy, _, hx1, houter⟩
    have hz := abs_lt_of_sq_lt_sq' (by simpa using houter.trans_le hx1) (zero_le_one (α := ℝ))
    exact ⟨⟨hz.1, hz.2.le⟩, hy, houter, hx1⟩
  · rintro ⟨_, hy, houter, hx1⟩
    exact ⟨hy, (sq_nonneg z).trans_lt houter, hx1, houter⟩

private theorem fold_unitWork_true :
    unitWork foldOverlap = ∫ z in (-1 : ℝ)..1, min 1 (z ^ 2 + foldLambda) - z ^ 2 := by
  rw [fold_horizontal, swap_unitWork]
  apply unitWork_fiber (continuous_id.pow 2) (continuous_const.min ((continuous_id.pow 2).add continuous_const))
  intro z hz
  refine le_min (base_square hz) ?_
  change z ^ 2 ≤ z ^ 2 + foldLambda
  norm_num [foldLambda]

private theorem fold_unitWork_hull :
    unitWork foldHull = ∫ z in (-1 : ℝ)..1, 1 - z ^ 2 := by
  rw [hull_horizontal, swap_unitWork]
  apply unitWork_fiber (continuous_id.pow 2) continuous_const
  intro z hz
  exact base_square hz

/-- The declared unit-density hull adds the field-exterior gap of volume 1/6. -/
theorem fold_hull_signed_excess : unitWork foldHull - unitWork foldOverlap = 1 / 6 := by
  have cSq : Continuous (fun z : ℝ => z ^ 2) := continuous_id.pow 2
  have cMin : Continuous (fun z : ℝ => min 1 (z ^ 2 + foldLambda)) :=
    continuous_const.min (cSq.add continuous_const)
  rw [fold_unitWork_hull, fold_unitWork_true, ← intervalIntegral.integral_sub
    ((continuous_const.sub cSq).intervalIntegrable (-1) 1)
    ((cMin.sub cSq).intervalIntegrable (-1) 1), ← integral_pocket]
  apply intervalIntegral.integral_congr
  intro z _
  change 1 - z ^ 2 - (min 1 (z ^ 2 + foldLambda) - z ^ 2) = pocket z
  by_cases h : z ^ 2 + foldLambda ≤ 1
  · rw [min_eq_right h, pocket, max_eq_right (by unfold foldLambda at h; linarith)]
    unfold foldLambda
    ring
  · rw [min_eq_left (le_of_not_ge h), pocket, max_eq_left (by unfold foldLambda at h; linarith)]
    ring

/-- Two closed join endpoints give two labels and the same unit action on that fiber. -/
theorem fold_duplicate_join_same_work :
    let a := Real.sqrt foldLambda
    (0 : ℝ) ∈ Ioc (-a) 0 ∧ (0 : ℝ) ∈ Ico 0 a ∧
      (∫ _ in Ioc (-a) 0, (1 : ℝ)) + (∫ _ in Ico 0 a, (1 : ℝ)) =
        ∫ _ in {z | FoldMember foldLambda z}, (1 : ℝ) := by
  dsimp
  have event : 0 < foldLambda := by norm_num [foldLambda]
  have root : 0 < Real.sqrt foldLambda := Real.sqrt_pos.mpr event
  refine ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, root⟩, ?_⟩
  have sectionEq : {z | FoldMember foldLambda z} = Ioo (-Real.sqrt foldLambda) (Real.sqrt foldLambda) :=
    Set.ext (fun _ => fold_connected_fiber event le_rfl)
  rw [sectionEq]
  simp only [setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc_of_le (by linarith : -Real.sqrt foldLambda ≤ 0),
    Real.volume_real_Ico_of_le root.le,
    Real.volume_real_Ioo_of_le (by linarith : -Real.sqrt foldLambda ≤ Real.sqrt foldLambda)]
  ring

end

end Max.CoalescingOwnership

/-- info: 'Max.CoalescingOwnership.shear_split_signed_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoalescingOwnership.shear_split_signed_excess

/-- info: 'Max.CoalescingOwnership.shear_touch_signed_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoalescingOwnership.shear_touch_signed_excess

/-- info: 'Max.CoalescingOwnership.fold_hull_signed_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoalescingOwnership.fold_hull_signed_excess

/-- info: 'Max.CoalescingOwnership.fold_duplicate_join_same_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoalescingOwnership.fold_duplicate_join_same_work
