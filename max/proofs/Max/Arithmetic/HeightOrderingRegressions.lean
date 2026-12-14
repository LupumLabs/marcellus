import Max.Arithmetic.HeightOrdering

/-! Exact controls for the signed height rule, order completeness, and omission. -/

namespace Max.HeightOrderingRegressions

open MeasureTheory Set Max.HeightOrdering

set_option autoImplicit false

noncomputable section

/-- For an affine gap the quadratic order defect is attained by constant
densities, with either sign and on either side of the crossing. -/
theorem affine_defect (value cut : ℝ) :
    splitWork id (fun _ => value) (-1) 1 cut - exactWork id (fun _ => value) (-1) 1 =
      value * cut^2 := by
  rw [splitWork_sub_exactWork (root := 0) continuous_id continuous_const monotone_id rfl
    (by norm_num) (by norm_num)]
  change (∫ x in (0 : ℝ)..cut, (2 * x) * value) = _
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- A cubic gap can turn back within both sign regions. Its branch signs still
certify a quadratic bound at the cut `1 / 2`. -/
theorem nonmonotone_branch_signs_bound :
    let gap := fun x : ℝ => x * (1 - x^2) / 2
    ¬ MonotoneOn gap (Icc (-1) 1) ∧
    |splitWork gap (fun _ => 1) (-1) 1 (1 / 2) - exactWork gap (fun _ => 1) (-1) 1| ≤ 1 / 8 := by
  let gap (x : ℝ) := x * (1 - x^2) / 2
  change ¬ MonotoneOn gap (Icc (-1) 1) ∧
    |splitWork gap (fun _ => 1) (-1) 1 (1 / 2) - exactWork gap (fun _ => 1) (-1) 1| ≤ 1 / 8
  constructor
  · intro hmono
    have h := hmono (show (1 / 2 : ℝ) ∈ Icc (-1) 1 by norm_num [mem_Icc])
      (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num [mem_Icc]) (by norm_num)
    norm_num [gap] at h
  have hgap : Continuous gap := by unfold gap; fun_prop
  have hfactor (x : ℝ) (hlo : -1 ≤ x) (hhi : x ≤ 1) : 0 ≤ 1 - x^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ x + 1 by linarith only [hlo]) (sub_nonneg.mpr hhi)]
  have hleft (x : ℝ) (hx : x ∈ Icc (-1) 0) : gap x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hx.2 (hfactor x hx.1 (hx.2.trans zero_le_one))) (by norm_num)
  have hright (x : ℝ) (hx : x ∈ Icc 0 1) : 0 ≤ gap x :=
    div_nonneg (mul_nonneg hx.1 (hfactor x ((by norm_num : (-1 : ℝ) ≤ 0).trans hx.1) hx.2)) (by norm_num)
  have hlinear (x : ℝ) (hx : x ∈ uIcc 0 (1 / 2)) : |gap x| ≤ (1 / 2) * |x - 0| := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    have hsign := hright x ⟨hx.1, hx.2.trans (by norm_num)⟩
    rw [abs_of_nonneg hsign, sub_zero, abs_of_nonneg hx.1]
    unfold gap
    nlinarith only [mul_nonneg hx.1 (sq_nonneg x)]
  have hbound := abs_splitWork_sub_exactWork_le_of_sign (lo := -1) (hi := 1) (cut := 1 / 2)
    (root := 0) (M := 1 / 2) (F := 1) (density := fun _ => 1) hgap continuous_const
    (by norm_num) (by norm_num) hleft hright (by norm_num) (by norm_num) hlinear (by simp)
  norm_num at hbound
  exact hbound

def twoCrossingGap (x : ℝ) : ℝ := x * (x - 1)

/-- The cut is exactly at an increasing crossing and the fiber widths are
positive, yet the other crossing contributes a nonzero order defect. -/
theorem two_crossings_defeat_single_cut :
    twoCrossingGap 0 = 0 ∧ twoCrossingGap 1 = 0 ∧
    (∀ x ∈ Icc (-1 / 2) (3 / 2), |twoCrossingGap x| ≤ 3 / 4) ∧
    splitWork twoCrossingGap (fun _ => 1) (-1 / 2) (3 / 2) 1 -
      exactWork twoCrossingGap (fun _ => 1) (-1 / 2) (3 / 2) = 1 / 3 := by
  refine ⟨by norm_num [twoCrossingGap], by norm_num [twoCrossingGap], ?_, ?_⟩
  · intro x hx
    apply abs_le.mpr
    unfold twoCrossingGap
    constructor
    · nlinarith only [sq_nonneg (x - 1 / 2)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  have hgap : Continuous twoCrossingGap := continuous_id.mul (continuous_id.sub continuous_const)
  have hlocal := splitWork_sub_exactWork_of_sign (gap := twoCrossingGap) (density := fun _ => 1)
    (lo := 0) (hi := 3 / 2) (root := 1) (cut := 1) hgap continuous_const (by norm_num) (by norm_num)
    (fun x hx => mul_nonpos_of_nonneg_of_nonpos hx.1 (sub_nonpos.mpr hx.2))
    (fun x hx => mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hx.1) (sub_nonneg.mpr hx.1))
  have hleft : Continuous (fun x => 1 + twoCrossingGap x) := continuous_const.add hgap
  have hright : Continuous (fun x => 1 - twoCrossingGap x) := continuous_const.sub hgap
  have hexact : Continuous (fun x => 1 - |twoCrossingGap x|) := continuous_const.sub hgap.abs
  have hleft_exact : (∫ x in (-1 / 2 : ℝ)..(0 : ℝ), 1 - |twoCrossingGap x|) =
      ∫ x in (-1 / 2 : ℝ)..(0 : ℝ), 1 - twoCrossingGap x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hx
    have hx_nonneg : 0 ≤ twoCrossingGap x :=
      mul_nonneg_of_nonpos_of_nonpos hx.2 (by linarith only [hx.2])
    simp only [abs_of_nonneg hx_nonneg]
  have hdiff : (∫ x in (-1 / 2 : ℝ)..(0 : ℝ), 1 + twoCrossingGap x) -
      (∫ x in (-1 / 2 : ℝ)..(0 : ℝ), 1 - twoCrossingGap x) = 1 / 3 := by
    rw [← intervalIntegral.integral_sub (hleft.intervalIntegrable _ _) (hright.intervalIntegrable _ _)]
    calc
      _ = ∫ x in (-1 / 2 : ℝ)..(0 : ℝ), 2 * (x^2 - x) := by
        apply intervalIntegral.integral_congr
        intro x _
        unfold twoCrossingGap
        ring
      _ = _ := by
        have square : IntervalIntegrable (fun x : ℝ => x^2) volume (-1 / 2) 0 :=
          (continuous_id.pow 2).intervalIntegrable _ _
        have linear : IntervalIntegrable (fun x : ℝ => x) volume (-1 / 2) 0 :=
          continuous_id.intervalIntegrable _ _
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub square linear, integral_pow, integral_id]
        norm_num
  unfold splitWork exactWork at hlocal ⊢
  simp only [one_mul, intervalIntegral.integral_same] at hlocal ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (hleft.intervalIntegrable (-1 / 2) 0)
    (hleft.intervalIntegrable 0 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hexact.intervalIntegrable (-1 / 2) 0)
      (hexact.intervalIntegrable 0 (3 / 2)), hleft_exact]
  linarith only [hlocal, hdiff]

/-- At a cubic contact the correct cut has zero order error for every symmetric
strip. Omitting the whole strip loses at least its half-width in work. -/
theorem cubic_omission_scales_linearly (halfWidth : ℝ) (h0 : 0 ≤ halfWidth) (h1 : halfWidth ≤ 1) :
    let gap := fun x : ℝ => x^3 / 2
    splitWork gap (fun _ => 1) (-halfWidth) halfWidth 0 -
      exactWork gap (fun _ => 1) (-halfWidth) halfWidth = 0 ∧
    exactWork gap (fun _ => 1) (-halfWidth) halfWidth = 2 * halfWidth - halfWidth^4 / 4 ∧
    halfWidth ≤ exactWork gap (fun _ => 1) (-halfWidth) halfWidth := by
  dsimp
  have hgap : Continuous (fun x : ℝ => x^3 / 2) := (continuous_id.pow 3).div_const 2
  have hmono : Monotone (fun x : ℝ => x^3 / 2) := by
    intro x y hxy
    exact div_le_div_of_nonneg_right ((show Odd 3 by decide).strictMono_pow.monotone hxy) (by norm_num)
  have hdefect := splitWork_sub_exactWork (gap := fun x : ℝ => x^3 / 2) (density := fun _ => 1)
    (lo := -halfWidth) (hi := halfWidth) (root := 0) (cut := 0) hgap continuous_const hmono
    (by norm_num) (neg_nonpos.mpr h0) h0
  rw [intervalIntegral.integral_same] at hdefect
  have hsplit : splitWork (fun x : ℝ => x^3 / 2) (fun _ => 1) (-halfWidth) halfWidth 0 =
      2 * halfWidth - halfWidth^4 / 4 := by
    unfold splitWork
    simp only [one_mul]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hgap.intervalIntegrable _ _),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hgap.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_div, integral_pow, integral_one]
    norm_num
    ring
  have hexact : exactWork (fun x : ℝ => x^3 / 2) (fun _ => 1) (-halfWidth) halfWidth =
      2 * halfWidth - halfWidth^4 / 4 := by linarith only [hdefect, hsplit]
  refine ⟨hdefect, hexact, ?_⟩
  rw [hexact]
  have hpow : halfWidth^4 ≤ halfWidth := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (pow_le_one₀ h0 h1 : halfWidth^3 ≤ 1) h0
  linarith only [h0, hpow]

end

end Max.HeightOrderingRegressions

/-- info: 'Max.HeightOrderingRegressions.affine_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightOrderingRegressions.affine_defect

/-- info: 'Max.HeightOrderingRegressions.nonmonotone_branch_signs_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightOrderingRegressions.nonmonotone_branch_signs_bound

/-- info: 'Max.HeightOrderingRegressions.two_crossings_defeat_single_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightOrderingRegressions.two_crossings_defeat_single_cut

/-- info: 'Max.HeightOrderingRegressions.cubic_omission_scales_linearly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightOrderingRegressions.cubic_omission_scales_linearly
