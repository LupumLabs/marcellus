import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Signed work for a two-branch height rule with one certified change of order. -/

namespace Max.HeightOrdering

open MeasureTheory Set

set_option autoImplicit false

noncomputable section

/-- The work for unit-depth overlap fibers where `|gap x| ≤ 1`. -/
def exactWork (gap density : ℝ → ℝ) (lo hi : ℝ) : ℝ :=
  ∫ x in lo..hi, density x * (1 - |gap x|)

/-- Work for the two branch formulas assigned by the chosen cut. The integral
orientation permits any real cut. A physical partition requires `lo ≤ cut ≤ hi`. -/
def splitWork (gap density : ℝ → ℝ) (lo hi cut : ℝ) : ℝ :=
  (∫ x in lo..cut, density x * (1 + gap x)) +
    ∫ x in cut..hi, density x * (1 - gap x)

/-- When the branch signs are certified throughout the two pieces, changing the
cut changes work only on the oriented interval between the crossing and the cut. -/
theorem splitWork_sub_exactWork_of_sign {gap density : ℝ → ℝ} {lo hi root cut : ℝ}
    (hgap : Continuous gap) (hdensity : Continuous density) (hlo : lo ≤ root) (hhi : root ≤ hi)
    (hleft : ∀ x ∈ Icc lo root, gap x ≤ 0) (hright : ∀ x ∈ Icc root hi, 0 ≤ gap x) :
    splitWork gap density lo hi cut - exactWork gap density lo hi =
      ∫ x in root..cut, 2 * gap x * density x := by
  let exactDensity (x : ℝ) := density x * (1 - |gap x|)
  let leftDensity (x : ℝ) := density x * (1 + gap x)
  let rightDensity (x : ℝ) := density x * (1 - gap x)
  have hexact : Continuous exactDensity := hdensity.mul (continuous_const.sub hgap.abs)
  have hleft_cont : Continuous leftDensity := hdensity.mul (continuous_const.add hgap)
  have hright_cont : Continuous rightDensity := hdensity.mul (continuous_const.sub hgap)
  have left_exact : (∫ x in lo..root, exactDensity x) = ∫ x in lo..root, leftDensity x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlo] at hx
    simp [exactDensity, leftDensity, abs_of_nonpos (hleft x hx)]
  have right_exact : (∫ x in root..hi, exactDensity x) = ∫ x in root..hi, rightDensity x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hhi] at hx
    simp [exactDensity, rightDensity, abs_of_nonneg (hright x hx)]
  have exact_split : exactWork gap density lo hi =
      (∫ x in lo..root, leftDensity x) + ∫ x in root..hi, rightDensity x := by
    change (∫ x in lo..hi, exactDensity x) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hexact.intervalIntegrable lo root)
      (hexact.intervalIntegrable root hi), left_exact, right_exact]
  rw [exact_split]
  change ((∫ x in lo..cut, leftDensity x) + ∫ x in cut..hi, rightDensity x) - _ = _
  calc
    _ = (∫ x in root..cut, leftDensity x) - ∫ x in root..cut, rightDensity x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hleft_cont.intervalIntegrable lo root)
        (hleft_cont.intervalIntegrable root cut),
        ← intervalIntegral.integral_add_adjacent_intervals (hright_cont.intervalIntegrable root cut)
          (hright_cont.intervalIntegrable cut hi)]
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_sub (hleft_cont.intervalIntegrable root cut)
        (hright_cont.intervalIntegrable root cut)]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [leftDensity, rightDensity]
      ring

/-- A monotone gap and a zero certify the required order throughout both pieces. -/
theorem splitWork_sub_exactWork {gap density : ℝ → ℝ} {lo hi root cut : ℝ}
    (hgap : Continuous gap) (hdensity : Continuous density) (hmono : Monotone gap)
    (hzero : gap root = 0) (hlo : lo ≤ root) (hhi : root ≤ hi) :
    splitWork gap density lo hi cut - exactWork gap density lo hi =
      ∫ x in root..cut, 2 * gap x * density x := by
  apply splitWork_sub_exactWork_of_sign hgap hdensity hlo hhi
  · intro x hx
    exact (hmono hx.2).trans_eq hzero
  · intro x hx
    exact hzero.symm.trans_le (hmono hx.1)

/-- Certified branch signs and a pointwise gap estimate from the crossing give
a quadratic bound on the cut error. -/
theorem abs_splitWork_sub_exactWork_le_of_sign {gap density : ℝ → ℝ} {lo hi root cut M F : ℝ}
    (hgap : Continuous gap) (hdensity : Continuous density) (hlo : lo ≤ root) (hhi : root ≤ hi)
    (hleft : ∀ x ∈ Icc lo root, gap x ≤ 0) (hright : ∀ x ∈ Icc root hi, 0 ≤ gap x)
    (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hboundGap : ∀ x ∈ uIcc root cut, |gap x| ≤ M * |x - root|)
    (hboundDensity : ∀ x ∈ uIcc root cut, |density x| ≤ F) :
    |splitWork gap density lo hi cut - exactWork gap density lo hi| ≤ M * F * |cut - root|^2 := by
  rw [splitWork_sub_exactWork_of_sign hgap hdensity hlo hhi hleft hright]
  let majorant (x : ℝ) := (2 * M * F) * |x - root|
  have hmajorant : Continuous majorant := continuous_const.mul (continuous_id.sub continuous_const).abs
  have hpointwise (x : ℝ) (hx : x ∈ uIoc root cut) : ‖2 * gap x * density x‖ ≤ majorant x := by
    have hxc := uIoc_subset_uIcc hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * (M * |x - root|)) * F :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hboundGap x hxc) (by norm_num))
          (hboundDensity x hxc) (abs_nonneg _) (by positivity)
      _ = _ := by
        dsimp [majorant]
        ring
  have hintegral : (∫ x in uIoc root cut, |x - root|) = |cut - root|^2 / 2 := by
    have h := integral_pow_abs_sub_uIoc (a := root) (b := cut) 1
    norm_num at h ⊢
    exact h
  calc
    _ ≤ |∫ x in root..cut, majorant x| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_abs_of_norm_le
        (ae_restrict_of_forall_mem measurableSet_uIoc hpointwise) (hmajorant.intervalIntegrable root cut)
    _ = _ := by
      rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
      change |(∫ x in uIoc root cut, (2 * M * F) * |x - root|)| = _
      rw [MeasureTheory.integral_const_mul, hintegral]
      have hfactor : 0 ≤ 2 * M * F := mul_nonneg (mul_nonneg (by norm_num) hM) hF
      rw [abs_of_nonneg (mul_nonneg hfactor (by positivity))]
      ring

/-- A monotone gap and its zero supply the branch signs for the quadratic bound. -/
theorem abs_splitWork_sub_exactWork_le {gap density : ℝ → ℝ} {lo hi root cut M F : ℝ}
    (hgap : Continuous gap) (hdensity : Continuous density) (hmono : Monotone gap)
    (hzero : gap root = 0) (hlo : lo ≤ root) (hhi : root ≤ hi) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hboundGap : ∀ x ∈ uIcc root cut, |gap x| ≤ M * |x - root|)
    (hboundDensity : ∀ x ∈ uIcc root cut, |density x| ≤ F) :
    |splitWork gap density lo hi cut - exactWork gap density lo hi| ≤ M * F * |cut - root|^2 :=
  abs_splitWork_sub_exactWork_le_of_sign hgap hdensity hlo hhi
    (fun _ hx => (hmono hx.2).trans_eq hzero) (fun _ hx => hzero.symm.trans_le (hmono hx.1))
    hM hF hboundGap hboundDensity

/-- A uniform gap enclosure bounds the signed work change even if neither
gap's crossings have been isolated. -/
theorem abs_exactWork_sub_exactWork_le {gap₁ gap₂ density : ℝ → ℝ} {lo hi δ : ℝ}
    (hgap₁ : Continuous gap₁) (hgap₂ : Continuous gap₂) (hdensity : Continuous density) (hle : lo ≤ hi)
    (hgap : ∀ x ∈ Icc lo hi, |gap₁ x - gap₂ x| ≤ δ) :
    |exactWork gap₁ density lo hi - exactWork gap₂ density lo hi| ≤ δ * ∫ x in lo..hi, |density x| := by
  have h₁ : Continuous (fun x => density x * (1 - |gap₁ x|)) :=
    hdensity.mul (continuous_const.sub hgap₁.abs)
  have h₂ : Continuous (fun x => density x * (1 - |gap₂ x|)) :=
    hdensity.mul (continuous_const.sub hgap₂.abs)
  have hdiff : Continuous (fun x => density x * (|gap₂ x| - |gap₁ x|)) :=
    hdensity.mul (hgap₂.abs.sub hgap₁.abs)
  unfold exactWork
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable lo hi) (h₂.intervalIntegrable lo hi)]
  have hrewrite : (fun x => density x * (1 - |gap₁ x|) - density x * (1 - |gap₂ x|)) =
      fun x => density x * (|gap₂ x| - |gap₁ x|) := by
    funext x
    ring
  rw [hrewrite]
  calc
    _ ≤ ∫ x in lo..hi, |density x * (|gap₂ x| - |gap₁ x|)| :=
      intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ x in lo..hi, δ * |density x| := by
      apply intervalIntegral.integral_mono_on hle (hdiff.abs.intervalIntegrable lo hi)
        ((continuous_const.mul hdensity.abs).intervalIntegrable lo hi)
      intro x hx
      change |density x * (|gap₂ x| - |gap₁ x|)| ≤ δ * |density x|
      rw [abs_mul, mul_comm δ]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [abs_sub_comm]
      exact hgap x hx
    _ = _ := intervalIntegral.integral_const_mul δ _

end

end Max.HeightOrdering

/-- info: 'Max.HeightOrdering.splitWork_sub_exactWork_of_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightOrdering.splitWork_sub_exactWork_of_sign

/-- info: 'Max.HeightOrdering.splitWork_sub_exactWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightOrdering.splitWork_sub_exactWork

/-- info: 'Max.HeightOrdering.abs_splitWork_sub_exactWork_le_of_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightOrdering.abs_splitWork_sub_exactWork_le_of_sign

/-- info: 'Max.HeightOrdering.abs_splitWork_sub_exactWork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightOrdering.abs_splitWork_sub_exactWork_le

/-- info: 'Max.HeightOrdering.abs_exactWork_sub_exactWork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightOrdering.abs_exactWork_sub_exactWork_le
