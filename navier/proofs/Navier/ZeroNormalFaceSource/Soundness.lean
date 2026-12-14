import Navier.ZeroNormalFaceSource.WordSoundness
import Navier.ZeroNormalFace.AffineFrontier
import Mathlib.Tactic.Ring

namespace Navier.ZeroNormalFaceSource

open Aeneas.Std Aeneas.Std.Result NavierZeroNormalFaceSource
open Navier.ZeroNormalFace Set
open Navier.FirstGateTransferSource (AffineFlow)

/-- The exact values in the supplied translated face chart. -/
noncomputable def word (value : I64) : ℝ := (value.val : ℝ) / (wordScale : ℝ)

def supplyingMode (i : ZeroNormalFaceInput) : Mode → ZeroNormalFaceMode
  | .a => i.a
  | .b => i.b

noncomputable def decodeFamily (i : ZeroNormalFaceInput) : Family where
  v := word i.a.axial_at_origin
  w := word i.a.lateral_at_origin
  xShift := 0
  yShift := 0
  slope mode := word (supplyingMode i mode).axial_slope
  normalSlope mode := word (supplyingMode i mode).normal_slope

noncomputable def decodeProblem (i : ZeroNormalFaceInput) : Problem where
  x0 := word i.start_x
  y0 := word i.start_y
  xf := word i.finish_x
  sideLo := word i.patch.y_lower
  sideHi := word i.patch.y_upper
  gateLo := word i.gate_lower
  gateHi := word i.gate_upper
  deadline := word i.clock.deadline - word i.clock.launch
  hold := word i.clock.hold_end - word i.clock.launch

private theorem word_le {a b : I64} (h : a.val ≤ b.val) : word a ≤ word b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num [wordScale])

private theorem word_lt {a b : I64} (h : a.val < b.val) : word a < word b :=
  div_lt_div_of_pos_right (Int.cast_lt.mpr h) (by norm_num [wordScale])

private theorem word_pos {a : I64} (h : 0 < a.val) : 0 < word a :=
  div_pos (Int.cast_pos.mpr h) (by norm_num [wordScale])

private theorem product_eq (a b : I64) :
    word a * word b = ((a.val * b.val : ℤ) : ℝ) / (wordScale : ℝ)^2 := by
  simp only [word, Int.cast_mul]
  norm_num [wordScale]
  ring

private theorem product_le {a b : ℤ} (h : a ≤ b) :
    (a : ℝ) / (wordScale : ℝ)^2 ≤ (b : ℝ) / (wordScale : ℝ)^2 :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (sq_nonneg _)

private theorem product_lt {a b : ℤ} (h : a < b) :
    (a : ℝ) / (wordScale : ℝ)^2 < (b : ℝ) / (wordScale : ℝ)^2 :=
  div_lt_div_of_pos_right (Int.cast_lt.mpr h) (by norm_num [wordScale])

private theorem half_eq {a b : I64} (h : a.val = 2 * b.val) : word a / 2 = word b := by
  simp only [word, h, Int.cast_mul, Int.cast_ofNat]
  ring

theorem checked_clock {i : ZeroNormalFaceInput} {verdict : ZeroNormalFaceVerdict}
    (accepted : check_zero_normal_face i = .ok (.Ok verdict)) :
    0 ≤ (decodeProblem i).deadline ∧ (decodeProblem i).deadline ≤ (decodeProblem i).hold := by
  have words := (check_words_sound accepted).1
  exact ⟨sub_nonneg.mpr (word_le words.deadlineAfterLaunch),
    sub_le_sub_right (word_le words.deadlineInHold) _⟩

theorem checked_launch_on_face {i : ZeroNormalFaceInput} {verdict : ZeroNormalFaceVerdict}
    (accepted : check_zero_normal_face i = .ok (.Ok verdict)) : word i.start_z = 0 := by
  simp [word, (check_words_sound accepted).1.launchOnFace]

/-- Each decoded equation uses its own supplying trace and the common face chart. -/
theorem checked_field_rates {i : ZeroNormalFaceInput} {verdict : ZeroNormalFaceVerdict}
    (accepted : check_zero_normal_face i = .ok (.Ok verdict)) (mode : Mode) (x y z : ℝ) :
    let m := supplyingMode i mode
    let field := (decodeFamily i).field
    (field.axial mode).rate x = word m.axial_at_origin + word m.axial_slope * x ∧
    (field.lateral mode).rate y = word m.lateral_at_origin + word m.lateral_slope * y ∧
    field.normalSlope mode * z = word m.normal_at_face + word m.normal_slope * z := by
  have words := (check_words_sound accepted).1
  cases mode
  · simp [decodeFamily, supplyingMode, Family.field, AffineFlow.rate,
      half_eq words.lateralSlopeA]
    simp [word, words.normalZeroA]
  · have vEq : word i.a.axial_at_origin = word i.b.axial_at_origin := by
      rw [word, word, words.sameAxialBase]
    have wEq : word i.a.lateral_at_origin = word i.b.lateral_at_origin := by
      rw [word, word, words.sameLateralBase]
    simp [decodeFamily, supplyingMode, Family.field, AffineFlow.rate,
      half_eq words.lateralSlopeB, vEq, wEq]
    simp [word, words.normalZeroB]

private theorem axial_product_pos {m : ZeroNormalFaceMode} {x : I64}
    (h : 0 < axialProduct m x) :
    0 < word m.axial_at_origin + word m.axial_slope * word x := by
  have eq : word m.axial_at_origin + word m.axial_slope * word x =
      (axialProduct m x : ℝ) / (wordScale : ℝ)^2 := by
    simp only [word, axialProduct, Int.cast_add, Int.cast_mul]
    norm_num [wordScale]
    ring
  rw [eq]
  exact div_pos (Int.cast_pos.mpr h) (by norm_num [wordScale])

/-- The two endpoint comparisons for each mode check the entire axial slab. -/
theorem checked_axial_rates_pos {i : ZeroNormalFaceInput} {verdict : ZeroNormalFaceVerdict}
    (accepted : check_zero_normal_face i = .ok (.Ok verdict))
    (mode : Mode) (x : ℝ) (hx : x ∈ Icc (decodeProblem i).x0 (decodeProblem i).xf) :
    0 < ((decodeFamily i).field.axial mode).rate x := by
  have words := (check_words_sound accepted).1
  have atStart : 0 < word (supplyingMode i mode).axial_at_origin +
      word (supplyingMode i mode).axial_slope * word i.start_x := by
    cases mode
    · exact axial_product_pos words.forwardAStart
    · exact axial_product_pos words.forwardBStart
  have atFinish : 0 < word (supplyingMode i mode).axial_at_origin +
      word (supplyingMode i mode).axial_slope * word i.finish_x := by
    cases mode
    · exact axial_product_pos words.forwardAFinish
    · exact axial_product_pos words.forwardBFinish
  rw [(checked_field_rates accepted mode x 0 0).1]
  rcases le_or_gt 0 (word (supplyingMode i mode).axial_slope) with nonneg | neg
  · exact atStart.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hx.1 nonneg) _)
  · exact atFinish.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hx.2 neg.le) _)

private theorem clock_eq (i : ZeroNormalFaceInput) :
    (decodeFamily i).v * (decodeProblem i).deadline =
    (clockProduct i : ℝ) / (wordScale : ℝ)^2 := by
  simp only [decodeFamily, decodeProblem, word, clockProduct, Int.cast_mul, Int.cast_sub]
  norm_num [wordScale]
  ring

private theorem distance_eq (i : ZeroNormalFaceInput) :
    (decodeProblem i).xf - (decodeProblem i).x0 =
    (distanceProduct i : ℝ) / (wordScale : ℝ)^2 := by
  simp only [decodeProblem, word, distanceProduct, Int.cast_mul, Int.cast_sub]
  norm_num [wordScale]
  ring

private theorem reference_eq (i : ZeroNormalFaceInput) (hv : 0 < (decodeFamily i).v) :
    (decodeFamily i).v * (decodeFamily i).criticalY (decodeProblem i) =
    (referenceProduct i : ℝ) / (wordScale : ℝ)^2 := by
  let f := decodeFamily i
  let p := decodeProblem i
  calc
    f.v * f.criticalY p = f.v * (f.ratio * p.xf) := by
      simp [Family.criticalY, f, decodeFamily]
    _ = (f.ratio * f.v) * p.xf := by ring
    _ = f.w * p.xf := by rw [f.ratio_mul_v hv]
    _ = _ := product_eq _ _

private theorem gate_eq (i : ZeroNormalFaceInput) :
    (decodeFamily i).v * (decodeProblem i).gateLo =
    (gateProduct i : ℝ) / (wordScale : ℝ)^2 := product_eq _ _

private theorem slope_product_neg (i : ZeroNormalFaceInput) (words : CheckedCalibration i) :
    (decodeFamily i).slope .a * (decodeFamily i).slope .b < 0 := by
  change word i.a.axial_slope * word i.b.axial_slope < 0
  rw [product_eq]
  exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr words.oppositeSlopes) (by norm_num [wordScale])

private theorem exists_weight (f : Family) (h : f.slope .a * f.slope .b < 0) :
    ∃ weight ∈ Icc (0 : ℝ) 1, f.mixedSlope weight = 0 := by
  rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Family.exists_zero_mix_of_opposite_sign ha hb
  · obtain ⟨weight, hw, hzero⟩ := Family.exists_zero_mix_of_opposite_sign hb ha
    refine ⟨1 - weight, ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩, ?_⟩
    calc
      f.mixedSlope (1 - weight) = mix weight (f.slope .b) (f.slope .a) := by
        simp only [Family.mixedSlope, mix]
        ring
      _ = 0 := hzero

/-- The meaning of the particular verdict emitted by the Rust checker. -/
def VerdictHolds (i : ZeroNormalFaceInput) : ZeroNormalFaceVerdict → Prop
  | .Excluded => ∀ path : Trace (decodeFamily i).field, ¬ path.Hits (decodeProblem i)
  | .RelaxedOnlyHit => ∃ path : Trace (decodeFamily i).field,
      path.Hits (decodeProblem i) ∧ path.stop = (decodeProblem i).deadline ∧
      path.y path.stop = (decodeProblem i).gateLo

/-- The emitted verdict refers to the actual pair of exact held traces. Every
accepted return excludes named hits. The classification specifies whether
the relaxed hit is also excluded or constructively realized. -/
theorem check_zero_normal_face_sound {i : ZeroNormalFaceInput} {verdict : ZeroNormalFaceVerdict}
    (accepted : check_zero_normal_face i = .ok (.Ok verdict)) :
    (∀ path : Trace (decodeFamily i).field, path.Named → ¬ path.Hits (decodeProblem i)) ∧
    VerdictHolds i verdict := by
  obtain ⟨words, result⟩ := check_words_sound accepted
  let f := decodeFamily i
  let p := decodeProblem i
  have hv : 0 < f.v := word_pos words.axialBasePos
  have hw : 0 < f.w := word_pos words.lateralBasePos
  have width : p.x0 < p.xf := word_lt words.finishAhead
  have startForward (mode : Mode) : 0 < (f.field.axial mode).rate p.x0 :=
    checked_axial_rates_pos accepted mode p.x0 ⟨le_rfl, width.le⟩
  have hStart : 0 < p.x0 + f.xShift := by
    change 0 < word i.start_x + 0
    rw [add_zero]
    exact word_pos words.positiveLaunchX
  have hLaunch : p.y0 + f.yShift = f.ratio * (p.x0 + f.xShift) := by
    change p.y0 + 0 = (f.w / f.v) * (p.x0 + 0)
    rw [add_zero, add_zero, div_mul_eq_mul_div, eq_div_iff hv.ne', mul_comm p.y0 f.v]
    change word i.a.axial_at_origin * word i.start_y = word i.a.lateral_at_origin * word i.start_x
    rw [product_eq, product_eq, words.launchOnReference]
  have hLower : f.criticalY p ≤ p.gateLo := by
    apply (mul_le_mul_iff_right₀ hv).mp
    rw [reference_eq i hv, gate_eq]
    exact product_le words.aboveCriticalY
  have hDeadline : p.deadline ≤ f.criticalTime p := by
    apply (le_div_iff₀ hv).mpr
    rw [mul_comm p.deadline f.v, clock_eq, distance_eq]
    exact product_le words.byCriticalTime
  have slopes : f.slope .a * f.slope .b < 0 := slope_product_neg i words
  have nonzero : f.slope .a ≠ 0 ∧ f.slope .b ≠ 0 :=
    ⟨fun h ↦ by simp [h] at slopes, fun h ↦ by simp [h] at slopes⟩
  refine ⟨fun path named ↦ f.no_named_hit_of_calibration p hv hw width startForward hStart
    hLaunch nonzero hLower hDeadline named, ?_⟩
  cases verdict
  · have strict : f.criticalY p < p.gateLo ∨ p.deadline < f.criticalTime p := by
      rcases result with earlier | higher
      · right
        apply (lt_div_iff₀ hv).mpr
        rw [mul_comm p.deadline f.v, clock_eq, distance_eq]
        exact product_lt earlier
      · left
        apply (mul_lt_mul_iff_right₀ hv).mp
        rw [reference_eq i hv, gate_eq]
        exact product_lt higher
    exact fun path ↦ f.no_hit_of_strict_calibration p hv hw width startForward hStart
      hLaunch hLower hDeadline strict
  · obtain ⟨timeExact, gateExact, topClear⟩ := result
    have atDeadline : f.criticalTime p = p.deadline := by
      apply (div_eq_iff hv.ne').mpr
      rw [mul_comm p.deadline f.v, distance_eq, clock_eq, timeExact]
    have atLowerGate : f.criticalY p = p.gateLo := by
      apply mul_left_cancel₀ hv.ne'
      rw [reference_eq i hv, gate_eq, gateExact]
    have hi : f.criticalY p < p.sideHi := by
      apply (mul_lt_mul_iff_right₀ hv).mp
      rw [reference_eq i hv]
      change (referenceProduct i : ℝ) / (wordScale : ℝ)^2 <
        word i.a.axial_at_origin * word i.patch.y_upper
      rw [product_eq]
      exact product_lt topClear
    have lo : p.sideLo < p.y0 := word_lt words.patchYLower
    have gate : f.criticalY p ∈ Icc p.gateLo p.gateHi := by
      rw [atLowerGate]
      exact ⟨le_rfl, word_le words.gateOrdered⟩
    obtain ⟨weight, hwIcc, hwSlope⟩ := exists_weight f slopes
    obtain ⟨path, hit, stop, terminal⟩ := f.relaxed_hit_at_critical p hv hw width hLaunch lo hi
      gate atDeadline.le (atDeadline.trans_le (checked_clock accepted).2) weight hwIcc hwSlope
    exact ⟨path, hit, stop.trans atDeadline, terminal.trans atLowerGate⟩

end Navier.ZeroNormalFaceSource
