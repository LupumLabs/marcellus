import Navier.Endpoint.JointGuard.BenchmarkReplay.Types
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact integer checks for the registered benchmark's affine replay windows. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

private def minNumerator (x : Affine) : ℤ := 100 * x.constant - (5 * |x.a| + |x.b|)

private def absNumerator (x : Affine) : ℤ := 100 * |x.constant| + 5 * |x.a| + |x.b|

private def errorAffine (x : Affine) (scale : ℕ) : Affine where
  constant := 400 * x.constant - 4 * scale
  a := 400 * x.a
  b := 400 * x.b + 5 * scale

private def checkEndpoint (N lowerNumerator lowerDenominator scale : ℕ) (x : Affine) : Bool :=
  decide (100 * (scale : ℤ) * (lowerNumerator : ℤ) ≤ (lowerDenominator : ℤ) * minNumerator x) &&
  decide (150 * (N : ℤ) * absNumerator (errorAffine x scale) ≤ 113 * 40000 * (scale : ℤ))

/-- Refuse invalid scales before checking the gap bound and error at both endpoints. -/
def checkWindow (N lowerNumerator lowerDenominator : ℕ) (w : GapWindow) : Bool :=
  if 0 < N ∧ 0 < lowerDenominator then
    checkEndpoint N lowerNumerator lowerDenominator w.scale w.start &&
    checkEndpoint N lowerNumerator lowerDenominator w.scale w.finish
  else false

private noncomputable def boxRadius (a b : ℝ) : ℝ := 1 / 20 * |a| + 1 / 100 * |b|

private theorem abs_term_le (p : ℝ) {a r : ℝ} (bound : |a| ≤ r) : |a * p| ≤ r * |p| := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right bound (abs_nonneg p)

private theorem exists_min_term (p r : ℝ) (nonnegative : 0 ≤ r) :
    ∃ a, |a| ≤ r ∧ a * p = -(r * |p|) := by
  by_cases sign : 0 ≤ p
  · exact ⟨-r, by simp [abs_of_nonneg nonnegative], by rw [abs_of_nonneg sign, neg_mul]⟩
  · refine ⟨r, by simp [abs_of_nonneg nonnegative], ?_⟩
    rw [abs_of_neg (lt_of_not_ge sign), mul_neg, neg_neg]

private theorem min_affine_box_iff (c u v lower : ℝ) :
    (∀ a b : ℝ, |a| ≤ 1 / 20 → |b| ≤ 1 / 100 → lower ≤ c + a * u + b * v) ↔
      lower ≤ c - boxRadius u v := by
  constructor
  · intro bound
    obtain ⟨a, ha, hminA⟩ := exists_min_term u (1 / 20) (by norm_num)
    obtain ⟨b, hb, hminB⟩ := exists_min_term v (1 / 100) (by norm_num)
    have minimum := bound a b ha hb
    rw [hminA, hminB] at minimum
    unfold boxRadius
    linarith only [minimum]
  · intro bound a b ha hb
    unfold boxRadius at bound
    linarith only [bound, (abs_le.mp (abs_term_le u ha)).1, (abs_le.mp (abs_term_le v hb)).1]

private theorem abs_affine_box_iff (c u v radius : ℝ) :
    (∀ a b : ℝ, |a| ≤ 1 / 20 → |b| ≤ 1 / 100 → |c + a * u + b * v| ≤ radius) ↔
      |c| + boxRadius u v ≤ radius := by
  constructor
  · intro bound
    have lower := (min_affine_box_iff c u v (-radius)).mp
      (fun a b ha hb => (abs_le.mp (bound a b ha hb)).1)
    have upper := (min_affine_box_iff (-c) (-u) (-v) (-radius)).mp (by
      intro a b ha hb
      simpa only [mul_neg] using (show -radius ≤ -c + -(a * u) + -(b * v) by
        linarith only [(abs_le.mp (bound a b ha hb)).2]))
    have negRadius : boxRadius (-u) (-v) = boxRadius u v := by simp [boxRadius]
    rw [negRadius] at upper
    have center : |c| ≤ radius - boxRadius u v := abs_le.mpr
      ⟨by linarith only [lower], by linarith only [upper]⟩
    linarith only [center]
  · intro bound a b ha hb
    unfold boxRadius at bound
    linarith only [bound, abs_add_le (c + a * u) (b * v), abs_add_le c (a * u),
      abs_term_le u ha, abs_term_le v hb]

private theorem cast_minNumerator (x : Affine) :
    (minNumerator x : ℝ) = 100 * ((x.constant : ℝ) - boxRadius x.a x.b) := by
  simp only [minNumerator, boxRadius, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Int.cast_abs]
  ring

private theorem cast_absNumerator (x : Affine) :
    (absNumerator x : ℝ) = 100 * (|(x.constant : ℝ)| + boxRadius x.a x.b) := by
  simp only [absNumerator, boxRadius, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_abs]
  ring

private theorem lower_check_iff {lowerNumerator lowerDenominator scale : ℕ} (x : Affine)
    (denominatorPositive : 0 < lowerDenominator) (scalePositive : 0 < scale) :
    (100 * (scale : ℤ) * (lowerNumerator : ℤ) ≤ (lowerDenominator : ℤ) * minNumerator x) ↔
      ∀ a b : ℝ, |a| ≤ 1 / 20 → |b| ≤ 1 / 100 →
        (lowerNumerator : ℝ) / lowerDenominator ≤ x.eval a b / scale := by
  have den : (0 : ℝ) < lowerDenominator := by exact_mod_cast denominatorPositive
  have scaleReal : (0 : ℝ) < scale := by exact_mod_cast scalePositive
  calc
    _ ↔ (100 : ℝ) * (scale : ℝ) * (lowerNumerator : ℝ) ≤
        (lowerDenominator : ℝ) * (minNumerator x : ℝ) := by
      constructor <;> intro h <;> exact_mod_cast h
    _ ↔ (lowerNumerator : ℝ) * (scale : ℝ) / lowerDenominator ≤
        (x.constant : ℝ) - boxRadius x.a x.b := by
      rw [cast_minNumerator, div_le_iff₀ den]
      constructor <;> intro h <;> nlinarith only [h]
    _ ↔ _ := by
      rw [← min_affine_box_iff]
      constructor <;> intro h a b ha hb
      · exact (div_le_div_iff₀ den scaleReal).2 ((div_le_iff₀ den).1 (h a b ha hb))
      · exact (div_le_iff₀ den).2 ((div_le_div_iff₀ den scaleReal).1 (h a b ha hb))

private theorem error_check_iff {N scale : ℕ} (x : Affine) (positive : 0 < N)
    (scalePositive : 0 < scale) :
    (150 * (N : ℤ) * absNumerator (errorAffine x scale) ≤ 113 * 40000 * (scale : ℤ)) ↔
      ∀ a b : ℝ, |a| ≤ 1 / 20 → |b| ≤ 1 / 100 →
        |x.eval a b / scale - (1 / 100 - b / 80)| ≤ 113 / (150 * (N : ℝ)) := by
  have nReal : (0 : ℝ) < N := by exact_mod_cast positive
  have scaleReal : (0 : ℝ) < scale := by exact_mod_cast scalePositive
  have den : (0 : ℝ) < 150 * (N : ℝ) := by positivity
  have scale400 : (0 : ℝ) < 400 * (scale : ℝ) := by positivity
  have identity (a b : ℝ) : x.eval a b / scale - (1 / 100 - b / 80) =
      (errorAffine x scale).eval a b / (400 * (scale : ℝ)) := by
    simp only [Affine.eval, errorAffine, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
      Int.cast_natCast]
    field_simp [scaleReal.ne']
    ring
  let e := errorAffine x scale
  calc
    _ ↔ (150 : ℝ) * (N : ℝ) * (absNumerator e : ℝ) ≤ 113 * 40000 * (scale : ℝ) := by
      constructor <;> intro h <;> exact_mod_cast h
    _ ↔ |(e.constant : ℝ)| + boxRadius e.a e.b ≤
        113 * (400 * (scale : ℝ)) / (150 * (N : ℝ)) := by
      rw [cast_absNumerator, le_div_iff₀ den]
      constructor <;> intro h <;> nlinarith only [h]
    _ ↔ _ := by
      rw [← abs_affine_box_iff]
      constructor <;> intro h a b ha hb
      · rw [identity, abs_div, abs_of_pos scale400, div_le_div_iff₀ scale400 den]
        exact (le_div_iff₀ den).1 (h a b ha hb)
      · apply (le_div_iff₀ den).2
        have bound := h a b ha hb
        rw [identity, abs_div, abs_of_pos scale400, div_le_div_iff₀ scale400 den] at bound
        exact bound

private theorem checkEndpoint_iff {N lowerNumerator lowerDenominator scale : ℕ} (x : Affine)
    (positive : 0 < N) (denominatorPositive : 0 < lowerDenominator) (scalePositive : 0 < scale) :
    checkEndpoint N lowerNumerator lowerDenominator scale x = true ↔
      ∀ a b : ℝ, |a| ≤ 1 / 20 → |b| ≤ 1 / 100 →
        (lowerNumerator : ℝ) / lowerDenominator ≤ x.eval a b / scale ∧
        |x.eval a b / scale - (1 / 100 - b / 80)| ≤ 113 / (150 * (N : ℝ)) := by
  simp only [checkEndpoint, Bool.and_eq_true, decide_eq_true_eq,
    lower_check_iff x denominatorPositive scalePositive, error_check_iff x positive scalePositive]
  constructor
  · rintro ⟨lower, error⟩ a b ha hb
    exact ⟨lower a b ha hb, error a b ha hb⟩
  · intro checked
    exact ⟨fun a b ha hb => (checked a b ha hb).1, fun a b ha hb => (checked a b ha hb).2⟩

private theorem interpolate_bounds {start finish lower physical radius offset : ℝ}
    (startBounds : lower ≤ start ∧ |start - physical| ≤ radius)
    (finishBounds : lower ≤ finish ∧ |finish - physical| ≤ radius)
    (phase : offset ∈ Set.Icc 0 1) :
    lower ≤ (1 - offset) * start + offset * finish ∧
      |(1 - offset) * start + offset * finish - physical| ≤ radius := by
  have complement : 0 ≤ 1 - offset := sub_nonneg.mpr phase.2
  constructor
  · calc
      lower = (1 - offset) * lower + offset * lower := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left startBounds.1 complement)
        (mul_le_mul_of_nonneg_left finishBounds.1 phase.1)
  · have split : (1 - offset) * start + offset * finish - physical =
        (1 - offset) * (start - physical) + offset * (finish - physical) := by ring
    rw [split]
    calc
      _ ≤ |(1 - offset) * (start - physical)| + |offset * (finish - physical)| := abs_add_le _ _
      _ = (1 - offset) * |start - physical| + offset * |finish - physical| := by
        rw [abs_mul, abs_mul, abs_of_nonneg complement, abs_of_nonneg phase.1]
      _ ≤ (1 - offset) * radius + offset * radius :=
        add_le_add (mul_le_mul_of_nonneg_left startBounds.2 complement)
          (mul_le_mul_of_nonneg_left finishBounds.2 phase.1)
      _ = _ := by ring

/-- Acceptance requires valid denominators and both real bounds throughout the closed window. -/
theorem checkWindow_eq_true_iff {N lowerNumerator lowerDenominator : ℕ} {w : GapWindow} :
    checkWindow N lowerNumerator lowerDenominator w = true ↔
      (0 < N ∧ 0 < lowerDenominator) ∧
      ∀ a b offset : ℝ, |a| ≤ 1 / 20 → |b| ≤ 1 / 100 → offset ∈ Set.Icc 0 1 →
        (lowerNumerator : ℝ) / lowerDenominator ≤ w.value a b offset ∧
        |w.value a b offset - (1 / 100 - b / 80)| ≤ 113 / (150 * (N : ℝ)) := by
  by_cases valid : 0 < N ∧ 0 < lowerDenominator
  · rw [checkWindow, if_pos valid, Bool.and_eq_true,
      checkEndpoint_iff w.start valid.1 valid.2 w.scale_pos,
      checkEndpoint_iff w.finish valid.1 valid.2 w.scale_pos]
    simp only [valid, true_and]
    constructor
    · rintro ⟨start, finish⟩ a b offset ha hb phase
      have value : w.value a b offset =
          (1 - offset) * (w.start.eval a b / (w.scale : ℝ)) +
            offset * (w.finish.eval a b / (w.scale : ℝ)) := by
        unfold GapWindow.value
        ring
      rw [value]
      exact interpolate_bounds (start a b ha hb) (finish a b ha hb) phase
    · intro checked
      constructor <;> intro a b ha hb
      · simpa [GapWindow.value] using checked a b 0 ha hb (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
      · simpa [GapWindow.value] using checked a b 1 ha hb (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  · simp [checkWindow, valid]

theorem checkWindow_sound {N lowerNumerator lowerDenominator : ℕ} {w : GapWindow} {a b offset : ℝ}
    (checked : checkWindow N lowerNumerator lowerDenominator w = true)
    (aBound : |a| ≤ 1 / 20) (bBound : |b| ≤ 1 / 100) (phase : offset ∈ Set.Icc 0 1) :
    (lowerNumerator : ℝ) / lowerDenominator ≤ w.value a b offset ∧
      |w.value a b offset - (1 / 100 - b / 80)| ≤ 113 / (150 * (N : ℝ)) :=
  (checkWindow_eq_true_iff.mp checked).2 a b offset aBound bBound phase

namespace Controls

theorem zero_mesh_order_rejected :
    checkWindow 0 0 1 ⟨⟨1, 0, 0⟩, ⟨1, 0, 0⟩, 1, by decide⟩ = false := by
  decide +kernel

theorem zero_lower_denominator_rejected :
    checkWindow 1 0 0 ⟨⟨-1, 0, 0⟩, ⟨-1, 0, 0⟩, 100, by decide⟩ = false := by
  decide +kernel

end Controls

end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
