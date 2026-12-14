import Navier.FreeSurfaceGeometrySource.Point
import Navier.FreeSurfaceGeometrySource.State

/-! The actual endpoint/midpoint zero and crossing tests establish existence.
A small residual or an enclosure merely containing zero is insufficient. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Existence

open free_surface.geometry Arithmetic SearchMeaning Flow

private theorem zero_flag {sample : Interval}
    (called : (if sample.lower = 0#i128 then ok (decide (sample.upper = 0#i128)) else ok false) =
      (ok true : Result Bool)) : sample.lower.val = 0 ∧ sample.upper.val = 0 := by
  by_cases lower : sample.lower = 0#i128
  · simp only [if_pos lower, Result.ok.injEq, decide_eq_true_eq] at called
    constructor <;> scalar_tac
  · simp [lower] at called

private theorem crossing_flag {first last : Interval}
    (called : (if first.lower > 0#i128 then
        if last.upper <= 0#i128 then ok true
        else if first.upper < 0#i128 then ok (decide (last.lower >= 0#i128)) else ok false
      else if first.upper < 0#i128 then ok (decide (last.lower >= 0#i128)) else ok false) =
      (ok true : Result Bool)) :
    (0 < first.lower.val ∧ last.upper.val ≤ 0) ∨ (first.upper.val < 0 ∧ 0 ≤ last.lower.val) := by
  by_cases firstPositive : first.lower > 0#i128
  · rw [if_pos firstPositive] at called
    by_cases lastNonpositive : last.upper <= 0#i128
    · exact Or.inl ⟨by scalar_tac, by scalar_tac⟩
    · rw [if_neg lastNonpositive] at called
      by_cases firstNegative : first.upper < 0#i128
      · simp only [if_pos firstNegative, Result.ok.injEq, decide_eq_true_eq] at called
        exact Or.inr ⟨by scalar_tac, by scalar_tac⟩
      · simp [firstNegative] at called
  · rw [if_neg firstPositive] at called
    by_cases firstNegative : first.upper < 0#i128
    · simp only [if_pos firstNegative, Result.ok.injEq, decide_eq_true_eq] at called
      exact Or.inr ⟨by scalar_tac, by scalar_tac⟩
    · simp [firstNegative] at called

private theorem joined_flag {first last middle crossed returned : Bool}
    (called : (if first then ok true else if last then ok true else if middle then ok true else ok crossed) =
      (ok returned : Result Bool)) (positive : returned = true) :
    first = true ∨ last = true ∨ middle = true ∨ crossed = true := by
  cases first <;> cases last <;> cases middle <;> cases crossed <;> simp_all

theorem flags_establish {query : Query} {interval first last middle : Interval} {parameter : I128} {returned : Bool}
    (ordered : interval.lower.val ≤ interval.upper.val)
    (between : interval.lower.val ≤ parameter.val ∧ parameter.val ≤ interval.upper.val)
    (firstInside : Contains first (Meaning.clearance query.graph query.words (real interval.lower)))
    (lastInside : Contains last (Meaning.clearance query.graph query.words (real interval.upper)))
    (middleInside : Contains middle (Meaning.clearance query.graph query.words (real parameter)))
    (called : (do
      let firstZero ← if first.lower = 0#i128 then ok (decide (first.upper = 0#i128)) else ok false
      let lastZero ← if last.lower = 0#i128 then ok (decide (last.upper = 0#i128)) else ok false
      let middleZero ← if middle.lower = 0#i128 then ok (decide (middle.upper = 0#i128)) else ok false
      let crossed ← if first.lower > 0#i128 then
        if last.upper <= 0#i128 then ok true
        else if first.upper < 0#i128 then ok (decide (last.lower >= 0#i128)) else ok false
        else if first.upper < 0#i128 then ok (decide (last.lower >= 0#i128)) else ok false
      if firstZero then ok true else if lastZero then ok true else if middleZero then ok true else ok crossed) =
      (ok returned : Result Bool)) :
    returned = true → Exists query interval := by
  obtain ⟨firstZero, firstCall, tail⟩ := bind_success called
  obtain ⟨lastZero, lastCall, tail⟩ := bind_success tail
  obtain ⟨middleZero, middleCall, tail⟩ := bind_success tail
  obtain ⟨crossed, crossedCall, tail⟩ := bind_success tail
  intro positive
  have realOrder : real interval.lower ≤ real interval.upper :=
    div_le_div_of_nonneg_right (by exact_mod_cast ordered) scale_pos.le
  have middleIn : In interval (real parameter) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast between.1) scale_pos.le,
      div_le_div_of_nonneg_right (by exact_mod_cast between.2) scale_pos.le⟩
  rcases joined_flag tail positive with firstTrue | lastTrue | middleTrue | crossedTrue
  · rw [firstTrue] at firstCall
    have zero := zero_flag firstCall
    exact Signs.exact_sample_exists ⟨le_refl _, realOrder⟩ firstInside zero.1 zero.2
  · rw [lastTrue] at lastCall
    have zero := zero_flag lastCall
    exact Signs.exact_sample_exists ⟨realOrder, le_refl _⟩ lastInside zero.1 zero.2
  · rw [middleTrue] at middleCall
    have zero := zero_flag middleCall
    exact Signs.exact_sample_exists middleIn middleInside zero.1 zero.2
  · rw [crossedTrue] at crossedCall
    exact Signs.crossing_exists ordered firstInside lastInside (crossing_flag crossedCall)

#print axioms flags_establish

end Navier.FreeSurfaceGeometrySource.Existence
