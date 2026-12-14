import Navier.FreeSurface.PhaseSeries

/-! All-input execution of the actual bounded phase entry point. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfacePhaseSource

namespace Navier.FreeSurface.PhaseSource

open PhaseModel

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private theorem result_if {α : Type} (condition : Prop) [Decidable condition] (first second : α) :
    (if condition then (ok first : Result α) else ok second) = ok (if condition then first else second) := by
  split <;> rfl

@[simp] theorem quarter_value : free_surface.phase.QUARTER.val = quarter := by
  norm_num [free_surface.phase.QUARTER, quarter]

@[simp] theorem eighth_value : free_surface.phase.EIGHTH.val = eighth := by
  norm_num [free_surface.phase.EIGHTH, eighth]

@[simp] theorem half_value : free_surface.phase.HALF.val = half := by
  norm_num [free_surface.phase.HALF, half]

@[simp] theorem pi_value : free_surface.phase.PI_Q48.val = piWord := by
  norm_num [free_surface.phase.PI_Q48, piWord]

theorem folding_total (phase within : Std.U128) (withinValue : within.val = phase.val % quarter) :
    ∃ swapped foldedWord,
      (if within > free_surface.phase.EIGHTH then do
        let foldedWord ← free_surface.phase.QUARTER - within
        ok (true, foldedWord)
      else ok (false, within)) = ok (swapped, foldedWord) ∧
      swapped = decide (eighth < phase.val % quarter) ∧ foldedWord.val = folded phase.val := by
  have withinBound : within.val < quarter := by
    rw [withinValue]
    exact Nat.mod_lt _ (by norm_num [quarter])
  by_cases swapped : within > free_surface.phase.EIGHTH
  · have positive : eighth < phase.val % quarter := by
      have : eighth < within.val := by have value := eighth_value; scalar_tac
      rwa [withinValue] at this
    obtain ⟨word, subtracted, wordValue, _⟩ := spec_imp_exists
      (Std.U128.sub_spec (x := free_surface.phase.QUARTER) (y := within) (by
        rw [quarter_value]
        omega))
    refine ⟨true, word, ?_, by simp [positive], ?_⟩
    · simp only [if_pos swapped, subtracted, bind_tc_ok]
    · rw [wordValue, quarter_value, withinValue]
      simp only [folded, if_pos positive]
  · have negative : ¬eighth < phase.val % quarter := by
      have : ¬eighth < within.val := by have value := eighth_value; scalar_tac
      rwa [withinValue] at this
    exact ⟨false, within, by simp only [if_neg swapped], by simp [negative],
      by simpa only [folded, if_neg negative] using withinValue⟩

def rotated (quadrant : ℕ) (cosine sine : ℤ) : ℤ × ℤ :=
  if quadrant = 0 then (cosine, sine)
  else if quadrant = 1 then (-sine, cosine)
  else if quadrant = 2 then (-cosine, -sine)
  else (sine, -cosine)

def rotationCall (quadrant : Std.U128) (cosine sine : Std.I64) : Result (Array Std.I64 2#usize) :=
  if quadrant = 0#u128 then ok (Array.make 2#usize [cosine, sine])
  else if quadrant = 1#u128 then do
    let negated ← -. sine
    ok (Array.make 2#usize [negated, cosine])
  else if quadrant = 2#u128 then do
    let negatedCosine ← -. cosine
    let negatedSine ← -. sine
    ok (Array.make 2#usize [negatedCosine, negatedSine])
  else do
    let negated ← -. cosine
    ok (Array.make 2#usize [sine, negated])

theorem rotation_total (quadrant : Std.U128) (cosine sine : Std.I64)
    (cosineLower : -(rootWord : ℤ) ≤ cosine.val) (cosineUpper : cosine.val ≤ rootWord)
    (sineLower : -(rootWord : ℤ) ≤ sine.val) (sineUpper : sine.val ≤ rootWord) :
    ∃ pair, rotationCall quadrant cosine sine = ok pair ∧
      (arrayWord pair 0).val = (rotated quadrant.val cosine.val sine.val).1 ∧
      (arrayWord pair 1).val = (rotated quadrant.val cosine.val sine.val).2 ∧
      -(rootWord : ℤ) ≤ (arrayWord pair 0).val ∧ (arrayWord pair 0).val ≤ rootWord ∧
      -(rootWord : ℤ) ≤ (arrayWord pair 1).val ∧ (arrayWord pair 1).val ≤ rootWord := by
  by_cases first : quadrant = 0#u128
  · have index : quadrant.val = 0 := by scalar_tac
    exact ⟨Array.make 2#usize [cosine, sine], by simp [rotationCall, first],
      by simp [rotated, index, arrayWord, Array.make],
      by simp [rotated, index, arrayWord, Array.make],
      cosineLower, cosineUpper, sineLower, sineUpper⟩
  · have firstIndex : quadrant.val ≠ 0 := by scalar_tac
    by_cases second : quadrant = 1#u128
    · have index : quadrant.val = 1 := by scalar_tac
      obtain ⟨negative, negated, meaning, lower, upper⟩ := negate_total sine sineLower sineUpper
      exact ⟨Array.make 2#usize [negative, cosine],
        by simp [rotationCall, second, negated, bind_tc_ok],
        by simp [rotated, index, arrayWord, Array.make, meaning],
        by simp [rotated, index, arrayWord, Array.make],
        lower, upper, cosineLower, cosineUpper⟩
    · have secondIndex : quadrant.val ≠ 1 := by scalar_tac
      by_cases third : quadrant = 2#u128
      · have index : quadrant.val = 2 := by scalar_tac
        obtain ⟨negativeCosine, cosineNegated, cosineMeaning, cosineLo, cosineHi⟩ :=
          negate_total cosine cosineLower cosineUpper
        obtain ⟨negativeSine, sineNegated, sineMeaning, sineLo, sineHi⟩ :=
          negate_total sine sineLower sineUpper
        exact ⟨Array.make 2#usize [negativeCosine, negativeSine],
          by simp [rotationCall, third, cosineNegated, sineNegated, bind_tc_ok],
          by simp [rotated, index, arrayWord, Array.make, cosineMeaning],
          by simp [rotated, index, arrayWord, Array.make, sineMeaning],
          cosineLo, cosineHi, sineLo, sineHi⟩
      · have thirdIndex : quadrant.val ≠ 2 := by scalar_tac
        obtain ⟨negative, negated, meaning, lower, upper⟩ := negate_total cosine cosineLower cosineUpper
        exact ⟨Array.make 2#usize [sine, negative],
          by simp [rotationCall, first, second, third, negated, bind_tc_ok],
          by simp [rotated, firstIndex, secondIndex, thirdIndex, arrayWord, Array.make],
          by simp [rotated, firstIndex, secondIndex, thirdIndex, arrayWord, Array.make, meaning],
          sineLower, sineUpper, lower, upper⟩

def representedPhase (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize) : ℕ :=
  reducedPhase (arrayWord mode 0).val (arrayWord mode 1).val
    (arrayWord coordinates 0).word.val (arrayWord coordinates 1).word.val

def Endpoints (returned : Enclosure) (phase : ℕ) : Prop :=
  returned.cosine.lower.val = (centers phase).1 - 64 ∧
  returned.cosine.upper.val = (centers phase).1 + 64 ∧
  returned.sine.lower.val = (centers phase).2 - 64 ∧
  returned.sine.upper.val = (centers phase).2 + 64

theorem evaluate_total (mode : Array Std.I32 2#usize) (coordinates : Array Coordinate 2#usize) :
    ∃ returned, free_surface.phase.evaluate mode coordinates = ok returned ∧
      Endpoints returned (representedPhase mode coordinates) := by
  obtain ⟨phase, phaseCall, phaseValue, phaseBound⟩ := reduced_phase_total mode coordinates
  obtain ⟨quadrant, quadrantCall, quadrantValue⟩ := spec_imp_exists
    (Std.U128.div_spec phase (y := free_surface.phase.QUARTER) (by
      norm_num [free_surface.phase.QUARTER]))
  obtain ⟨within, withinCall, withinValue⟩ := spec_imp_exists
    (Std.U128.rem_spec phase (y := free_surface.phase.QUARTER) (by
      norm_num [free_surface.phase.QUARTER]))
  rw [quarter_value] at quadrantValue withinValue
  obtain ⟨swapped, foldedWord, foldingCall, swappedValue, foldedValue⟩ :=
    folding_total phase within withinValue
  have foldedBound : foldedWord.val ≤ eighth := by rw [foldedValue]; exact folded_bound _
  have productBound := Nat.mul_le_mul_left piWord foldedBound
  obtain ⟨product, multiplied, productValue⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := free_surface.phase.PI_Q48) (y := foldedWord) (by
      rw [pi_value, Std.U128.max_eq]
      norm_num [piWord, eighth] at productBound ⊢
      omega))
  obtain ⟨angleWord, angleCall, angleValue⟩ := spec_imp_exists
    (Std.U128.div_spec product (y := free_surface.phase.HALF) (by
      norm_num [free_surface.phase.HALF]))
  have angleMeaning : angleWord.val = angle phase.val := by
    rw [angleValue, productValue, pi_value, half_value, foldedValue]
    rfl
  have angleBound : angleWord.val ≤ scale := by rw [angleMeaning]; exact (angle_bound _).le
  have angleProductBound := Nat.mul_le_mul angleBound angleBound
  obtain ⟨angleProduct, squared, angleProductValue⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := angleWord) (y := angleWord) (by
      norm_num [scale] at angleProductBound
      scalar_tac))
  obtain ⟨squareWord, squareCall, squareValue⟩ := spec_imp_exists
    (Std.U128.div_spec angleProduct (y := free_surface.phase.SCALE) (by
      norm_num [free_surface.phase.SCALE]))
  have squareMeaning : squareWord.val = square phase.val := by
    rw [squareValue, angleProductValue, angleMeaning, scale_value]
    rfl
  have squareBound : squareWord.val ≤ scale := by rw [squareMeaning]; exact (square_bound _).le
  obtain ⟨seriesPair, seriesCall, cosineSeries, sineSeries, cosineLo, cosineHi, sineLo, sineHi⟩ :=
    octant_series_total angleWord squareWord angleBound squareBound
  obtain ⟨first, firstCall, firstValue, firstLo, firstHi⟩ :=
    normalize_total (arrayWord seriesPair 0) cosineLo cosineHi
  obtain ⟨second, secondCall, secondValue, secondLo, secondHi⟩ :=
    normalize_total (arrayWord seriesPair 1) sineLo sineHi
  rw [cosineSeries, squareMeaning] at firstValue
  rw [sineSeries, angleMeaning, squareMeaning] at secondValue
  let cosine := if swapped then second else first
  let sine := if swapped then first else second
  have rootLower : -(rootWord : ℤ) ≤ 0 := by norm_num [rootWord]
  have cosineLower : -(rootWord : ℤ) ≤ cosine.val := by
    dsimp only [cosine]
    split
    · exact rootLower.trans secondLo
    · exact rootLower.trans firstLo
  have cosineUpper : cosine.val ≤ rootWord := by
    dsimp only [cosine]
    split
    · exact secondHi
    · exact firstHi
  have sineLower : -(rootWord : ℤ) ≤ sine.val := by
    dsimp only [sine]
    split
    · exact rootLower.trans firstLo
    · exact rootLower.trans secondLo
  have sineUpper : sine.val ≤ rootWord := by
    dsimp only [sine]
    split
    · exact firstHi
    · exact secondHi
  obtain ⟨pair, rotatedCall, cosineValue, sineValue, pairCosineLo, pairCosineHi, pairSineLo, pairSineHi⟩ :=
    rotation_total quadrant cosine sine cosineLower cosineUpper sineLower sineUpper
  have cosineSwap : cosine.val = if swapped then second.val else first.val := by
    dsimp only [cosine]
    split <;> rfl
  have sineSwap : sine.val = if swapped then first.val else second.val := by
    dsimp only [sine]
    split <;> rfl
  have centersMeaning : rotated quadrant.val cosine.val sine.val = centers phase.val := by
    rw [cosineSwap, sineSwap, firstValue, secondValue, quadrantValue, swappedValue]
    simp only [decide_eq_true_eq, rotated, centers]
  have cosineMeaning : (arrayWord pair 0).val = (centers phase.val).1 := by
    rw [cosineValue, centersMeaning]
  have sineMeaning : (arrayWord pair 1).val = (centers phase.val).2 := by
    rw [sineValue, centersMeaning]
  obtain ⟨cosineInterval, cosineCall, cosineLowerValue, cosineUpperValue⟩ :=
    interval_total (arrayWord pair 0) pairCosineLo pairCosineHi
  obtain ⟨sineInterval, sineCall, sineLowerValue, sineUpperValue⟩ :=
    interval_total (arrayWord pair 1) pairSineLo pairSineHi
  refine ⟨⟨cosineInterval, sineInterval⟩, ?_, ?_⟩
  · simp only [free_surface.phase.evaluate, phaseCall, bind_tc_ok, quadrantCall, withinCall]
    rw [foldingCall]
    simp only [bind_tc_ok, uncurry_apply_pair]
    rw [multiplied]
    simp only [bind_tc_ok, angleCall, squared, squareCall, seriesCall,
      array_read seriesPair 0#usize (by decide), array_read seriesPair 1#usize (by decide)]
    simp only [result_if, bind_tc_ok]
    change (do
      let first ← free_surface.phase.normalize (arrayWord seriesPair 0)
      let second ← free_surface.phase.normalize (arrayWord seriesPair 1)
      let pair ← rotationCall quadrant (if swapped then second else first) (if swapped then first else second)
      let cosine ← Array.index_usize pair 0#usize
      let cosineInterval ← free_surface.phase.interval cosine
      let sine ← Array.index_usize pair 1#usize
      let sineInterval ← free_surface.phase.interval sine
      ok (free_surface.phase.PhaseEnclosure.mk cosineInterval sineInterval)) = ok ⟨cosineInterval, sineInterval⟩
    rw [firstCall]
    simp only [bind_tc_ok]
    rw [secondCall]
    simp only [bind_tc_ok]
    change (do
      let pair ← rotationCall quadrant cosine sine
      let cosine ← Array.index_usize pair 0#usize
      let cosineInterval ← free_surface.phase.interval cosine
      let sine ← Array.index_usize pair 1#usize
      let sineInterval ← free_surface.phase.interval sine
      ok (free_surface.phase.PhaseEnclosure.mk cosineInterval sineInterval)) = ok ⟨cosineInterval, sineInterval⟩
    rw [rotatedCall]
    simp only [bind_tc_ok, array_read pair 0#usize (by decide), array_read pair 1#usize (by decide)]
    change (do
      let cosineInterval ← free_surface.phase.interval (arrayWord pair 0)
      let sineInterval ← free_surface.phase.interval (arrayWord pair 1)
      ok (free_surface.phase.PhaseEnclosure.mk cosineInterval sineInterval)) = ok ⟨cosineInterval, sineInterval⟩
    simp only [cosineCall, sineCall, bind_tc_ok]
  · have represented : phase.val = representedPhase mode coordinates := phaseValue
    simp only [Endpoints]
    rw [← represented, cosineLowerValue, cosineUpperValue, sineLowerValue, sineUpperValue,
      cosineMeaning, sineMeaning]
    exact ⟨rfl, rfl, rfl, rfl⟩

end Navier.FreeSurface.PhaseSource
