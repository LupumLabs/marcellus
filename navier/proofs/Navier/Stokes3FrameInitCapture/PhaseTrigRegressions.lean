import Navier.Stokes3FrameInitCapture.PhaseTrig

/-! Signed, clamp, octant and winding controls for the actual returned rows. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.PhaseTrigRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open PhaseNormalization (endpoint scale Contains Bounded)

private theorem floor_call (n d out : I128) (positive : 0 < d.val) (value : out.val = n.val / d.val) :
    row.kernel.floor_div n d = ok out := by
  obtain ⟨actual, called, meaning⟩ := PhaseNormalization.Internal.floor_returns n d positive
  have same : actual = out := IScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called

private theorem ceil_call (n d out : I128) (positive : 0 < d.val) (value : out.val = -(-n.val / d.val)) :
    row.kernel.ceil_div n d = ok out := by
  obtain ⟨actual, called, meaning⟩ := PhaseNormalization.Internal.ceil_returns n d positive
  have same : actual = out := IScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called

theorem signed_remainders :
    row.kernel.floor_div (-1)#i128 2#i128 = ok (-1)#i128 ∧
      row.kernel.ceil_div (-1)#i128 2#i128 = ok 0#i128 ∧
      row.kernel.floor_div 1#i128 2#i128 = ok 0#i128 ∧
      row.kernel.ceil_div 1#i128 2#i128 = ok 1#i128 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply floor_call <;> decide
  · apply ceil_call <;> decide
  · apply floor_call <;> decide
  · apply ceil_call <;> decide

theorem zero_words : ∃ out, row.normalized ⟨0#i64, 0#i64⟩ = ok out ∧
    (endpoint out 0).val = -1 ∧ (endpoint out 1).val = 1 := by
  obtain ⟨out, called, lower, upper⟩ := PhaseNormalization.normalized_returns ⟨0#i64, 0#i64⟩
  refine ⟨out, called, ?_, ?_⟩
  · rw [lower]; norm_num [PhaseNormalization.lowerValue, PhaseNormalization.directed,
      PhaseNormalization.denominator, PhaseNormalization.root, scale]
  · rw [upper]; norm_num [PhaseNormalization.upperValue, PhaseNormalization.directed,
      PhaseNormalization.denominator, PhaseNormalization.root, scale]

theorem closed_pad_both_sides : ∃ out, row.normalized ⟨0#i64, 0#i64⟩ = ok out ∧
    Contains out (-1 / (scale : ℝ)) ∧ Contains out (1 / (scale : ℝ)) ∧ Bounded out := by
  obtain ⟨out, called, lower, upper⟩ := zero_words
  have negative := PhaseNormalization.normalized_encloses_successful ⟨0#i64, 0#i64⟩ out 0
    (-1 / (scale : ℝ)) called (by norm_num) (by norm_num)
    (by norm_num [scale]) (by norm_num [scale])
  have positive := PhaseNormalization.normalized_encloses_successful ⟨0#i64, 0#i64⟩ out 0
    (1 / (scale : ℝ)) called (by norm_num) (by norm_num)
    (by norm_num [scale]) (by norm_num [scale])
  exact ⟨out, called, negative.1, positive.1, positive.2⟩

theorem positive_clamp : ∃ out, row.normalized ⟨398065729532860#i64, 398065729532861#i64⟩ = ok out ∧
    (endpoint out 0).val = scale - 2 ∧ (endpoint out 1).val = scale ∧ Contains out 1 := by
  obtain ⟨out, called, lower, upper⟩ := PhaseNormalization.normalized_returns
    ⟨398065729532860#i64, 398065729532861#i64⟩
  have low : (endpoint out 0).val = scale - 2 := by
    rw [lower]
    norm_num [PhaseNormalization.lowerValue, PhaseNormalization.directed,
      PhaseNormalization.denominator, PhaseNormalization.root, scale]
  have high : (endpoint out 1).val = scale := by
    rw [upper]
    norm_num [PhaseNormalization.upperValue, PhaseNormalization.directed,
      PhaseNormalization.denominator, PhaseNormalization.root, scale]
  refine ⟨out, called, low, high, ?_⟩
  simp only [Contains, low, high]
  norm_num [scale]

theorem negative_clamp : ∃ out, row.normalized ⟨(-398065729532861)#i64, (-398065729532860)#i64⟩ = ok out ∧
    (endpoint out 0).val = -scale ∧ (endpoint out 1).val = -scale + 2 ∧ Contains out (-1) := by
  obtain ⟨out, called, lower, upper⟩ := PhaseNormalization.normalized_returns
    ⟨(-398065729532861)#i64, (-398065729532860)#i64⟩
  have low : (endpoint out 0).val = -scale := by
    rw [lower]
    norm_num [PhaseNormalization.lowerValue, PhaseNormalization.directed,
      PhaseNormalization.denominator, PhaseNormalization.root, scale]
  have high : (endpoint out 1).val = -scale + 2 := by
    rw [upper]
    norm_num [PhaseNormalization.upperValue, PhaseNormalization.directed,
      PhaseNormalization.denominator, PhaseNormalization.root, scale]
  refine ⟨out, called, low, high, ?_⟩
  simp only [Contains, low, high]
  norm_num [scale]

theorem reversed_extremes_execute : ∃ out,
    row.normalized ⟨9223372036854775807#i64, (-9223372036854775808)#i64⟩ = ok out ∧
      scale < (endpoint out 0).val ∧ (endpoint out 1).val < -scale ∧ ¬ Bounded out := by
  obtain ⟨out, called, lower, upper⟩ := PhaseNormalization.normalized_returns
    ⟨9223372036854775807#i64, (-9223372036854775808)#i64⟩
  have low : scale < (endpoint out 0).val := by
    rw [lower]
    norm_num [PhaseNormalization.lowerValue, PhaseNormalization.directed,
      PhaseNormalization.denominator, PhaseNormalization.root, scale]
  have high : (endpoint out 1).val < -scale := by
    rw [upper]
    norm_num [PhaseNormalization.upperValue, PhaseNormalization.directed,
      PhaseNormalization.denominator, PhaseNormalization.root, scale]
  refine ⟨out, called, low, high, ?_⟩
  intro bounded
  have impossible := (abs_le.mp (bounded 0)).2
  omega

private def quadrantWord (q : Fin 4) : U64 :=
  match q.val with
  | 0 => 0#u64
  | 1 => 4611686018427387904#u64
  | 2 => 9223372036854775808#u64
  | _ => 13835058055282163712#u64

theorem all_quadrants (q : Fin 4) : ∃ out, row.phase_of (quadrantWord q) = ok out ∧
    PhaseTrig.Bounds out ((q.val : ℝ) * Real.pi / 2) := by
  obtain ⟨out, called, meaning⟩ := PhaseTrig.phase_of_word_encloses (quadrantWord q)
  have angle : PhaseEvaluationContact.wordAngle (quadrantWord q) = (q.val : ℝ) * Real.pi / 2 := by
    fin_cases q <;> norm_num [PhaseEvaluationContact.wordAngle, quadrantWord] <;> ring
  exact ⟨out, called, angle ▸ meaning⟩

private def octantWord (i : Fin 3) : U64 :=
  match i.val with
  | 0 => 2305843009213693951#u64
  | 1 => 2305843009213693952#u64
  | _ => 2305843009213693953#u64

theorem exact_and_adjacent_octant (i : Fin 3) : ∃ out, row.phase_of (octantWord i) = ok out ∧
    PhaseTrig.Bounds out (Real.pi / 4 + ((i.val : ℝ) - 1) * (2 * Real.pi / 2^64)) := by
  obtain ⟨out, called, meaning⟩ := PhaseTrig.phase_of_word_encloses (octantWord i)
  have angle : PhaseEvaluationContact.wordAngle (octantWord i) =
      Real.pi / 4 + ((i.val : ℝ) - 1) * (2 * Real.pi / 2^64) := by
    fin_cases i <;> norm_num [PhaseEvaluationContact.wordAngle, octantWord] <;> ring
  exact ⟨out, called, angle ▸ meaning⟩

theorem last_word_winding_wrap : ∃ out, row.phase_of 18446744073709551615#u64 = ok out ∧
    PhaseTrig.Bounds out (4 * Real.pi) ∧
      0 < 4 * Real.pi - 2 * Real.pi - PhaseEvaluationContact.wordAngle 18446744073709551615#u64 := by
  have close : PhaseTrig.WindingClose 18446744073709551615#u64 (4 * Real.pi) := by
    refine ⟨1, ?_, ?_⟩
    all_goals norm_num [PhaseEvaluationContact.wordAngle]
    all_goals nlinarith [Real.pi_pos]
  obtain ⟨out, called, meaning⟩ := PhaseTrig.phase_of_encloses _ _ close
  refine ⟨out, called, meaning, ?_⟩
  norm_num [PhaseEvaluationContact.wordAngle]
  nlinarith [Real.pi_pos]

end Navier.Stokes3FrameInitCapture.PhaseTrigRegressions

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.signed_remainders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.signed_remainders

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.zero_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.zero_words

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.closed_pad_both_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.closed_pad_both_sides

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.positive_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.positive_clamp

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.negative_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.negative_clamp

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.reversed_extremes_execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.reversed_extremes_execute

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.all_quadrants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.all_quadrants

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.exact_and_adjacent_octant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.exact_and_adjacent_octant

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.last_word_winding_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTrigRegressions.last_word_winding_wrap
