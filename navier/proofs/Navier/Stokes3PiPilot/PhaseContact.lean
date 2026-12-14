import Navier.Stokes3PiPilot.Smoke
import Navier.Semantics.FreeSurfacePhaseEnclosure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Aeneas Aeneas.Std Result NavierStokes3PiPilot
open Navier.FreeSurface.PhaseSource (arrayWord array_read)
open NavierFreeSurfacePhaseSource.free_surface.phase renaming
  Q48Interval → QualifiedInterval, PhaseEnclosure → QualifiedEnclosure,
  TurnCoordinate → QualifiedCoordinate, modular_product → qualifiedProduct,
  reduced_phase → qualifiedReduced, octant_series → qualifiedSeries,
  normalize → qualifiedNormalize, interval → qualifiedInterval, evaluate → qualifiedEvaluate

namespace Navier.Stokes3PiPilot

set_option autoImplicit false

open cartesian.stokes3.certificate.observation.row
open Navier.FreeSurface Navier.Semantics

private def mode : Array Std.I32 2#usize :=
  Array.make 2#usize [1#i32, 0#i32]

private def pilotCoordinates (word : Std.U64) : Array free_surface.phase.TurnCoordinate 2#usize :=
  Array.make 2#usize [⟨word⟩, ⟨0#u64⟩]

private def qualifiedCoordinates (word : Std.U64) : Array QualifiedCoordinate 2#usize :=
  Array.make 2#usize [⟨word⟩, ⟨0#u64⟩]

private def pilotInterval (interval : QualifiedInterval) : free_surface.phase.Q48Interval :=
  ⟨interval.lower, interval.upper⟩

private def pilotEnclosure (pair : QualifiedEnclosure) : free_surface.phase.PhaseEnclosure :=
  ⟨pilotInterval pair.cosine, pilotInterval pair.sine⟩

private theorem product_transport (m : Std.I32) (w : Std.U64) :
    free_surface.phase.modular_product m w = qualifiedProduct m w := by
  simp only [free_surface.phase.modular_product, qualifiedProduct, free_surface.phase.PERIOD,
    NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD]

private theorem reduced_transport (word : Std.U64) :
    free_surface.phase.reduced_phase mode (pilotCoordinates word) =
      qualifiedReduced mode (qualifiedCoordinates word) := by
  simp only [free_surface.phase.reduced_phase, qualifiedReduced, array_read _ 0#usize (by decide),
    array_read _ 1#usize (by decide), bind_tc_ok, product_transport, free_surface.phase.PERIOD,
    NavierFreeSurfacePhaseSource.free_surface.phase.PERIOD]
  rfl

private theorem series_transport (angle square : Std.U128) :
    free_surface.phase.octant_series angle square = qualifiedSeries angle square := by
  simp only [free_surface.phase.octant_series, qualifiedSeries, free_surface.phase.next_term,
    NavierFreeSurfacePhaseSource.free_surface.phase.next_term, free_surface.phase.SCALE,
    NavierFreeSurfacePhaseSource.free_surface.phase.SCALE]

private theorem normalize_transport (value : Std.I64) :
    free_surface.phase.normalize value = qualifiedNormalize value := by
  simp only [free_surface.phase.normalize, qualifiedNormalize, free_surface.phase.SQRT_TWO_Q48,
    NavierFreeSurfacePhaseSource.free_surface.phase.SQRT_TWO_Q48, free_surface.phase.SCALE,
    NavierFreeSurfacePhaseSource.free_surface.phase.SCALE]

private theorem interval_transport (center : Std.I64) :
    free_surface.phase.interval center = (do
      let interval ← qualifiedInterval center
      ok (pilotInterval interval)) := by
  simp only [free_surface.phase.interval, qualifiedInterval, free_surface.phase.RADIUS,
    NavierFreeSurfacePhaseSource.free_surface.phase.RADIUS, bind_assoc_eq, bind_tc_ok, pilotInterval]

/-- Both translations execute the same phase arithmetic. The return conversion
copies the signed Q48 endpoints between the two generated structures. -/
theorem phase_evaluate_transport (word : Std.U64) :
    free_surface.phase.evaluate mode (pilotCoordinates word) = (do
      let phase ← qualifiedEvaluate mode (qualifiedCoordinates word)
      ok (pilotEnclosure phase)) := by
  simp only [free_surface.phase.evaluate, qualifiedEvaluate, reduced_transport, series_transport,
    normalize_transport, interval_transport, bind_assoc_eq, bind_tc_ok, pilotEnclosure,
    free_surface.phase.QUARTER, NavierFreeSurfacePhaseSource.free_surface.phase.QUARTER,
    free_surface.phase.EIGHTH, NavierFreeSurfacePhaseSource.free_surface.phase.EIGHTH,
    free_surface.phase.PI_Q48, NavierFreeSurfacePhaseSource.free_surface.phase.PI_Q48,
    free_surface.phase.HALF, NavierFreeSurfacePhaseSource.free_surface.phase.HALF,
    free_surface.phase.SCALE, NavierFreeSurfacePhaseSource.free_surface.phase.SCALE]
  apply (bind_eq_iff _ _ _).2
  intro phase _
  apply (bind_eq_iff _ _ _).2
  intro quadrant _
  apply (bind_eq_iff _ _ _).2
  intro within _
  apply (bind_eq_iff _ _ _).2
  rintro ⟨swapped, folded⟩ _
  simp only [uncurry_apply_pair, bind_assoc_eq, bind_tc_ok]

/-- info: 'Navier.Stokes3PiPilot.phase_evaluate_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase_evaluate_transport

noncomputable section

def wordAngle (word : Std.U64) : ℝ :=
  2 * Real.pi * ((word.val : ℝ) / 2^64)

def Contains (interval : free_surface.phase.Q48Interval) (value : ℝ) : Prop :=
  (interval.lower.val : ℝ) / 2^48 ≤ value ∧ value ≤ (interval.upper.val : ℝ) / 2^48

private theorem qualified_angle (word : Std.U64) :
    FreeSurfacePhaseEnclosure.inputAngle mode (qualifiedCoordinates word) = wordAngle word := by
  change FreeSurfacePhaseGeometry.dotAngle (1#i32).val (0#i32).val word.val (0#u64).val = _
  norm_num [FreeSurfacePhaseGeometry.dotAngle, PhaseModel.period, wordAngle, mul_div_assoc]

/-- The actual phase call consumes the transported, qualified Q48 intervals at
the emitted word. The subsequent row normalization calls are explicit. -/
theorem phase_of_qualified (word : Std.U64) :
    ∃ returned : free_surface.phase.PhaseEnclosure,
      phase_of word = (do
        let cosine ← normalized returned.cosine
        let sine ← normalized returned.sine
        ok (Array.make 2#usize [cosine, sine])) ∧
      Contains returned.cosine (Real.sqrt 2 * Real.cos (wordAngle word)) ∧
      Contains returned.sine (Real.sqrt 2 * Real.sin (wordAngle word)) := by
  obtain ⟨qualified, called, enclosure⟩ :=
    FreeSurfacePhaseEnclosure.evaluate_encloses mode (qualifiedCoordinates word)
  refine ⟨pilotEnclosure qualified, ?_, ?_, ?_⟩
  · simp only [phase_of, free_surface.phase.TurnCoordinate.from_word, bind_tc_ok]
    change (do
      let phase ← free_surface.phase.evaluate mode (pilotCoordinates word)
      let cosine ← normalized phase.cosine
      let sine ← normalized phase.sine
      ok (Array.make 2#usize [cosine, sine])) = _
    simp only [phase_evaluate_transport, called, bind_tc_ok]
  · simpa only [Contains, FreeSurfacePhaseEnclosure.Contains,
      show (PhaseModel.scale : ℝ) = 2^48 by norm_num [PhaseModel.scale], qualified_angle,
      pilotEnclosure, pilotInterval] using enclosure.cosine
  · simpa only [Contains, FreeSurfacePhaseEnclosure.Contains,
      show (PhaseModel.scale : ℝ) = 2^48 by norm_num [PhaseModel.scale], qualified_angle,
      pilotEnclosure, pilotInterval] using enclosure.sine

/-- info: 'Navier.Stokes3PiPilot.phase_of_qualified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase_of_qualified

private theorem q64_displacement (r d w : ℕ) (positive : 0 < d)
    (lower : w * d ≤ r * 2^64) (upper : r * 2^64 < (w + 1) * d) :
    0 ≤ (r : ℝ) / d - (w : ℝ) / 2^64 ∧
      (r : ℝ) / d - (w : ℝ) / 2^64 < 1 / 2^64 := by
  have dPositive : 0 < (d : ℝ) := by exact_mod_cast positive
  have scalePositive : (0 : ℝ) < 2^64 := by positivity
  have low : (w : ℝ) / 2^64 ≤ (r : ℝ) / d :=
    (div_le_div_iff₀ scalePositive dPositive).2 (by exact_mod_cast lower)
  have high : (r : ℝ) / d < ((w : ℝ) + 1) / 2^64 :=
    (div_lt_div_iff₀ dPositive scalePositive).2 (by exact_mod_cast upper)
  rw [add_div] at high
  exact ⟨sub_nonneg.mpr low, by linarith⟩

private theorem angle_mod (m d : ℕ) (positive : 0 < d) :
    2 * Real.pi * ((m : ℝ) / d) =
      2 * Real.pi * ((↑(m % d) : ℝ) / d) + (↑(m / d) : ℝ) * (2 * Real.pi) := by
  have dNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have decomposition : (m : ℝ) = (↑(m % d) : ℝ) + d * (↑(m / d) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div m d).symm
  have turn : (m : ℝ) / d = (↑(m % d) : ℝ) / d + (↑(m / d) : ℝ) := by
    apply (div_eq_iff dNonzero).2
    rw [add_mul, div_mul_cancel₀ _ dNonzero, mul_comm (↑(m / d) : ℝ) (d : ℝ)]
    exact decomposition
  rw [turn]
  ring

/-- The exact rational turn differs from its emitted Q64 floor by less than
one Q48 unit in either trigonometric component, after reducing full turns. -/
theorem sinc_phase_displacement (n : Std.I64) (span : cartesian.stokes3.stress.patch.TurnSpan3)
    (word : Std.U64) (positive : 0 < span.denominator.val) :
    let m := n.val.natAbs * span.numerator.val
    let d := 2 * span.denominator.val
    let exactAngle := 2 * Real.pi * ((m : ℝ) / d)
    word.val = (m % d) * 2^64 / d →
      |Real.cos exactAngle - Real.cos (wordAngle word)| < 1 / 2^48 ∧
      |Real.sin exactAngle - Real.sin (wordAngle word)| < 1 / 2^48 := by
  dsimp only
  intro floor
  let m := n.val.natAbs * span.numerator.val
  let d := 2 * span.denominator.val
  have dPositive : 0 < d := by dsimp [d]; omega
  have low : word.val * d ≤ (m % d) * 2^64 := by
    rw [floor]
    exact Nat.div_mul_le_self _ _
  have high : (m % d) * 2^64 < (word.val + 1) * d := by
    apply (Nat.div_lt_iff_lt_mul dPositive).mp
    rw [← floor]
    omega
  have ⟨deltaNonnegative, deltaSmall⟩ := q64_displacement _ _ _ dPositive low high
  let reducedAngle := 2 * Real.pi * ((↑(m % d) : ℝ) / d)
  have radians : |reducedAngle - wordAngle word| < (1 : ℝ) / 2^48 := by
    rw [show reducedAngle - wordAngle word =
      2 * Real.pi * ((↑(m % d) : ℝ) / d - (word.val : ℝ) / 2^64) by
        simp only [reducedAngle, wordAngle, mul_sub]]
    have positivePi : 0 < 2 * Real.pi := by positivity
    rw [abs_of_nonneg (mul_nonneg positivePi.le deltaNonnegative)]
    calc
      _ < (2 * Real.pi) * (1 / 2^64) := mul_lt_mul_of_pos_left deltaSmall positivePi
      _ < _ := by
        norm_num
        linarith [Real.pi_lt_four]
  rw [angle_mod m d dPositive]
  simpa only [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi] using
    ⟨(Real.abs_cos_sub_cos_le reducedAngle (wordAngle word)).trans_lt radians,
      (Real.abs_sin_sub_sin_le reducedAngle (wordAngle word)).trans_lt radians⟩

/-- info: 'Navier.Stokes3PiPilot.sinc_phase_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_phase_displacement

/-- The noninteger sinc branch receives the qualified phase intervals and
accounts for flooring its exact rational turn before normalization. -/
theorem sinc_fixed_qualified_phase (n : Std.I64)
    (span : cartesian.stokes3.stress.patch.TurnSpan3) (pi : Array Std.I128 2#usize)
    (nonzero : n ≠ 0#i64) (positive : 0 < span.denominator.val)
    (noninteger : (n.val.natAbs * span.numerator.val) % span.denominator.val ≠ 0) :
    let p := core.convert.num.FromU64U32.from span.numerator
    let q := core.convert.num.FromU64U32.from span.denominator
    let m := n.val.natAbs * span.numerator.val
    let d := 2 * span.denominator.val
    let exactAngle := 2 * Real.pi * ((m : ℝ) / d)
    ∃ (wideSize : Std.I128) (word : Std.U64) (phase : free_surface.phase.PhaseEnclosure),
      wideSize.val = (n.val.natAbs : ℤ) ∧ word.val = (m % d) * 2^64 / d ∧
      sinc_fixed n span pi = (do
        let cosine ← normalized phase.cosine
        let sine ← normalized phase.sine
        sinc_tail wideSize p q pi (Array.make 2#usize [cosine, sine])) ∧
      Contains phase.cosine (Real.sqrt 2 * Real.cos (wordAngle word)) ∧
      Contains phase.sine (Real.sqrt 2 * Real.sin (wordAngle word)) ∧
      |Real.cos exactAngle - Real.cos (wordAngle word)| < 1 / 2^48 ∧
      |Real.sin exactAngle - Real.sin (wordAngle word)| < 1 / 2^48 := by
  obtain ⟨wideSize, word, wideSizeValue, wordValue, emitted⟩ :=
    sinc_fixed_noninteger_word n span pi nonzero positive noninteger
  obtain ⟨phase, phaseCall, cosine, sine⟩ := phase_of_qualified word
  obtain ⟨cosineShift, sineShift⟩ := sinc_phase_displacement n span word positive wordValue
  refine ⟨wideSize, word, phase, wideSizeValue, wordValue, ?_, cosine, sine, cosineShift, sineShift⟩
  rw [emitted, phaseCall]
  simp only [bind_assoc_eq, bind_tc_ok]

/-- info: 'Navier.Stokes3PiPilot.sinc_fixed_qualified_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_fixed_qualified_phase

end

end Navier.Stokes3PiPilot
