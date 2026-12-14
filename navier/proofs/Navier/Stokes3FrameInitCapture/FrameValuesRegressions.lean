import Navier.Stokes3FrameInitCapture.FrameValues
import Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions

/-! Signed corners, exact caps, refusal order and heterogeneous conjugate rows. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.FrameValuesRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open PhaseNormalization (endpoint scale)
open FrameValuesArithmetic (valueCap productCap narrowEndpoint)

private def crossing : PhaseNormalization.Words := Array.make 2#usize [(-562949953421312)#i128, 844424930131968#i128]
private def halfCrossing : PhaseNormalization.Words := Array.make 2#usize [(-281474976710656)#i128, 140737488355328#i128]

theorem cross_zero_corners : ∃ out, row.kernel.product crossing halfCrossing = ok out ∧
    (endpoint out 0).val = -3 * scale^2 ∧ (endpoint out 1).val = 2 * scale^2 := by
  obtain ⟨out, called, low, high, _⟩ := FrameValuesArithmetic.product_returns crossing halfCrossing
    (by intro i; fin_cases i <;> norm_num [FrameValuesArithmetic.Absolute, crossing, endpoint, Array.make, valueCap])
    (by intro i; fin_cases i <;> norm_num [FrameValuesArithmetic.Absolute, halfCrossing, endpoint, Array.make, scale])
  exact ⟨out, called, by rw [low]; norm_num [FrameValuesArithmetic.lowerProduct, crossing, halfCrossing, endpoint, Array.make, scale],
    by rw [high]; norm_num [FrameValuesArithmetic.upperProduct, crossing, halfCrossing, endpoint, Array.make, scale]⟩

private def capWords : PhaseNormalization.Words := Array.make 2#usize [(-72057594037927936)#i128, 72057594037927936#i128]
private def fullPhase : PhaseNormalization.Words := Array.make 2#usize [(-281474976710656)#i128, 281474976710656#i128]

theorem exact_cap_pipeline : ∃ product rounded out,
    row.kernel.product capWords fullPhase = ok product ∧ row.kernel.rounded product = ok rounded ∧
    row.narrow rounded = ok (.Ok out) ∧ (endpoint product 0).val = -productCap ∧
    (endpoint product 1).val = productCap ∧ (narrowEndpoint out 0).val = -valueCap ∧
    (narrowEndpoint out 1).val = valueCap ∧ FrameValuesArithmetic.NarrowAbsolute out := by
  obtain ⟨p, pCall, low, high, bound⟩ := FrameValuesArithmetic.product_returns capWords fullPhase
    (by intro i; fin_cases i <;> norm_num [capWords, endpoint, Array.make, valueCap])
    (by intro i; fin_cases i <;> norm_num [fullPhase, endpoint, Array.make, scale])
  have pLow : (endpoint p 0).val = -productCap := by
    rw [low]; norm_num [FrameValuesArithmetic.lowerProduct, capWords, fullPhase, endpoint, Array.make, productCap]
  have pHigh : (endpoint p 1).val = productCap := by
    rw [high]; norm_num [FrameValuesArithmetic.upperProduct, capWords, fullPhase, endpoint, Array.make, productCap]
  obtain ⟨r, rCall, rLow, rHigh, rBound⟩ := FrameValuesArithmetic.rounded_returns p bound
  obtain ⟨out, nCall, nLow, nHigh, nBound⟩ := FrameValuesArithmetic.Internal.narrow_returns r rBound
  exact ⟨p, r, out, pCall, rCall, nCall, pLow, pHigh,
    by rw [nLow, rLow, pLow]; norm_num [productCap, scale, valueCap],
    by rw [nHigh, rHigh, pHigh]; norm_num [productCap, scale, valueCap], nBound⟩

theorem negative_fraction_rounding : ∃ out,
    row.kernel.rounded (Array.make 2#usize [(-1)#i128, (-1)#i128]) = ok out ∧
      (endpoint out 0).val = -1 ∧ (endpoint out 1).val = 0 := by
  obtain ⟨out, called, low, high, _⟩ := FrameValuesArithmetic.rounded_returns
    (Array.make 2#usize [(-1)#i128, (-1)#i128])
    (by intro i; fin_cases i <;> norm_num [endpoint, Array.make, productCap])
  exact ⟨out, called, by rw [low]; norm_num [endpoint, Array.make, scale],
    by rw [high]; norm_num [endpoint, Array.make, scale]⟩

theorem ceil_minimum_refuses : row.kernel.ceil_shift Aeneas.Std.core.num.I128.MIN = .fail .integerOverflow := by
  unfold row.kernel.ceil_shift
  change (do
    let negative ← IScalar.tryMk .I128 (-Aeneas.Std.core.num.I128.MIN.val)
    let floor ← negative >>> row.kernel.FRACTION
    -.floor) = .fail .integerOverflow
  have noCast : IScalar.tryMkOpt .I128 (-Aeneas.Std.core.num.I128.MIN.val) = none := by decide
  simp only [IScalar.tryMk, noCast, Result.ofOption, bind_tc_fail]

theorem narrow_lower_refuses_first (upper : I128) :
    row.narrow (Array.make 2#usize [9223372036854775808#i128, upper]) = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  have noCast : IScalar.tryMkOpt .I64 9223372036854775808 = none := by decide
  have castCall : I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from 9223372036854775808#i128 = ok (.Err ()) := by
    unfold I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
    rw [show (9223372036854775808#i128).val = 9223372036854775808 from rfl, noCast]
  have lowRead : Array.index_usize (Array.make 2#usize [9223372036854775808#i128, upper]) 0#usize = ok 9223372036854775808#i128 := by
    simpa [endpoint, Array.make] using FrameValuesArithmetic.Internal.read_zero (Array.make 2#usize [9223372036854775808#i128, upper])
  rw [row.narrow, lowRead, bind_tc_ok, castCall, bind_tc_ok]
  simp only [core.result.Result.map_err,
    row.narrow.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
  rfl

theorem reversed_words_still_narrow : ∃ out,
    row.narrow (Array.make 2#usize [1#i128, (-1)#i128]) = ok (.Ok out) ∧
      (narrowEndpoint out 0).val = 1 ∧ (narrowEndpoint out 1).val = -1 := by
  obtain ⟨out, called, low, high, _⟩ := FrameValuesArithmetic.Internal.narrow_returns
    (Array.make 2#usize [1#i128, (-1)#i128])
    (by intro i; fin_cases i <;> norm_num [endpoint, Array.make, valueCap])
  exact ⟨out, called, by simpa [endpoint, Array.make] using low, by simpa [endpoint, Array.make] using high⟩

private def reversed : cartesian.stokes3.certificate.dyadic.Enclosure :=
  ⟨⟨1#i128, 0#i32⟩, ⟨(-1)#i128, 0#i32⟩⟩

theorem reversed_amplitude_excluded (beta : ℝ) : ¬FixedEnclosure.rawContains reversed beta := by
  intro member
  norm_num [FixedEnclosure.rawContains, FixedEnclosure.dyadicValue, reversed] at member
  linarith

private def amplitudes : FrameValues.Amplitudes := Array.make 3#usize
  [⟨⟨1#i128, 0#i32⟩, ⟨1#i128, 0#i32⟩⟩,
   ⟨⟨(-1)#i128, 0#i32⟩, ⟨(-1)#i128, 0#i32⟩⟩,
   ⟨⟨2#i128, 0#i32⟩, ⟨2#i128, 0#i32⟩⟩]

private noncomputable def beta (i : Fin 3) : ℝ := if i.val = 0 then 1 else if i.val = 1 then -1 else 2

theorem heterogeneous_members : FrameValues.Members amplitudes beta := by
  intro i
  fin_cases i <;> norm_num [amplitudes, beta, Frequency.coordinate, Array.make,
    FixedEnclosure.rawContains, FixedEnclosure.dyadicValue]

private def quadrantWord (q : Fin 4) : U64 :=
  match q.val with
  | 0 => 0#u64
  | 1 => 4611686018427387904#u64
  | 2 => 9223372036854775808#u64
  | _ => 13835058055282163712#u64

/-- The source rows are conditional on the actual value call, not a synthetic trajectory. -/
theorem heterogeneous_quadrants (q : Fin 4) : ∃ phases,
    row.phase_of (quadrantWord q) = ok phases ∧
      ∀ v c, row.frame_values amplitudes (PhaseTurn.coordinateTwo phases 0) (PhaseTurn.coordinateTwo phases 1) = ok (.Ok (v,c)) →
        FrameValues.Observed v c beta ((q.val : ℝ)*Real.pi/2) := by
  obtain ⟨phases, called, bounds⟩ := PhaseTrig.phase_of_word_encloses (quadrantWord q)
  have angle : PhaseEvaluationContact.wordAngle (quadrantWord q) = (q.val : ℝ)*Real.pi/2 := by
    fin_cases q <;> norm_num [PhaseEvaluationContact.wordAngle, quadrantWord] <;> ring
  refine ⟨phases, called, ?_⟩
  intro v c valuesCall
  exact FrameValues.frame_values_successful amplitudes beta _ phases v c heterogeneous_members (angle ▸ bounds) valuesCall

theorem nonzero_conjugate (phases : PhaseTrig.Output) (v c : FrameValues.Values)
    (bounds : PhaseTrig.Bounds phases 0)
    (called : row.frame_values amplitudes (PhaseTurn.coordinateTwo phases 0) (PhaseTurn.coordinateTwo phases 1) = ok (.Ok (v,c))) :
    (FrameValues.entry (Frequency.coordinate v 0) 2).val < 0 ∧
      0 < (FrameValues.entry (Frequency.coordinate c 0) 3).val ∧
      (FrameValues.entry (Frequency.coordinate v 0) 2).val = -(FrameValues.entry (Frequency.coordinate c 0) 3).val := by
  have component := FrameValues.frame_values_successful amplitudes beta 0 phases v c heterogeneous_members bounds called 0
  have upper := component.2.2.2.1.2
  change (beta 0) * Real.cos 0 ≤ (FrameValues.entry (Frequency.coordinate c 0) 3).val / (scale : ℝ) at upper
  have positive : 0 < (scale : ℝ) := by norm_num [scale]
  have nonzero : 0 < (FrameValues.entry (Frequency.coordinate c 0) 3).val := by
    have scaled := (le_div_iff₀ positive).mp upper
    norm_num [beta] at scaled
    exact lt_of_lt_of_le (by norm_num [scale]) scaled
  exact ⟨by rw [component.2.2.2.2.2.2.1]; omega, nonzero, component.2.2.2.2.2.2.1⟩

private theorem complete_from_actual_fixed_calls (fixed : Fin 3 → PhaseNormalization.Words)
    (fixedCalls : ∀ i, row.fixed_enclosure (Frequency.coordinate amplitudes i) = ok (.Ok (fixed i)))
    (bound : ∀ i j, |(endpoint (fixed i) j).val| ≤ valueCap) :
    ∃ phases v c,
      row.phase_of 11529215046068469760#u64 = ok phases ∧
      row.frame_values amplitudes (PhaseTurn.coordinateTwo phases 0) (PhaseTurn.coordinateTwo phases 1) = ok (.Ok (v,c)) ∧
      FrameValues.Observed v c beta (5*Real.pi/4) ∧
      (FrameValues.entry (Frequency.coordinate v 0) 0).val < 0 ∧
      0 < (FrameValues.entry (Frequency.coordinate v 0) 3).val := by
  have caps : ∀ i, -valueCap ≤ (endpoint (fixed i) 0).val ∧ (endpoint (fixed i) 1).val ≤ valueCap :=
    fun i => ⟨(abs_le.mp (bound i 0)).1, (abs_le.mp (bound i 1)).2⟩
  obtain ⟨phases, phaseCall, phaseBounds⟩ := PhaseTrig.phase_of_word_encloses 11529215046068469760#u64
  have angle : PhaseEvaluationContact.wordAngle 11529215046068469760#u64 = 5*Real.pi/4 := by
    norm_num [PhaseEvaluationContact.wordAngle]
    ring
  obtain ⟨v, c, valuesCall, observed⟩ := FrameValues.returns_of_fixed_calls amplitudes beta (5*Real.pi/4)
    phases heterogeneous_members (angle ▸ phaseBounds) fixed fixedCalls caps
  have cosineNegative : Real.cos (5*Real.pi/4) < 0 := by
    rw [show 5*Real.pi/4 = Real.pi/4+Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_four]
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have sineNegative : Real.sin (5*Real.pi/4) < 0 := by
    rw [show 5*Real.pi/4 = Real.pi/4+Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_four]
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have positive : (0 : ℝ) < scale := by norm_num [scale]
  have realLow := (observed 0).1.1
  change (FrameValues.entry (Frequency.coordinate v 0) 0).val / (scale : ℝ) ≤ beta 0 * Real.sin (5*Real.pi/4) at realLow
  have realSign : (FrameValues.entry (Frequency.coordinate v 0) 0).val < 0 := by
    have scaled := (div_le_iff₀ positive).mp realLow
    have targetNegative : beta 0 * Real.sin (5*Real.pi/4) < 0 := by simpa [beta] using sineNegative
    exact_mod_cast lt_of_le_of_lt scaled (mul_neg_of_neg_of_pos targetNegative positive)
  have imaginaryHigh := (observed 0).2.1.2
  change -beta 0 * Real.cos (5*Real.pi/4) ≤ (FrameValues.entry (Frequency.coordinate v 0) 3).val / (scale : ℝ) at imaginaryHigh
  have imaginarySign : 0 < (FrameValues.entry (Frequency.coordinate v 0) 3).val := by
    have scaled := (le_div_iff₀ positive).mp imaginaryHigh
    have targetPositive : 0 < -beta 0 * Real.cos (5*Real.pi/4) := by simpa [beta] using neg_pos.mpr cosineNegative
    exact_mod_cast lt_of_lt_of_le (mul_pos targetPositive positive) scaled
  exact ⟨phases, v, c, phaseCall, valuesCall, observed, realSign, imaginarySign⟩

/-- Nonzero signed source rows from actual dyadic calls and the actual phase evaluator. -/
theorem constructive_heterogeneous : ∃ phases v c,
    row.phase_of 11529215046068469760#u64 = ok phases ∧
    row.frame_values amplitudes (PhaseTurn.coordinateTwo phases 0) (PhaseTurn.coordinateTwo phases 1) = ok (.Ok (v,c)) ∧
    FrameValues.Observed v c beta (5*Real.pi/4) ∧
    (FrameValues.entry (Frequency.coordinate v 0) 0).val < 0 ∧
    0 < (FrameValues.entry (Frequency.coordinate v 0) 3).val := by
  obtain ⟨one, oneCall, _, oneBound⟩ := FixedEnclosureRegressions.one_fixed_returns
  obtain ⟨negative, negativeCall, _, negativeBound⟩ := FixedEnclosureRegressions.negative_fixed_returns
  obtain ⟨two, twoCall, _, twoBound⟩ := FixedEnclosureRegressions.two_fixed_returns
  let fixed : Fin 3 → PhaseNormalization.Words := fun i => if i.val = 0 then one else if i.val = 1 then negative else two
  have fixedCalls : ∀ i, row.fixed_enclosure (Frequency.coordinate amplitudes i) = ok (.Ok (fixed i)) := by
    intro i
    fin_cases i
    · simpa [amplitudes, Frequency.coordinate, Array.make, fixed, FixedEnclosureRegressions.oneAmplitude] using oneCall
    · simpa [amplitudes, Frequency.coordinate, Array.make, fixed, FixedEnclosureRegressions.negativeAmplitude] using negativeCall
    · simpa [amplitudes, Frequency.coordinate, Array.make, fixed, FixedEnclosureRegressions.twoAmplitude] using twoCall
  have bound : ∀ i j, |(endpoint (fixed i) j).val| ≤ valueCap := by
    intro i j
    fin_cases i
    · simpa [fixed, valueCap] using oneBound j
    · simpa [fixed, valueCap] using negativeBound j
    · simpa [fixed, valueCap] using twoBound j
  exact complete_from_actual_fixed_calls fixed fixedCalls bound

end Navier.Stokes3FrameInitCapture.FrameValuesRegressions

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.cross_zero_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.cross_zero_corners

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.exact_cap_pipeline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.exact_cap_pipeline

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.negative_fraction_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.negative_fraction_rounding

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.ceil_minimum_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.ceil_minimum_refuses

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.narrow_lower_refuses_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.narrow_lower_refuses_first

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.reversed_words_still_narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.reversed_words_still_narrow

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.reversed_amplitude_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.reversed_amplitude_excluded

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.heterogeneous_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.heterogeneous_members

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.heterogeneous_quadrants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.heterogeneous_quadrants

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.nonzero_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.nonzero_conjugate

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValuesRegressions.constructive_heterogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValuesRegressions.constructive_heterogeneous
