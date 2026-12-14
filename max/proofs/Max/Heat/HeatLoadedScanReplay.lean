import Max.Heat.HeatLoadedScanFixture
import Max.Heat.HeatFold

/-! Replay the measured zero potential on the loaded rescan fixture. -/

namespace Max.HeatLoadedScanReplay

open Aeneas Aeneas.Std Result WP Max.CompactBinary64
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open Max.HeatLoadedScanFixture
open scoped max.binary64

set_option autoImplicit false
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

def half : U64 := 0x3fe0000000000000#u64
def quarter : U64 := 0x3fd0000000000000#u64
def negativeHalf : U64 := 0xbfe0000000000000#u64
def threeHalves : U64 := 0x3ff8000000000000#u64
private def nineQuarters : U64 := 0x4002000000000000#u64
def gap : U64 := 0x4002000000000001#u64
def gapRootUpper : U64 := 0x3ff8000000000001#u64
def cross : U64 := 0x3fe8000000000001#u64
def portEnergy : U64 := 0x3ff0000000000001#u64
def portRootUpper : U64 := 0x3ff0000000000001#u64
def workProposal : U64 := 0x3ff8000000000003#u64

private def middle : U64 := 0x3af0000000000000#u64
private def small : U64 := 0x35f0000000000000#u64
private def negativeMiddle : U64 := 0xbaf0000000000000#u64
private def negativeSmall : U64 := 0xb5f0000000000000#u64
private def smallSquared : U64 := 0x2bf0000000000000#u64
private def doubleMiddleSquared : U64 := 0x3600000000000000#u64
private def doubleSmallSquared : U64 := 0x2c00000000000000#u64
abbrev negativeZero : U64 := 0x8000000000000000#u64

def zeroVector : Array U64 3#usize := Array.make 3#usize [0#u64, 0#u64, 0#u64]
def zeroCross : Array U64 3#usize := Array.make 3#usize [0#u64, negativeZero, 0#u64]
def zeroMotion : MaxHeatEnclosureSource.Motion := fun _ _ _ => (negativeZero, zeroCross)

def input : solve.PotentialInputs where
  electrode_potential := (Array.make 1#usize [half]).to_slice
  velocity := five zeroVector zeroVector zeroVector zeroVector zeroVector
  magnetic_induction := five zeroVector zeroVector zeroVector zeroVector zeroVector
  boundary_inflow := ports

def zeroPotential : Slice U64 := five 0#u64 0#u64 0#u64 0#u64 0#u64

def measuredResidual : Slice U64 := five threeHalves middle small negativeMiddle negativeSmall

def unitConductance : Slice U64 := five one one one one one

/-- Native rounded words at the operands visited by this fixture. The port
energy root rounds to one, and the cross product of the two outward root
endpoints lies just above its midpoint. -/
def float : MaxEnclosureArithmeticSource.FloatOps where
  mul := fun left right =>
    if left == one then right
    else if left == half && right == half then quarter
    else if left == middle && right == middle then small
    else if left == small && right == small then smallSquared
    else if left == threeHalves && right == threeHalves then nineQuarters
    else if left == half && right == gapRootUpper then cross
    else if left == gapRootUpper && right == portRootUpper then workProposal
    else 0#u64
  div := fun left right => if right == one then left else 0#u64
  sqrt := fun word =>
    if word == quarter then half
    else if word == gap then gapRootUpper
    else if word == portEnergy then one
    else 0#u64

private def point (word : U64) : sum.ExactSum := .Compact word 0#u64
private def pointBounds (word : U64) : Bounds := ⟨word, word⟩

private theorem add_zero {word : U64} (finite : FiniteWord word)
    (zero : word &&& 9223372036854775807#u64 = 0#u64)
    (state : sum.ExactSum) (position : Option Usize) :
    add_term mandatoryReserve state word position = ok (.Ok (), state) := by
  have roundtrip : MaxRescanSource.sum.ExactSum.ofAccumulator state.asAccumulator = state := by
    cases state <;> rfl
  cases position <;> simp [add_term, lift, sum.ExactSum.add_for_total,
    MaxRescanSource.sum.ExactSum.add_for_total, MaxAccumulatorSource.sum.ExactSum.add_for_total,
    MaxAccumulatorSource.sum.ExactSum.add_term, max.binary64.is_finite, finite, zero, roundtrip]

private theorem add_positive_zero (state : sum.ExactSum) (position : Option Usize) :
    add_term mandatoryReserve state 0#u64 position = ok (.Ok (), state) :=
  add_zero (by decide) rfl state position

private theorem add_negative_zero (state : sum.ExactSum) (position : Option Usize) :
    add_term mandatoryReserve state negativeZero position = ok (.Ok (), state) :=
  add_zero (by decide) rfl state position

theorem add_compact {high low word newHigh newLow : U64}
    (highFinite : FiniteWord high) (lowFinite : FiniteWord low) (valueFinite : FiniteWord word)
    (nonzero : word &&& 9223372036854775807#u64 ≠ 0#u64)
    (computed : Max.FastTwoSum.addCompact high low word = some (newHigh, newLow))
    (position : Option Usize) :
    add_term mandatoryReserve (.Compact high low) word position =
      ok (.Ok (), .Compact newHigh newLow) := by
  have update := Max.CompactUpdate.add_compact_execution high low word highFinite lowFinite valueFinite
  rw [computed] at update
  cases position <;> simp [add_term, lift, sum.ExactSum.add_for_total,
    MaxRescanSource.sum.ExactSum.add_for_total, MaxRescanSource.sum.ExactSum.asAccumulator,
    MaxAccumulatorSource.sum.ExactSum.add_for_total, MaxAccumulatorSource.sum.ExactSum.add_term,
    max.binary64.is_finite, valueFinite, nonzero, MaxAccumulatorSource.sum.add_compact,
    update, MaxRescanSource.sum.ExactSum.ofAccumulator]

private theorem add_single {word : U64} (finite : FiniteWord word)
    (nonzero : word &&& 9223372036854775807#u64 ≠ 0#u64)
    (computed : Max.FastTwoSum.addCompact 0#u64 0#u64 word = some (word, 0#u64))
    (position : Option Usize) :
    add_term mandatoryReserve (point 0#u64) word position = ok (.Ok (), point word) :=
  add_compact (by decide) (by decide) finite nonzero computed position

private theorem export_point (word : U64) (finite : FiniteWord word) :
    exact_sum_bounds (point word) = ok (some (pointBounds word)) := by
  have directed : MaxEnclosureArithmeticSource.heat.enclosure.directed_bounds word .eq =
      ok (some (pointBounds word)) := by
    simp [MaxEnclosureArithmeticSource.heat.enclosure.directed_bounds, max.binary64.is_finite,
      finite, pointBounds]
  have zero : magnitudeCode (0#u64 : U64) = 0 := rfl
  by_cases wordZero : magnitudeCode word = 0 <;>
    simp [exact_sum_bounds, point, MaxRescanSource.sum.ExactSum.asAccumulator,
      MaxEnclosureArithmeticSource.heat.enclosure.exact_sum_bounds,
      MaxEnclosureArithmeticSource.sum.ExactSum.words,
      MaxEnclosureArithmeticSource.sum.ExactSum.asExpansionInput,
      MaxAccumulatorSource.sum.ExactSum.total, MaxWordExpansionSource.sum.ExactSum.words,
      MaxWordExpansionSource.sum.ExactSum.word_expansion,
      MaxWordExpansionSource.sum.WordExpansion.iterator_next, Max.WordExpansion.compact_next,
      wordZero, zero, directed, core.option.Option.Insts.CoreOpsTry_traitTry.branch]

attribute [local simp] advance_zero advance_one advance_two advance_three advance_four
  add_positive_zero add_negative_zero

private theorem add_bounds_trace (words : Slice U64) (position : Option Usize) (bounds : Bounds)
    (ran : runFor (fun (state, index) => add_bounds_if_finite_loop.body mandatoryReserve
      words position state index) (words.length + 1) (point 0#u64, 0#usize) =
        some (.Ok (some bounds))) : add_bounds mandatoryReserve words position = ok (.Ok bounds) := by
  have summed : add_bounds_if_finite mandatoryReserve words position = ok (.Ok (some bounds)) := by
    simp only [add_bounds_if_finite, sum.ExactSum.Insts.CoreDefaultDefault.default,
      bind_tc_ok, add_bounds_if_finite_loop]
    exact runFor_sound ran
  simp [add_bounds, summed]

private theorem zero_voltage (position : Option Usize) :
    add_bounds mandatoryReserve (Array.make 3#usize [0#u64, negativeZero, negativeZero]).to_slice position =
      ok (.Ok (pointBounds 0#u64)) := by
  apply add_bounds_trace
  simp [runFor, add_bounds_if_finite_loop.body, UScalar.lt_equiv, Slice.index_usize, Array.make,
    export_point 0#u64 (by decide)]

private theorem anchor_voltage (position : Option Usize) :
    add_bounds mandatoryReserve (Array.make 3#usize [0#u64, negativeHalf, negativeZero]).to_slice position =
      ok (.Ok (pointBounds negativeHalf)) := by
  have start := add_single (word := negativeHalf) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) position
  apply add_bounds_trace
  simp [runFor, add_bounds_if_finite_loop.body, UScalar.lt_equiv, Slice.index_usize, Array.make,
    start, export_point negativeHalf (by decide +kernel)]

private theorem zero_face (position : Option Usize) :
    enclose_face_replay mandatoryReserve float 0#u64 0#u64 negativeZero one position =
      ok (.Ok ⟨pointBounds 0#u64, pointBounds 0#u64⟩) := by
  simp only [enclose_face_replay, lift, bind_tc_ok,
    show (0#u64 : U64) ^^^ 9223372036854775808#u64 = negativeZero from rfl, zero_voltage]
  rfl

private theorem anchor_face (position : Option Usize) :
    enclose_face_replay mandatoryReserve float 0#u64 half negativeZero one position =
      ok (.Ok ⟨pointBounds negativeHalf, pointBounds quarter⟩) := by
  simp only [enclose_face_replay, lift, bind_tc_ok,
    show half ^^^ 9223372036854775808#u64 = negativeHalf from rfl, anchor_voltage]
  rfl

private theorem leaf_difference (word : U64) (finite : FiniteWord word)
    (nonzero : word &&& 9223372036854775807#u64 ≠ 0#u64)
    (computed : Max.FastTwoSum.addCompact 0#u64 0#u64 word = some (word, 0#u64))
    (position : Option Usize) :
    add_bounds mandatoryReserve (Array.make 2#usize [word, negativeZero]).to_slice position =
      ok (.Ok (pointBounds word)) := by
  apply add_bounds_trace
  simp [runFor, add_bounds_if_finite_loop.body, UScalar.lt_equiv, Slice.index_usize, Array.make,
    add_single finite nonzero computed position, export_point word finite]

private theorem leaf_gap (word radius loss : U64) (finite : FiniteWord word)
    (nonzero : word &&& 9223372036854775807#u64 ≠ 0#u64)
    (computed : Max.FastTwoSum.addCompact 0#u64 0#u64 word = some (word, 0#u64))
    (absolute : Bounds.absolute (pointBounds word) = ok (pointBounds radius))
    (square : square_div_upper float radius one = ok (some loss)) (position : Option Usize) :
    enclose_face_gap mandatoryReserve float (pointBounds 0#u64) (point word) one position =
      ok (.Ok loss) := by
  simp only [pointBounds] at absolute
  simp [enclose_face_gap, export_point word finite, lift,
    show (0#u64 : U64) ^^^ 9223372036854775808#u64 = negativeZero from rfl,
    leaf_difference word finite nonzero computed position, pointBounds, absolute, square]

private theorem anchor_difference (position : Option Usize) :
    add_bounds mandatoryReserve (Array.make 2#usize [one, half]).to_slice position =
      ok (.Ok (pointBounds threeHalves)) := by
  have first := add_single (word := one) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) position
  have second := add_compact (high := one) (low := 0#u64) (word := half)
    (newHigh := threeHalves) (newLow := 0#u64) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) position
  apply add_bounds_trace
  simp [runFor, add_bounds_if_finite_loop.body, UScalar.lt_equiv, Slice.index_usize, Array.make,
    first, show point one = (.Compact one 0#u64 : sum.ExactSum) from rfl, second,
    show (.Compact threeHalves 0#u64 : sum.ExactSum) = point threeHalves from rfl,
    export_point threeHalves (by decide +kernel)]

private theorem anchor_gap (position : Option Usize) :
    enclose_face_gap mandatoryReserve float (pointBounds negativeHalf) (point one) one position =
      ok (.Ok nineQuarters) := by
  have abs : Bounds.absolute (pointBounds threeHalves) = ok (pointBounds threeHalves) := rfl
  have square : square_div_upper float threeHalves one = ok (some nineQuarters) := rfl
  simp only [pointBounds] at abs
  simp [enclose_face_gap, export_point one (by decide +kernel), lift,
    show negativeHalf ^^^ 9223372036854775808#u64 = half from rfl,
    anchor_difference position, pointBounds, abs, square]

private def leafEnergyUnits : Int := valueUnits doubleMiddleSquared + valueUnits doubleSmallSquared

open Max.Accumulator (Represents)
open Max.WideMagnitude (limbValue)
open Max.WideNearest (roundCode signedUnits overflowMidpoint)

private theorem promoted_energy (anchor : U64) (finite : FiniteWord anchor)
    (nonzero : magnitudeCode anchor ≠ 0)
    (needsWide : Max.FastTwoSum.addCompact doubleMiddleSquared doubleSmallSquared anchor = none) :
    ∃ wide : MaxAccumulatorSource.sum.Wide,
      add_term mandatoryReserve (.Compact doubleMiddleSquared doubleSmallSquared)
        anchor (some 4#usize) = ok (.Ok (), .Wide ⟨wide.words, wide.negative⟩) ∧
      Represents (leafEnergyUnits + valueUnits anchor) (.Wide wide) := by
  let state : MaxAccumulatorSource.sum.ExactSum := .Compact doubleMiddleSquared doubleSmallSquared
  have computed : Max.FastTwoSum.addCompact doubleMiddleSquared smallSquared smallSquared =
      some (doubleMiddleSquared, doubleSmallSquared) := by decide +kernel
  have stateRep : Represents leafEnergyUnits state := by
    have carried := Max.FastTwoSum.addCompact_spec (by decide +kernel) (by decide +kernel)
      (by decide +kernel) computed
    rw [show valueUnits doubleMiddleSquared + valueUnits smallSquared + valueUnits smallSquared =
      leafEnergyUnits by decide +kernel] at carried
    exact carried
  obtain ⟨status, next, ran, outcome⟩ :=
    Max.Accumulator.add_for_total_execution true state stateRep anchor 4#usize
  cases outcome with
  | nonfinite rejected => exact (rejected finite).elim
  | zero _ zero => exact (nonzero zero).elim
  | compact high low _ _ original _ _ returned _ =>
    injection original with sameHigh sameLow
    subst high
    subst low
    rw [needsWide] at returned
    cases returned
  | allocation _ _ _ _ _ refused _ => cases refused
  | promoted _ _ wide _ _ _ _ _ _ represented =>
    refine ⟨wide, ?_, represented⟩
    change MaxAccumulatorSource.sum.ExactSum.add_for_total true
      (.Compact doubleMiddleSquared doubleSmallSquared) anchor 4#usize = _ at ran
    simp [add_term, lift, sum.ExactSum.add_for_total, MaxRescanSource.sum.ExactSum.add_for_total,
      MaxRescanSource.sum.ExactSum.asAccumulator, mandatoryReserve, ran,
      MaxRescanSource.sum.ExactSum.ofAccumulator]
  | refusedPromotion _ _ _ _ _ _ _ physical _ => cases physical
  | wide _ _ original _ _ _ => simp [state] at original
  | limbOverflow _ _ original _ _ _ _ => simp [state] at original

private theorem wide_energy_total (wide : MaxAccumulatorSource.sum.Wide) {exactUnits : Int}
    {rounded : U64} (valid : Represents exactUnits (.Wide wide)) (positive : 0 < exactUnits)
    (nonnegative : isNegative rounded = false)
    (roundedCode : roundCode exactUnits.natAbs = some (magnitudeCode rounded)) :
    MaxAccumulatorSource.sum.ExactSum.total (.Wide wide) = ok (some rounded) := by
  let words := alloc.vec.Vec.deref wide.words
  have size : words.length = 34 := valid.1
  have exactValue : signedUnits (limbValue words.val) wide.negative = exactUnits := valid.2
  have sign : wide.negative = false := by
    cases test : wide.negative
    · rfl
    · simp only [test, signedUnits, if_true] at exactValue
      omega
  have magnitude : limbValue words.val = exactUnits.natAbs := by
    rw [sign] at exactValue
    simpa only [signedUnits, Bool.false_eq_true, if_false, Int.natAbs_natCast] using
      congrArg Int.natAbs exactValue
  obtain ⟨out, ran, decoded⟩ := spec_imp_exists (Max.WideRound.round_bits_execution words size wide.negative)
  change MaxWideRoundSource.sum.round_bits words wide.negative = _ at ran
  change MaxWideRoundSource.sum.round_bits words wide.negative = _
  cases out with
  | none => simp [Max.WideRound.RoundResult, magnitude, roundedCode] at decoded
  | some word =>
    change roundCode (limbValue words.val) = some (magnitudeCode word) ∧
      isNegative word = (wide.negative && decide (limbValue words.val ≠ 0)) at decoded
    have code : magnitudeCode word = magnitudeCode rounded := by
      rw [magnitude, roundedCode] at decoded
      exact (Option.some.inj decoded.1).symm
    have wordNonnegative : isNegative word = false := by simpa [sign] using decoded.2
    have wordFits : word.val < 2 ^ 63 := BitVec.toNat_lt_of_msb_false wordNonnegative
    have roundedFits : rounded.val < 2 ^ 63 := BitVec.toNat_lt_of_msb_false nonnegative
    have wordEq : word = rounded := by
      apply UScalar.eq_of_val_eq
      simpa only [magnitudeCode_eq, Nat.mod_eq_of_lt wordFits, Nat.mod_eq_of_lt roundedFits] using code
    simpa [wordEq] using ran

private theorem export_energy (wide : MaxAccumulatorSource.sum.Wide) {exactUnits : Int}
    {rounded : U64} (valid : Represents exactUnits (.Wide wide)) (roundedPositive : 0 < valueUnits rounded)
    (admitted : exactUnits.natAbs < overflowMidpoint) (above : valueUnits rounded < exactUnits)
    (roundedCode : roundCode exactUnits.natAbs = some (magnitudeCode rounded)) :
    exact_sum_bounds (.Wide ⟨wide.words, wide.negative⟩) =
      MaxEnclosureArithmeticSource.heat.enclosure.directed_bounds rounded .gt := by
  have total := wide_energy_total wide valid (roundedPositive.trans above)
    ((valueUnits_pos_iff rounded).mp roundedPositive).2 roundedCode
  have direction : compare (Max.EnclosureArithmetic.unitsValue exactUnits)
      (Max.RootOrder.wordValue rounded) = .gt := by
    apply compare_gt_iff_gt.mpr
    rw [← Max.EnclosureArithmetic.unitsValue_word]
    exact Max.EnclosureArithmetic.unitsValue_strictMono above
  change MaxEnclosureArithmeticSource.heat.enclosure.exact_sum_bounds (.Wide wide) = _
  rw [Max.EnclosureArithmetic.exact_sum_export valid admitted total, direction]

private theorem leaf_zero_gap_middle (position : Option Usize) :
    enclose_face_gap mandatoryReserve float (pointBounds 0#u64) (point middle) one position =
      ok (.Ok small) :=
  leaf_gap middle middle small (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl position

private theorem leaf_zero_gap_small (position : Option Usize) :
    enclose_face_gap mandatoryReserve float (pointBounds 0#u64) (point small) one position =
      ok (.Ok smallSquared) :=
  leaf_gap small small smallSquared (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl position

private theorem leaf_zero_gap_negative_middle (position : Option Usize) :
    enclose_face_gap mandatoryReserve float (pointBounds 0#u64) (point negativeMiddle) one position =
      ok (.Ok small) :=
  leaf_gap negativeMiddle middle small (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl rfl position

private theorem leaf_zero_gap_negative_small (position : Option Usize) :
    enclose_face_gap mandatoryReserve float (pointBounds 0#u64) (point negativeSmall) one position =
      ok (.Ok smallSquared) :=
  leaf_gap negativeSmall small smallSquared (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl rfl position

private def unitFace (tail head : circuit.Node) : circuit.Face :=
  ⟨tail, head, .X, one, one, one⟩

private theorem original_witness_rows : witnessRows =
    five (point middle) (point small) (point negativeMiddle) (point negativeSmall) (point one) := rfl

private theorem add_first_leaf_energy :
    add_term mandatoryReserve (.Compact 0#u64 0#u64) small (some 0#usize) =
      ok (.Ok (), .Compact small 0#u64) :=
  add_single (by decide +kernel) (by decide +kernel) (by decide +kernel) (some 0#usize)

private theorem add_second_leaf_energy :
    add_term mandatoryReserve (.Compact small 0#u64) smallSquared (some 1#usize) =
      ok (.Ok (), .Compact small smallSquared) :=
  add_compact (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (some 1#usize)

private theorem add_third_leaf_energy :
    add_term mandatoryReserve (.Compact small smallSquared) small (some 2#usize) =
      ok (.Ok (), .Compact doubleMiddleSquared smallSquared) :=
  add_compact (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (some 2#usize)

private theorem add_fourth_leaf_energy :
    add_term mandatoryReserve (.Compact doubleMiddleSquared smallSquared) smallSquared (some 3#usize) =
      ok (.Ok (), .Compact doubleMiddleSquared doubleSmallSquared) :=
  add_compact (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (some 3#usize)

attribute [local simp] add_first_leaf_energy add_second_leaf_energy
  add_third_leaf_energy add_fourth_leaf_energy

/-- The native replay consumes the same checked face rows. Its gap sum
promotes on the anchor, after the two scales of leaf gap contributions. -/
theorem replay_success :
    replay_totals mandatoryReserve float zeroMotion originalFaces unitConductance
      input zeroPotential witnessRows = ok (.Ok (⟨quarter, quarter⟩, gap)) := by
  obtain ⟨wide, promoted, wideRep⟩ := promoted_energy nineQuarters
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have final := export_energy (rounded := nineQuarters) wide wideRep
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show MaxEnclosureArithmeticSource.heat.enclosure.directed_bounds nineQuarters .gt =
    ok (some ⟨nineQuarters, gap⟩) from rfl] at final
  have heat := add_single (word := quarter) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (some 4#usize)
  have faces : originalFaces =
      five (unitFace (.Cell 1#usize) (.Cell 0#usize)) (unitFace (.Cell 2#usize) (.Cell 0#usize))
        (unitFace (.Cell 3#usize) (.Cell 0#usize)) (unitFace (.Cell 4#usize) (.Cell 0#usize))
        (unitFace (.Cell 0#usize) (.Electrode 0#usize)) := rfl
  simp only [point] at heat
  have leafMiddle := leaf_zero_gap_middle
  have leafSmall := leaf_zero_gap_small
  have leafNegativeMiddle := leaf_zero_gap_negative_middle
  have leafNegativeSmall := leaf_zero_gap_negative_small
  have anchor := anchor_gap
  have heatExport := export_point quarter (by decide +kernel)
  simp only [point, pointBounds] at leafMiddle leafSmall leafNegativeMiddle leafNegativeSmall anchor heatExport
  simp only [replay_totals, sum.ExactSum.Insts.CoreDefaultDefault.default, bind_tc_ok, replay_totals_loop]
  apply runFor_sound (fuel := 6)
  simp [runFor, replay_totals_loop.body, UScalar.lt_equiv, Slice.index_usize, faces, unitFace,
    unitConductance, input, Array.make, five, circuit.Face.motional_voltage_and_cross, zeroMotion,
    endpoint_potential, zeroPotential, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, original_witness_rows, zero_face, anchor_face, point, pointBounds,
    leafMiddle, leafSmall, leafNegativeMiddle, leafNegativeSmall, anchor, heat, promoted, final, heatExport]

/-- The actual port-only energy fold sees the same four leaf squares as
the replay gap, and adds the unit anchor current's square. -/
theorem flow_energy_success :
    flow_energy_upper mandatoryReserve float unitConductance witnessRows =
      ok (.Ok (some portEnergy)) := by
  obtain ⟨wide, promoted, wideRep⟩ := promoted_energy one
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have final := export_energy (rounded := one) wide wideRep
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show MaxEnclosureArithmeticSource.heat.enclosure.directed_bounds one .gt =
    ok (some ⟨one, portEnergy⟩) from rfl] at final
  have middleExport := export_point middle (by decide +kernel)
  have smallExport := export_point small (by decide +kernel)
  have negativeMiddleExport := export_point negativeMiddle (by decide +kernel)
  have negativeSmallExport := export_point negativeSmall (by decide +kernel)
  have anchorExport := export_point one (by decide +kernel)
  simp only [point, pointBounds] at middleExport smallExport negativeMiddleExport negativeSmallExport anchorExport
  have middleAbs : Bounds.absolute ⟨middle, middle⟩ = ok ⟨middle, middle⟩ := rfl
  have smallAbs : Bounds.absolute ⟨small, small⟩ = ok ⟨small, small⟩ := rfl
  have negativeMiddleAbs : Bounds.absolute ⟨negativeMiddle, negativeMiddle⟩ = ok ⟨middle, middle⟩ := rfl
  have negativeSmallAbs : Bounds.absolute ⟨negativeSmall, negativeSmall⟩ = ok ⟨small, small⟩ := rfl
  have anchorAbs : Bounds.absolute ⟨one, one⟩ = ok ⟨one, one⟩ := rfl
  have middleSquare : square_div_upper float middle one = ok (some small) := rfl
  have smallSquare : square_div_upper float small one = ok (some smallSquared) := rfl
  have anchorSquare : square_div_upper float one one = ok (some one) := rfl
  simp only [flow_energy_upper, sum.ExactSum.Insts.CoreDefaultDefault.default, bind_tc_ok, flow_energy_upper_loop]
  apply runFor_sound (fuel := 6)
  simp [runFor, flow_energy_upper_loop.body, UScalar.lt_equiv, Slice.index_usize,
    unitConductance, five, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, original_witness_rows, point, middleExport, smallExport,
    negativeMiddleExport, negativeSmallExport, anchorExport, middleAbs, smallAbs, negativeMiddleAbs,
    negativeSmallAbs, anchorAbs, middleSquare, smallSquare, anchorSquare, promoted, final]

end Max.HeatLoadedScanReplay
