import Max.Heat.HeatFace
import Max.Heat.HeatLoadedScanFixture

/-! Concrete certificate assembly for the independent-rescan fixture. -/

namespace Max.HeatLoadedScanFinish

open Aeneas Aeneas.Std Result Max.CompactBinary64
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open Max.HeatLoadedScanFixture (mandatoryReserve runFor runFor_sound advance_zero advance_one)
open scoped max.binary64

set_option autoImplicit false
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

private abbrev quarter : U64 := 0x3fd0000000000000#u64
private abbrev negativeUpper : U64 := 0xc010000000000001#u64
private abbrev negativeZero : U64 := 0x8000000000000000#u64
private abbrev errorLower : U64 := 0xc00e000000000002#u64

def expectedCertificate : heat.HeatCertificate where
  replay_heat := ⟨quarter, quarter⟩
  steady_heat := ⟨0#u64, 0x4010000000000001#u64⟩
  reported_error := ⟨errorLower, quarter⟩
  reported_heat := quarter
  gap_upper := 0x4002000000000001#u64

theorem add_compact_term {high low word rounded residual : U64}
    (highFinite : FiniteWord high) (lowFinite : FiniteWord low) (wordFinite : FiniteWord word)
    (nonzero : word &&& 9223372036854775807#u64 ≠ 0#u64)
    (computed : Max.FastTwoSum.addCompact high low word = some (rounded, residual)) :
    add_term mandatoryReserve (.Compact high low) word none =
      ok (.Ok (), .Compact rounded residual) := by
  have update := Max.CompactUpdate.add_compact_execution high low word highFinite lowFinite wordFinite
  rw [computed] at update
  simp [add_term, lift, MaxHeatEnclosureSource.sum.ExactSum.add_for_total,
    MaxRescanSource.sum.ExactSum.add_for_total, MaxRescanSource.sum.ExactSum.asAccumulator,
    MaxAccumulatorSource.sum.ExactSum.add_for_total, MaxAccumulatorSource.sum.ExactSum.add_term,
    max.binary64.is_finite, wordFinite, nonzero, MaxAccumulatorSource.sum.add_compact,
    update, MaxRescanSource.sum.ExactSum.ofAccumulator]

private theorem first_term : add_term mandatoryReserve (.Compact 0#u64 0#u64) quarter none =
    ok (.Ok (), .Compact quarter 0#u64) := by
  exact add_compact_term (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem negative_term : add_term mandatoryReserve (.Compact quarter 0#u64) negativeUpper none =
    ok (.Ok (), .Compact errorLower 0#u64) := by
  exact add_compact_term (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem zero_term : add_term mandatoryReserve (.Compact quarter 0#u64) negativeZero none =
    ok (.Ok (), .Compact quarter 0#u64) := rfl

theorem singleton_export {word : U64} (finite : FiniteWord word) (nonzero : magnitudeCode word ≠ 0) :
    exact_sum_bounds (.Compact word 0#u64) = ok (some ⟨word, word⟩) := by
  have directed : MaxEnclosureArithmeticSource.heat.enclosure.directed_bounds word .eq =
      ok (some ⟨word, word⟩) := by
    simp [MaxEnclosureArithmeticSource.heat.enclosure.directed_bounds, max.binary64.is_finite, finite]
  simp [exact_sum_bounds, MaxRescanSource.sum.ExactSum.asAccumulator,
    MaxEnclosureArithmeticSource.heat.enclosure.exact_sum_bounds,
    MaxEnclosureArithmeticSource.sum.ExactSum.words,
    MaxEnclosureArithmeticSource.sum.ExactSum.asExpansionInput,
    MaxAccumulatorSource.sum.ExactSum.total,
    MaxWordExpansionSource.sum.ExactSum.words, MaxWordExpansionSource.sum.ExactSum.word_expansion,
    MaxWordExpansionSource.sum.WordExpansion.iterator_next, Max.WordExpansion.compact_next,
    nonzero, show magnitudeCode (0#u64 : U64) = 0 from rfl, directed,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]

theorem quarter_sum {word rounded : U64}
    (second : add_term mandatoryReserve (.Compact quarter 0#u64) word none =
      ok (.Ok (), .Compact rounded 0#u64))
    (exported : exact_sum_bounds (.Compact rounded 0#u64) = ok (some ⟨rounded, rounded⟩)) :
    add_bounds_if_finite mandatoryReserve (Array.make 2#usize [quarter, word]).to_slice none =
      ok (.Ok (some ⟨rounded, rounded⟩)) := by
  simp only [add_bounds_if_finite, MaxHeatEnclosureSource.sum.ExactSum.Insts.CoreDefaultDefault.default,
    bind_tc_ok, add_bounds_if_finite_loop]
  apply runFor_sound (fuel := 3)
  simp [runFor, add_bounds_if_finite_loop.body, UScalar.lt_equiv, Slice.index_usize,
    Array.make, advance_zero, advance_one, first_term, second, exported]

theorem reported_subtraction {word rounded : U64}
    (second : add_term mandatoryReserve (.Compact quarter 0#u64) word none =
      ok (.Ok (), .Compact rounded 0#u64))
    (exported : exact_sum_bounds (.Compact rounded 0#u64) = ok (some ⟨rounded, rounded⟩)) :
    add_bounds mandatoryReserve (Array.make 2#usize [quarter, word]).to_slice none =
      ok (.Ok ⟨rounded, rounded⟩) := by
  simp [add_bounds, quarter_sum second exported]

/-- The captured formatter returns the replay and norm intervals and the signed
interval about the measured quarter-watt heat on this loaded fixture. -/
theorem finish_success :
    finish_certificate mandatoryReserve ⟨quarter, quarter⟩ ⟨0#u64, 0x4010000000000001#u64⟩
      0x4002000000000001#u64 quarter = ok (.Ok expectedCertificate) := by
  have lower := reported_subtraction negative_term (singleton_export (by decide +kernel) (by decide +kernel))
  have upper := reported_subtraction zero_term (singleton_export (by decide +kernel) (by decide +kernel))
  have flipUpper : (0x4010000000000001#u64 : U64) ^^^ 9223372036854775808#u64 = negativeUpper := rfl
  have flipLower : (0#u64 : U64) ^^^ 9223372036854775808#u64 = negativeZero := rfl
  simp [finish_certificate, lift, flipUpper, flipLower, lower, upper, Bounds.watts, expectedCertificate]

end Max.HeatLoadedScanFinish

/-- info: 'Max.HeatLoadedScanFinish.finish_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeatLoadedScanFinish.finish_success
