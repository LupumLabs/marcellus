import Max.Heat.HeatLoadedScanFinish

/-! Tightened bounds for the reservation-success arm of the loaded fixture. -/

namespace Max.HeatLoadedScanTighten

open Aeneas Aeneas.Std Result Max.CompactBinary64
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open MaxEnclosureArithmeticSource (FloatOps)
open Max.HeatLoadedScanFixture (mandatoryReserve runFor runFor_sound advance_zero advance_one
  advance_two advance_three)
open Max.HeatLoadedScanFinish (add_compact_term quarter_sum reported_subtraction singleton_export zero_term)
open scoped max.binary64

set_option autoImplicit false
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

private abbrev quarter : U64 := 0x3fd0000000000000#u64
private abbrev one : U64 := 0x3ff0000000000000#u64
private abbrev portEnergy : U64 := 0x3ff0000000000001#u64
private abbrev gap : U64 := 0x4002000000000001#u64
private abbrev gapRootUpper : U64 := 0x3ff8000000000001#u64
private abbrev workUpper : U64 := 0x3ff8000000000003#u64
private abbrev cap : U64 := 0x3ff4000000000001#u64
private abbrev replay : Bounds := ⟨quarter, quarter⟩
private abbrev norm : Bounds := ⟨0#u64, 0x4010000000000001#u64⟩

def tightenedBounds : Bounds := ⟨0#u64, cap⟩

def tightenedCertificate : heat.HeatCertificate where
  replay_heat := ⟨quarter, quarter⟩
  steady_heat := ⟨0#u64, cap⟩
  reported_error := ⟨0xbff0000000000001#u64, quarter⟩
  reported_heat := quarter
  gap_upper := gap

private theorem port_root {float : FloatOps} (proposal : float.sqrt portEnergy = one) :
    sqrt_bounds float portEnergy = ok (some ⟨one, portEnergy⟩) := by
  have negativeZero : MaxProductOrderSource.heat.enclosure.product.brackets_square_root.NEGATIVE_ZERO_BITS =
      ok 0x8000000000000000#u64 := by
    unfold MaxProductOrderSource.heat.enclosure.product.brackets_square_root.NEGATIVE_ZERO_BITS
    rfl
  simp only [MaxEnclosureArithmeticSource.heat.enclosure.sqrt_bounds,
    MaxEnclosureArithmeticSource.heat.enclosure.product.brackets_square_root,
    MaxProductOrderSource.heat.enclosure.product.brackets_square_root, negativeZero,
    max.binary64.sqrt, proposal, bind_tc_ok]
  rfl

private theorem work_product {float : FloatOps}
    (proposal : float.mul gapRootUpper portEnergy = workUpper) :
    product_bounds float gapRootUpper portEnergy = ok (some ⟨0x3ff8000000000002#u64, workUpper⟩) := by
  simp only [MaxEnclosureArithmeticSource.heat.enclosure.product_bounds, max.binary64.mul, proposal, bind_tc_ok]
  rfl

private theorem port_cap :
    upper_sum mandatoryReserve (Array.make 2#usize [quarter, portEnergy]).to_slice = ok (.Ok cap) := by
  have summed := quarter_sum
    (show add_term mandatoryReserve (.Compact quarter 0#u64) portEnergy none =
      ok (.Ok (), .Compact cap 0#u64) from add_compact_term (by decide +kernel) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (singleton_export (by decide +kernel) (by decide +kernel))
  simp [upper_sum, summed]

private abbrev negativeGap : U64 := 0xc002000000000001#u64
private abbrev negativeWork : U64 := 0xbff8000000000003#u64
private abbrev lowerTotal : U64 := 0xc014000000000002#u64
private def signedTerms : Slice U64 := (Array.make 4#usize [quarter, negativeGap, negativeWork, negativeWork]).to_slice

private theorem lower_sum : add_bounds_if_finite mandatoryReserve signedTerms none =
    ok (.Ok (some ⟨lowerTotal, lowerTotal⟩)) := by
  have first := add_compact_term (high := 0#u64) (low := 0#u64) (word := quarter)
    (rounded := quarter) (residual := 0#u64) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have second := add_compact_term (high := quarter) (low := 0#u64) (word := negativeGap)
    (rounded := 0xc000000000000001#u64) (residual := 0#u64) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have third := add_compact_term (high := 0xc000000000000001#u64) (low := 0#u64) (word := negativeWork)
    (rounded := 0xc00c000000000002#u64) (residual := 0xbcb0000000000000#u64)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have fourth := add_compact_term (high := 0xc00c000000000002#u64) (low := 0xbcb0000000000000#u64)
    (word := negativeWork) (rounded := lowerTotal) (residual := 0#u64)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exported := singleton_export (word := lowerTotal) (by decide +kernel) (by decide +kernel)
  simp only [add_bounds_if_finite, MaxHeatEnclosureSource.sum.ExactSum.Insts.CoreDefaultDefault.default,
    bind_tc_ok, add_bounds_if_finite_loop]
  apply runFor_sound (fuel := 5)
  simp [runFor, add_bounds_if_finite_loop.body, UScalar.lt_equiv, Slice.index_usize, signedTerms,
    Array.make, advance_zero, advance_one, advance_two, advance_three,
    first, second, third, fourth, exported]

/-- The captured signed tightening uses the finite port cap for this fixture. -/
theorem tighten_success {float : FloatOps} (rootWord : float.sqrt portEnergy = one)
    (workWord : float.mul gapRootUpper portEnergy = workUpper) :
    tighten_port_heat mandatoryReserve float replay gap gapRootUpper norm (.Ok (some portEnergy)) =
      ok (.Ok tightenedBounds) := by
  have capMin : MaxHeatEnclosureSource.binary64.min norm.upper cap = ok cap := rfl
  have lowerMax : MaxHeatEnclosureSource.binary64.max 0#u64 lowerTotal = ok 0#u64 := rfl
  have gapIsLarger : MaxHeatEnclosureSource.binary64.less gap portEnergy = ok false := rfl
  have flipGap : gap ^^^ 9223372036854775808#u64 = negativeGap := rfl
  have flipWork : workUpper ^^^ 9223372036854775808#u64 = negativeWork := rfl
  have terms : (Array.make 4#usize [quarter, negativeGap, negativeWork, negativeWork]).to_slice = signedTerms := rfl
  simp [tighten_port_heat, port_root rootWord, port_cap, work_product workWord,
    lift, norm, flipGap, flipWork, terms, lower_sum, capMin, lowerMax, gapIsLarger, tightenedBounds]

/-- The second certificate carries its tighter interval and the associated
outward signed error. -/
theorem tightened_finish_success :
    finish_certificate mandatoryReserve replay tightenedBounds gap quarter = ok (.Ok tightenedCertificate) := by
  have second : add_term mandatoryReserve (.Compact quarter 0#u64) 0xbff4000000000001#u64 none =
      ok (.Ok (), .Compact 0xbff0000000000001#u64 0#u64) :=
    add_compact_term (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have lo := reported_subtraction second (singleton_export (by decide +kernel) (by decide +kernel))
  have hi := reported_subtraction zero_term (singleton_export (by decide +kernel) (by decide +kernel))
  have flipUpper : cap ^^^ 9223372036854775808#u64 = 0xbff4000000000001#u64 := rfl
  have flipLower : (0#u64 : U64) ^^^ 9223372036854775808#u64 = 0x8000000000000000#u64 := rfl
  simp [finish_certificate, lift, tightenedBounds, flipUpper, flipLower, lo, hi,
    Bounds.watts, tightenedCertificate]

theorem tightened_upper_lt :
    valueUnits tightenedCertificate.steady_heat.upper <
      valueUnits Max.HeatLoadedScanFinish.expectedCertificate.steady_heat.upper := by
  decide +kernel

end Max.HeatLoadedScanTighten

/-- info: 'Max.HeatLoadedScanTighten.tighten_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeatLoadedScanTighten.tighten_success

/-- info: 'Max.HeatLoadedScanTighten.tightened_finish_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeatLoadedScanTighten.tightened_finish_success
