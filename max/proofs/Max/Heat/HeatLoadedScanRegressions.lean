import Max.Heat.HeatLoadedScanFixture
import Max.Heat.HeatLoadedScanReplay
import Max.Heat.HeatLoadedScanFinish
import Max.Heat.HeatLoadedScanTighten
import Max.Heat.HeatWitness
import Max.Heat.HeatPortBounds

/-! The same loaded circuit and candidate reach both captured certificate
outcomes when the optional rescan's reservation changes. -/

namespace Max.HeatLoadedScanRegressions

open Aeneas Aeneas.Std Result Max.CompactBinary64
open MaxHeatWitnessSource
open Max.HeatLoadedScanFixture
open Max.HeatLoadedScanReplay
open Max.HeatLoadedScanFinish (expectedCertificate finish_success)
open Max.HeatLoadedScanTighten (tightenedBounds tightenedCertificate tighten_success tightened_finish_success)
open Max.HeatWitness.WitnessOps (checkedWire)
open Max.HeatWireKernel (closureInstance port_only_forwarded)
open Max.HeatPortBounds
open MaxHeatWireSource.heat.enclosure.enclose_with_ports.closure.Insts
open scoped max.binary64

set_option autoImplicit false
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual bind_tc_ok

private def fixtureCircuit : circuit.Circuit where
  volumes := alloc.slice.Slice.into_vec (five one one one one one)
  electrodes := 1#usize
  faces := alloc.slice.Slice.into_vec originalFaces
  conductance := alloc.slice.Slice.into_vec unitConductance

private def zeroFace : state.FaceState := ⟨0#u64, 0#u64, zeroCross, 0#u64, 0#u64, 0#u64⟩
private def anchorFace : state.FaceState :=
  ⟨negativeHalf, negativeHalf, Array.make 3#usize [negativeZero, 0#u64, negativeZero],
    quarter, quarter, 0#u64⟩

private def currents : state.CurrentState where
  circuit := fixtureCircuit
  faces := alloc.slice.Slice.into_vec (five zeroFace zeroFace zeroFace zeroFace anchorFace)
  rates := alloc.slice.Slice.into_vec (five half 0#u64 0#u64 0#u64 0#u64)
  rate_rounded_toward_zero := alloc.slice.Slice.into_vec (five false false false false false)
  density_rates := alloc.slice.Slice.into_vec (five half 0#u64 0#u64 0#u64 0#u64)
  supply := alloc.slice.Slice.into_vec (Array.make 1#usize [half]).to_slice
  power := ⟨quarter, quarter, 0#u64, 0#u64⟩

/-- The all-zero trial meets a two-ampere tolerance on this anchored star. -/
private def solution : MaxHeatWireSource.solve.PotentialSolution where
  potential := alloc.slice.Slice.into_vec zeroPotential
  gauge_cells := alloc.vec.Vec.new Usize
  residual := alloc.slice.Slice.into_vec measuredResidual
  iterations := 0#usize
  accounting := ⟨currents, 0#u64, quarter, 0#u64, 0#u64⟩

private def portForest : heat.forest.PortForest where
  currents := currents
  ports := ports
  forest := {
    parent := alloc.slice.Slice.into_vec (five (.Face 4#usize) (.Face 0#usize) (.Face 1#usize)
      (.Face 2#usize) (.Face 3#usize))
    order := alloc.slice.Slice.into_vec (five 0#usize 1#usize 2#usize 3#usize 4#usize)
    floating_start := 5#usize
  }

private def offered : Sums := alloc.slice.Slice.into_vec witnessRows
private def scratch : Sums := alloc.slice.Slice.into_vec scratchRows

private def ops (optionalAllocation : Usize → Bool) : WitnessOps where
  wire := {
    replayAllocation := mandatoryReserve
    normAllocation := mandatoryReserve
    tightenAllocation := mandatoryReserve
    portAllocation := mandatoryReserve
    returnAllocation := mandatoryReserve
    scanAllocation := mandatoryReserve
    portOnlyScanAllocation := optionalAllocation
    float := float
    motion := zeroMotion
    seeded := fun _ => fail .panic
    portOnly := fun _ => fail .panic
  }
  incidences := fun _ => ok (.Err .Allocation)
  forest := fun _ _ => ok (.Err .Allocation)
  candidate := fun _ _ _ _ => ok (.Ok (offered, scratch))

private noncomputable def wireFor (optionalAllocation : Usize → Bool) :=
  checkedWire (ops optionalAllocation)

private noncomputable def wire := wireFor optionalReserve
private noncomputable def wireWithOptionalReserve := wireFor mandatoryReserve

private theorem seeded_accepts (optionalAllocation : Usize → Bool) :
    (wireFor optionalAllocation).seeded portForest = ok (.Ok ⟨fixtureCircuit, some ports, offered⟩) := by
  obtain ⟨after, scanned⟩ := mandatory_rescan_succeeds
  simp [wireFor, checkedWire, ops, heat.forest.PortForest.seeded_witness, heat.forest.build_witness,
    state.CurrentState.impl.circuit, MaxHeatWireSource.circuit.Circuit.impl.faces,
    MaxHeatWireSource.heat.forest.accept_witness, MaxHeatWireSource.heat.forest.check_witness,
    lift, alloc.vec.Vec.deref_mut]
  erw [scanned]
  rfl

private theorem optional_producer_accepts :
    wireWithOptionalReserve.portOnly portForest = ok (.Ok ⟨fixtureCircuit, some ports, offered⟩) := by
  obtain ⟨after, scanned⟩ := mandatory_rescan_succeeds
  simp [wireWithOptionalReserve, wireFor, checkedWire, ops, WitnessOps.forPortOnly,
    heat.forest.PortForest.port_only, heat.forest.build_witness, state.CurrentState.impl.circuit,
    MaxHeatWireSource.circuit.Circuit.impl.faces, MaxHeatWireSource.heat.forest.accept_witness,
    MaxHeatWireSource.heat.forest.check_witness, lift, alloc.vec.Vec.deref_mut]
  erw [scanned]
  rfl

private theorem optional_producer_refuses :
    wire.portOnly portForest = ok (.Err .Allocation) := by
  simp [wire, wireFor, checkedWire, ops, WitnessOps.forPortOnly, heat.forest.PortForest.port_only,
    heat.forest.build_witness, state.CurrentState.impl.circuit,
    MaxHeatWireSource.circuit.Circuit.impl.faces, MaxHeatWireSource.heat.forest.accept_witness,
    MaxHeatWireSource.heat.forest.check_witness, lift, alloc.vec.Vec.deref_mut]
  erw [optional_rescan_refuses]
  rfl

private theorem optional_callback_refuses :
    (closureInstance wire).call_once portForest () = ok (.Err .Allocation) := by
  rw [port_only_forwarded, optional_producer_refuses]
  rfl

open MaxHeatEnclosureSource.heat.enclosure

private theorem optional_callback_succeeds :
    (closureInstance wireWithOptionalReserve).call_once portForest () = ok (.Ok (some portEnergy)) := by
  rw [port_only_forwarded, optional_producer_accepts, bind_tc_ok]
  exact flow_energy_success

private def replay : MaxHeatEnclosureSource.heat.enclosure.Bounds := ⟨quarter, quarter⟩
private def norm : MaxHeatEnclosureSource.heat.enclosure.Bounds := ⟨0#u64, 0x4010000000000001#u64⟩
private def normTerms : Slice U64 := (Array.make 4#usize [quarter, gap, cross, cross]).to_slice

open MaxProductOrderSource.heat.enclosure.product (brackets_square_root)

private theorem negative_zero :
    brackets_square_root.NEGATIVE_ZERO_BITS = ok 0x8000000000000000#u64 := by
  unfold brackets_square_root.NEGATIVE_ZERO_BITS
  rfl

private theorem replay_root : sqrt_bounds float quarter = ok (some ⟨half, half⟩) := by
  simp only [MaxEnclosureArithmeticSource.heat.enclosure.sqrt_bounds,
    MaxEnclosureArithmeticSource.heat.enclosure.product.brackets_square_root,
    brackets_square_root, negative_zero]
  rfl

private theorem gap_root :
    sqrt_bounds float gap = ok (some ⟨0x3ff8000000000000#u64, gapRootUpper⟩) := by
  simp only [MaxEnclosureArithmeticSource.heat.enclosure.sqrt_bounds,
    MaxEnclosureArithmeticSource.heat.enclosure.product.brackets_square_root,
    brackets_square_root, negative_zero]
  rfl

private theorem cross_run : product_bounds float half gapRootUpper = ok (some ⟨cross, cross⟩) := by rfl

private theorem norm_add {high low word newHigh newLow : U64}
    (highFinite : FiniteWord high) (lowFinite : FiniteWord low) (valueFinite : FiniteWord word)
    (nonzero : word &&& 9223372036854775807#u64 ≠ 0#u64)
    (computed : Max.FastTwoSum.addCompact high low word = some (newHigh, newLow)) :
    add_term mandatoryReserve (.Compact high low) word none =
      ok (.Ok (), .Compact newHigh newLow) :=
  add_compact highFinite lowFinite valueFinite nonzero computed none

private def firstSum : U64 := 0x4004000000000001#u64
private def secondSum : U64 := 0x400a000000000001#u64
private def secondLow : U64 := 0x3ca0000000000000#u64
private def finalLow : U64 := 0xbcb0000000000000#u64

private theorem norm_sum_bounds :
    exact_sum_bounds (.Compact norm.upper finalLow) =
      ok (some ⟨0x4010000000000000#u64, norm.upper⟩) := by
  have highNonzero : magnitudeCode norm.upper ≠ 0 := by decide +kernel
  have lowNonzero : magnitudeCode finalLow ≠ 0 := by decide +kernel
  have negative : max.binary64.is_sign_negative finalLow = ok true := rfl
  have directed : MaxEnclosureArithmeticSource.heat.enclosure.directed_bounds norm.upper .lt =
      ok (some ⟨0x4010000000000000#u64, norm.upper⟩) := rfl
  simp [exact_sum_bounds, MaxRescanSource.sum.ExactSum.asAccumulator,
    MaxEnclosureArithmeticSource.heat.enclosure.exact_sum_bounds,
    MaxEnclosureArithmeticSource.sum.ExactSum.words,
    MaxEnclosureArithmeticSource.sum.ExactSum.asExpansionInput,
    MaxAccumulatorSource.sum.ExactSum.total,
    MaxWordExpansionSource.sum.ExactSum.words, MaxWordExpansionSource.sum.ExactSum.word_expansion,
    MaxWordExpansionSource.sum.WordExpansion.iterator_next, Max.WordExpansion.compact_next,
    highNonzero, lowNonzero, show magnitudeCode (0#u64 : U64) = 0 from rfl, negative, directed,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]

private theorem sum_run : upper_sum mandatoryReserve normTerms = ok (.Ok norm.upper) := by
  have summed : add_bounds_if_finite mandatoryReserve normTerms none =
      ok (.Ok (some ⟨0x4010000000000000#u64, norm.upper⟩)) := by
    have first := norm_add (high := 0#u64) (low := 0#u64) (word := quarter)
      (newHigh := quarter) (newLow := 0#u64) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have second := norm_add (high := quarter) (low := 0#u64) (word := gap)
      (newHigh := firstSum) (newLow := 0#u64) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have third := norm_add (high := firstSum) (low := 0#u64) (word := cross)
      (newHigh := secondSum) (newLow := secondLow) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have fourth := norm_add (high := secondSum) (low := secondLow) (word := cross)
      (newHigh := norm.upper) (newLow := finalLow) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [add_bounds_if_finite, MaxHeatEnclosureSource.sum.ExactSum.Insts.CoreDefaultDefault.default,
      bind_tc_ok, add_bounds_if_finite_loop]
    apply runFor_sound (fuel := 5)
    simp [runFor, add_bounds_if_finite_loop.body, UScalar.lt_equiv, Slice.index_usize, normTerms,
      Array.make, advance_zero, advance_one, advance_two, advance_three,
      first, second, third, fourth, norm_sum_bounds]
  simp [upper_sum, summed]

private theorem norm_run :
    enclose_norm_heat mandatoryReserve float replay gap gapRootUpper = ok (.Ok norm) := by
  have not_above : MaxHeatEnclosureSource.binary64.less gap quarter = ok false := rfl
  have terms : (Array.make 4#usize [quarter, gap, cross, cross]).to_slice = normTerms := rfl
  simp [enclose_norm_heat, replay, replay_root, MaxHeatEnclosureSource.core.option.Option.ok_or,
    cross_run, lift, terms, sum_run, not_above, norm]

private theorem norm_fallback :
    enclose_port_heat mandatoryReserve mandatoryReserve float (closureInstance wire) replay gap
      portForest = ok (.Ok norm) := by
  rw [enclose_port_heat_execution]
  have nonzero : valueUnits gap ≠ 0 := by decide +kernel
  have finite : FiniteWord norm.upper := by decide +kernel
  have ordered : ¬ valueUnits norm.upper < valueUnits norm.lower := by decide +kernel
  have callback := optional_callback_refuses
  change CoreOpsFunctionFnOnceTupleResultOptionU64HeatCertificateError.call_once wire portForest () =
      ok (.Err .Allocation) at callback
  simp [enclosePortSteps, nonzero, gap_root, norm_run, callback,
    tighten_port_heat, selectPortBounds, verifyPortBounds, recoverablePortError, finite, ordered]

private theorem norm_tightens :
    enclose_port_heat mandatoryReserve mandatoryReserve float (closureInstance wireWithOptionalReserve)
      replay gap portForest = ok (.Ok tightenedBounds) := by
  rw [enclose_port_heat_execution]
  have nonzero : valueUnits gap ≠ 0 := by decide +kernel
  have finite : FiniteWord tightenedBounds.upper := by decide +kernel
  have ordered : ¬ valueUnits tightenedBounds.upper < valueUnits tightenedBounds.lower := by decide +kernel
  have callback := optional_callback_succeeds
  change CoreOpsFunctionFnOnceTupleResultOptionU64HeatCertificateError.call_once wireWithOptionalReserve
      portForest () = ok (.Ok (some portEnergy)) at callback
  have tightened : tighten_port_heat mandatoryReserve float replay gap gapRootUpper norm
      (.Ok (some portEnergy)) = ok (.Ok tightenedBounds) := tighten_success rfl rfl
  simp [enclosePortSteps, nonzero, gap_root, norm_run, callback, tightened, selectPortBounds,
    verifyPortBounds, finite, ordered]

private theorem wrapper_result (optionalAllocation : Usize → Bool) {bounds : Bounds}
    {certificate : MaxHeatWireSource.heat.HeatCertificate}
    (computed : enclose_port_heat mandatoryReserve mandatoryReserve float
      (closureInstance (wireFor optionalAllocation)) replay gap portForest = ok (.Ok bounds))
    (finished : finish_certificate mandatoryReserve replay bounds gap quarter = ok (.Ok certificate)) :
    MaxHeatWireSource.heat.enclosure.enclose_with_ports (wireFor optionalAllocation) input solution
      portForest = ok (.Ok certificate) := by
  let selected := wireFor optionalAllocation
  have replayed : MaxHeatWireSource.heat.enclosure.enclose_replay selected input solution
      ⟨fixtureCircuit, some ports, offered⟩ = ok (.Ok (replay, gap)) := by
    rw [Max.HeatWireKernel.replay_forwarded]
    exact replay_success
  have enclosed : enclose_port_heat selected.normAllocation selected.tightenAllocation selected.float
      (closureInstance selected) replay gap portForest = ok (.Ok bounds) := computed
  have assembled : finish_certificate selected.returnAllocation replay bounds gap
      (Max.HeatWireKernel.reported solution) = ok (.Ok certificate) := finished
  have seeded : selected.seeded portForest = ok (.Ok ⟨fixtureCircuit, some ports, offered⟩) :=
    seeded_accepts optionalAllocation
  change MaxHeatWireSource.heat.enclosure.enclose_with_ports selected input solution portForest = _
  rw [Max.HeatWireKernel.loaded_forwarded seeded]
  simp only [replayed, bind_tc_ok, enclosed, assembled]

/-- The measured replay and the original candidate stay fixed across both
calls. Refusing the optional reservation returns the finite norm certificate.
Allowing it computes the port energy and returns the tighter certificate. -/
theorem same_candidates_independent_rescans :
    wire.seeded portForest = ok (.Ok ⟨fixtureCircuit, some ports, offered⟩) ∧
    wire.portOnly portForest = ok (.Err .Allocation) ∧
    wireWithOptionalReserve.portOnly portForest = ok (.Ok ⟨fixtureCircuit, some ports, offered⟩) ∧
    (closureInstance wire).call_once portForest () = ok (.Err .Allocation) ∧
    (closureInstance wireWithOptionalReserve).call_once portForest () = ok (.Ok (some portEnergy)) ∧
    MaxHeatWireSource.heat.enclosure.enclose_with_ports wire input solution portForest =
      ok (.Ok expectedCertificate) ∧
    MaxHeatWireSource.heat.enclosure.enclose_with_ports wireWithOptionalReserve input solution portForest =
      ok (.Ok tightenedCertificate) ∧
    valueUnits tightenedCertificate.steady_heat.upper < valueUnits expectedCertificate.steady_heat.upper := by
  exact ⟨seeded_accepts optionalReserve, optional_producer_refuses, optional_producer_accepts,
    optional_callback_refuses, optional_callback_succeeds, wrapper_result optionalReserve norm_fallback finish_success,
    wrapper_result mandatoryReserve norm_tightens tightened_finish_success, by decide +kernel⟩

end Max.HeatLoadedScanRegressions

/-- info: 'Max.HeatLoadedScanRegressions.same_candidates_independent_rescans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeatLoadedScanRegressions.same_candidates_independent_rescans
