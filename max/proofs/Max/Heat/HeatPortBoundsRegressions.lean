import Max.Heat.HeatPortBounds

/-! Branch controls for the captured loaded-port finish. -/

namespace Max.HeatPortBounds

open Aeneas Aeneas.Std Result Max.CompactBinary64
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open Max.HeatFold Max.HeatWord
open MaxEnclosureArithmeticSource (FloatOps)

set_option autoImplicit false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

private def refusedPort : PortCall Unit := ⟨fun _ _ => fail .panic⟩

/-- Even a callback that would fail outright cannot affect the signed-zero
gap path. -/
theorem zero_gap_skips_port_callback (available availableTighten : Allocation)
    (float : FloatOps) (replay : Bounds) :
    enclose_port_heat available availableTighten float refusedPort replay
      0x8000000000000000#u64 () = ok (.Ok replay) := by
  rw [enclose_port_heat_execution]
  rfl

/-- A completed port pass with no exportable energy leaves the native norm
candidate for the final range check. -/
theorem missing_port_energy_keeps_norm (available : Allocation) (float : FloatOps)
    (replay norm : Bounds) (gap gapRoot : U64) :
    tighten_port_heat available float replay gap gapRoot norm (.Ok none) = ok (.Ok norm) := rfl

/-- The port cap replaces an infinite norm upper even if the work
product is unavailable. This applies to the actual tightening body. -/
theorem port_cap_replaces_infinite_upper {available : Allocation} {float : FloatOps}
    {replay norm root : Bounds} {gap gapRoot port cap : U64}
    (infinite : norm.upper = infinityWord)
    (rootRun : sqrt_bounds float port = ok (some root))
    (capRun : upper_sum available (pairWords replay.upper port) = ok (.Ok cap))
    (noWork : product_bounds float gapRoot root.upper = ok none) :
    tighten_port_heat available float replay gap gapRoot norm (.Ok (some port)) =
      ok (.Ok ⟨norm.lower, cap⟩) := by
  simp [tighten_port_heat, rootRun, capRun, noWork, lift, binary64.min, minWord, infinite]

/-- A finite, ordered port cap rescues the captured top-level enclosure
when the norm upper is infinite and the work product is unavailable. -/
theorem enclose_port_heat_cap_rescue {available availableTighten : Allocation} {float : FloatOps}
    {T : Type} {call : PortCall T} {portEnergy : T}
    {replay norm gapRoot portRoot : Bounds} {gap port cap : U64}
    (gapNonzero : valueUnits gap ≠ 0)
    (gapRun : sqrt_bounds float gap = ok (some gapRoot))
    (normRun : enclose_norm_heat available float replay gap gapRoot.upper = ok (.Ok norm))
    (infinite : norm.upper = infinityWord)
    (callback : call.call_once portEnergy () = ok (.Ok (some port)))
    (rootRun : sqrt_bounds float port = ok (some portRoot))
    (capRun : upper_sum availableTighten (pairWords replay.upper port) = ok (.Ok cap))
    (noWork : product_bounds float gapRoot.upper portRoot.upper = ok none)
    (finite : FiniteWord cap) (ordered : valueUnits norm.lower ≤ valueUnits cap) :
    enclose_port_heat available availableTighten float call replay gap portEnergy =
      ok (.Ok ⟨norm.lower, cap⟩) := by
  rw [enclose_port_heat_execution]
  have tightened := port_cap_replaces_infinite_upper (replay := replay) (gap := gap)
    infinite rootRun capRun noWork
  simp [enclosePortSteps, gapNonzero, gapRun, normRun, callback, tightened,
    selectPortBounds, verifyPortBounds, finite, not_lt_of_ge ordered]

private def finiteNorm : Bounds := ⟨0#u64, 1#u64⟩
private def infiniteNorm : Bounds := ⟨0#u64, infinityWord⟩

/-- The three recoverable native errors can keep a finite norm enclosure.
An imbalance is preserved, and a norm with infinite upper cannot absorb
an allocation error. -/
theorem late_port_error_controls :
    selectPortBounds finiteNorm (.Err .Allocation) = .Ok finiteNorm ∧
    selectPortBounds finiteNorm (.Err (.WitnessRange 1#usize)) = .Ok finiteNorm ∧
    selectPortBounds finiteNorm (.Err (.EnclosureRange (some 2#usize))) = .Ok finiteNorm ∧
    selectPortBounds finiteNorm (.Err (.WitnessImbalance 1#usize)) = .Err (.WitnessImbalance 1#usize) ∧
    selectPortBounds infiniteNorm (.Err .Allocation) = .Err .Allocation :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The final native choice accepts a rescued finite interval and refuses
an interval with crossed endpoints or an unrescued infinite upper. -/
theorem final_port_range_controls :
    selectPortBounds infiniteNorm (.Ok finiteNorm) = .Ok finiteNorm ∧
    selectPortBounds finiteNorm (.Ok ⟨1#u64, 0#u64⟩) = .Err rangeError ∧
    selectPortBounds infiniteNorm (.Ok infiniteNorm) = .Err rangeError :=
  ⟨rfl, rfl, rfl⟩

end Max.HeatPortBounds
