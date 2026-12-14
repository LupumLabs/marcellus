import Navier.FirstEventSource.Soundness

namespace Navier.FirstEventSource

open Aeneas.Std NavierFirstEventSource

/-- The terminal Y enclosure is [-2, 2]. The corridor is open and the gate is closed. -/
private def signedFixture : FirstEventInput where
  x := ⟨0#i64, (-1)#i64, 3#i64, 1#i64, 1#i64⟩
  y := ⟨0#i64, (-3)#i64, 3#i64, (-1)#i64, 1#i64⟩
  z := ⟨0#i64, (-1)#i64, 1#i64, 0#i64, 0#i64⟩
  finish := 2#i64
  gate_lower := (-2)#i64
  gate_upper := 2#i64
  time_denominator := 1#i64
  earliest_tick := 2#i64
  latest_tick := 2#i64
  horizon_tick := 3#i64

theorem closed_gate_equality_accepted :
    check_first_event signedFixture = .ok (.Ok .GateHit) := by rfl

theorem ambiguous_gate_overlap_refused :
    check_first_event { signedFixture with gate_lower := (-1)#i64 } =
      .ok (.Err .UncertifiedGate) := by rfl

theorem gate_touch_refused :
    check_first_event { signedFixture with gate_lower := 2#i64, gate_upper := 4#i64 } =
      .ok (.Err .UncertifiedGate) := by rfl

theorem gate_miss_below :
    check_first_event { signedFixture with gate_lower := 3#i64, gate_upper := 4#i64 } =
      .ok (.Ok .GateMiss) := by rfl

theorem gate_miss_above :
    check_first_event { signedFixture with gate_lower := (-4)#i64, gate_upper := (-3)#i64 } =
      .ok (.Ok .GateMiss) := by rfl

theorem corridor_touch_refused :
    check_first_event { signedFixture with y := { signedFixture.y with corridor_upper := 2#i64 } } =
      .ok (.Err .UncertifiedCorridor) := by rfl

theorem deadline_tie_refused :
    check_first_event { signedFixture with horizon_tick := 2#i64 } =
      .ok (.Err .InvalidTimeWindow) := by rfl

end Navier.FirstEventSource
