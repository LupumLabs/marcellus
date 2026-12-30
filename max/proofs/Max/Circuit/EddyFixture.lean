import Max.Circuit.EddyLoop

/-! Signed two-cell periodic midpoint check shared with mhd. -/

namespace Max.Circuit.Eddy.Fixture

set_option autoImplicit false

private def circuit (s : ℚ) := Loop.circuit (s * 5) (-s) (-s) (1/4) (by decide +kernel)

private def loop := Loop.winding

private def potential (s : ℚ) (i : Fin 2) := if i = 0 then (0 : ℚ) else s * 3

private def result (s : ℚ) :=
  publish (circuit s) loop (potential s) (fun _ => s * (3/2)) (fun _ => s * (5/2))

private def expected (s : ℚ) : Receipt 2 2 where
  current _ := s * 2
  linkHeat e := if e = 0 then 1/2 else 1
  cellHeat _ := 3/4
  source := 5/2
  magnetic := 1/2
  mechanical := 1/2

private theorem check (s : ℚ) (admitted : s = 1 ∨ s = -1) :
    result s = some (expected s) := by
  apply (accepted ..).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Magnetics.checkClosed_iff]
    rcases admitted with rfl | rfl <;> decide +kernel
  · funext e
    fin_cases e <;> rcases admitted with rfl | rfl <;> decide +kernel
  · intro a
    fin_cases a
    rcases admitted with rfl | rfl <;> decide +kernel
  · simp only [receipt, expected, Receipt.mk.injEq, funext_iff]
    rcases admitted with rfl | rfl <;> decide +kernel

theorem forward : result 1 = some (expected 1) := check _ (.inl rfl)

theorem reverse : result (-1) = some (expected (-1)) := check _ (.inr rfl)

/-- Correct midpoint currents alone do not establish the flux change. -/
theorem no_flux_change :
    publish (circuit 1) loop (potential 1) (fun _ => 2) (fun _ => 2) = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

/-- The flux change is correct, but the midpoint current is wrong. -/
theorem wrong_midpoint :
    publish (circuit 1) loop (potential 1) (fun _ => 1) (fun _ => 2) = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

theorem missing_seam :
    let openPath : Interval 2 1 := {
      dt := 1/4, duration := by decide +kernel
      tail := fun _ => 0, head := fun _ => 1, distinct := by decide
      conductance := fun _ => 2, positive := by decide
      source := fun _ => 5, induced := fun _ => -1, motion := fun _ => 0 }
    let single : Magnetics 1 1 := {
      winding := fun _ _ => 1, inductance := loop.inductance
      reciprocal := loop.reciprocal, passive := loop.passive }
    publish openPath single (potential 1) (fun _ => 3/2) (fun _ => 5/2) = none := by
  dsimp only
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

/-- Zero drive and zero current can hide an open winding from a test of
the combined current. Only the closed winding may publish at rest. -/
theorem open_winding_at_rest :
    let openWinding : Magnetics 2 1 :=
      { loop with winding := fun e _ => if e = 0 then 1 else 0 }
    let idle := fun m => publish (circuit 0) m (potential 0) (fun _ => 0) (fun _ => 0)
    (idle loop).isSome = true ∧ idle openWinding = none := by
  dsimp only
  constructor
  · decide +kernel
  · apply Option.isNone_iff_eq_none.mp
    decide +kernel

end Max.Circuit.Eddy.Fixture

/-- info: 'Max.Circuit.Eddy.Fixture.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.Fixture.forward

/-- info: 'Max.Circuit.Eddy.Fixture.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.Fixture.reverse

/-- info: 'Max.Circuit.Eddy.Fixture.open_winding_at_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.Fixture.open_winding_at_rest
