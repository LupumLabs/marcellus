import Max.Heat.SteadyHeatReflection

/-! # Exact controls for redistribution of face heat -/

namespace Max.SteadyHeatReflectionControls

open CurrentCertificate (Circuit finiteSum)
open SteadyHeatReflection (ReplayPair oldForcingEnergy oldSignedHeatCap)
open Matrix

set_option autoImplicit false

/-- Two series faces connect a 30 V electrode to ground through a single free cell. -/
private def series : Circuit 1 2 2 where
  tail := ![.electrode 0, .cell 0]
  head := ![.cell 0, .electrode 1]
  conductance := ![1, 1 / 4]
  conductance_pos := by decide +kernel
  electrodePotential := ![30, 0]
  motionalVoltage := 0
  portInflow := 0

private def edit : ReplayPair series where
  newResistance := ![2, 4]
  positive := by decide +kernel
  oldPotential _ := 24
  newPotential _ := 20

private theorem old_steady : series.Steady edit.oldPotential :=
  (series.checkFeasible_iff _).mp (by decide +kernel)

private theorem new_steady : edit.newCircuit.Steady edit.newPotential :=
  (edit.newCircuit.checkFeasible_iff _).mp (by decide +kernel)

/-- Raising the first resistance from 1 Ω to 2 Ω heats that face while total heat falls. -/
theorem local_heat_rises_as_total_falls :
    series.Steady edit.oldPotential ∧ edit.newCircuit.Steady edit.newPotential ∧
      edit.oldCurrent = ![6, 6] ∧ edit.newCurrent = ![5, 5] ∧
      series.faceHeat edit.oldCurrent 0 = 36 ∧ edit.newCircuit.faceHeat edit.newCurrent 0 = 50 ∧
      series.heat edit.oldCurrent = 180 ∧ edit.newCircuit.heat edit.newCurrent = 150 := by
  refine ⟨old_steady, new_steady, ?_⟩
  decide +kernel

/-- The row `(5, −6)` attains the corrected heat bound with a nonzero observation. -/
theorem signed_row_bound_attained :
    let z : Fin 2 → Rat := ![5, -6]
    let observed := finiteSum (fun e => z e * (edit.faceHeatChange e - edit.correction e))
    let rowMoment := finiteSum (fun e => edit.midpointResistance e * (z e * edit.midpointCurrent e) ^ 2)
    let forcingMoment := finiteSum (fun e => edit.resistanceDifference e ^ 2 *
      edit.midpointCurrent e ^ 2 / edit.midpointResistance e)
    series.Steady edit.oldPotential ∧ edit.newCircuit.Steady edit.newPotential ∧
      observed = 1331 / 4 ∧ observed ^ 2 = rowMoment * forcingMoment := by
  refine ⟨old_steady, new_steady, ?_⟩
  decide +kernel

/-- The old replay and the edited resistance certify bounds on the same signed row. -/
theorem old_replay_caps_signed_row :
    let z : Fin 2 → Rat := ![5, -6]
    oldForcingEnergy series edit.newResistance edit.positive edit.oldPotential = 18 ∧
      edit.newCircuit.heat edit.currentDifference ≤ 18 ∧
      finiteSum (fun e => z e * edit.faceHeatChange e) ≤ 998 := by
  let z : Fin 2 → Rat := ![5, -6]
  have hEnergy : oldForcingEnergy series edit.newResistance edit.positive edit.oldPotential = 18 := by
    decide +kernel
  have hCap : oldSignedHeatCap series edit.newResistance edit.positive edit.oldPotential z 6 355 =
      998 := by decide +kernel
  refine ⟨hEnergy, ?_, ?_⟩
  · rw [← hEnergy]
    exact edit.currentDifference_heat_le_oldForcingEnergy old_steady new_steady
  · rw [← hCap]
    exact edit.signedHeatChange_le_oldCap old_steady new_steady z
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Max.SteadyHeatReflectionControls

/-- info: 'Max.SteadyHeatReflectionControls.local_heat_rises_as_total_falls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflectionControls.local_heat_rises_as_total_falls

/-- info: 'Max.SteadyHeatReflectionControls.signed_row_bound_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflectionControls.signed_row_bound_attained

/-- info: 'Max.SteadyHeatReflectionControls.old_replay_caps_signed_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflectionControls.old_replay_caps_signed_row
