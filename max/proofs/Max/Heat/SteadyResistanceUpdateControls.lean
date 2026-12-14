import Max.Heat.SteadyResistancePatch

/-! # Exact controls for resistance edits -/

namespace Max.SteadyResistanceUpdateControls

open CurrentCertificate (Circuit finiteSum)
open SteadyResistanceUpdate
open SteadyResistancePatch (Patch)
open Matrix

set_option autoImplicit false

/-- Parallel one-ohm faces with a common free tail and grounded head. -/
private def parallel {faces : ℕ} (drive : Fin faces → ℚ) (inflow : ℚ) : Circuit 1 1 faces where
  tail _ := .cell 0
  head _ := .electrode 0
  conductance _ := 1
  conductance_pos _ := by norm_num
  electrodePotential := 0
  motionalVoltage := drive
  portInflow _ := inflow

private def voltageDriven : Circuit 1 1 2 := parallel ![1, -1] 0
private def portDriven : Circuit 1 1 2 := parallel 0 2

private def voltageEdit : Edit voltageDriven := ⟨0, 1, by decide +kernel⟩
private def portEdit : Edit portDriven := ⟨0, 1, by decide +kernel⟩

private def voltageColumn : Fin 1 → ℚ := fun _ => -(1 / 2)
private def portColumn : Fin 1 → ℚ := fun _ => 1 / 2

/-- The same local edit and old edited-face current have opposite heat responses. -/
theorem one_edit_opposite_heat :
    voltageDriven.replay 0 voltageEdit.face = 1 ∧
    portDriven.replay (fun _ => 1) portEdit.face = 1 ∧
    voltageEdit.circuit.heat (voltageEdit.circuit.replay (fun _ => 1 / 3)) -
        voltageDriven.heat (voltageDriven.replay 0) = -(2 / 3) ∧
    portEdit.circuit.heat (portEdit.circuit.replay (fun _ => 4 / 3)) -
        portDriven.heat (portDriven.replay (fun _ => 1)) = 2 / 3 := by
  have hVoltage : voltageDriven.Steady 0 :=
    (voltageDriven.checkFeasible_iff _).mp (by decide +kernel)
  have hVoltageCol : (unitDrive voltageDriven 0).Steady voltageColumn :=
    ((unitDrive voltageDriven 0).checkFeasible_iff _).mp (by decide +kernel)
  have hVoltageNew : voltageEdit.circuit.Steady (fun _ => 1 / 3) :=
    (voltageEdit.circuit.checkFeasible_iff _).mp (by decide +kernel)
  have hPort : portDriven.Steady (fun _ => 1) :=
    (portDriven.checkFeasible_iff _).mp (by decide +kernel)
  have hPortCol : (unitDrive portDriven 0).Steady portColumn :=
    ((unitDrive portDriven 0).checkFeasible_iff _).mp (by decide +kernel)
  have hPortNew : portEdit.circuit.Steady (fun _ => 4 / 3) :=
    (portEdit.circuit.checkFeasible_iff _).mp (by decide +kernel)
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [voltageEdit.steady_heat_change
      (unitFaceResponse_of_steady voltageDriven 0 hVoltage hVoltageCol) hVoltage hVoltageNew]
    decide +kernel
  · rw [portEdit.steady_heat_change
      (unitFaceResponse_of_steady portDriven 0 hPort hPortCol) hPort hPortNew]
    decide +kernel

private def cutCircuit : Circuit 1 1 1 where
  tail _ := .cell 0
  head _ := .electrode 0
  conductance _ := 1
  conductance_pos _ := by norm_num
  electrodePotential := 0
  motionalVoltage := 0
  portInflow _ := 1

private def cutEdit : Edit cutCircuit := ⟨0, -(9 / 10), by decide +kernel⟩

/-- A face fixed by the port row has zero response, even when its heat changes. -/
theorem cut_edit_has_zero_current_change :
    let u := unitResponse cutCircuit 0 (fun _ => 1) 0
    cutCircuit.Steady (fun _ => 1) ∧ cutEdit.circuit.Steady (fun _ => 1 / 10) ∧
    u = 0 ∧ cutEdit.margin u = 1 ∧
      cutEdit.circuit.replay (fun _ => 1 / 10) = cutCircuit.replay (fun _ => 1) ∧
      cutEdit.circuit.heat (cutEdit.circuit.replay (fun _ => 1 / 10)) = 1 / 10 := by
  refine ⟨(cutCircuit.checkFeasible_iff _).mp (by decide +kernel),
    (cutEdit.circuit.checkFeasible_iff _).mp (by decide +kernel), ?_⟩
  decide +kernel

private def both (r : ℚ) (positive : 0 < r) : Patch voltageDriven 2 where
  index := Function.Embedding.refl _
  delta _ := r - 1
  positive _ := by
    change 0 < (1 : ℚ)⁻¹ + (r - 1)
    linarith only [positive, show (1 : ℚ)⁻¹ = 1 by norm_num]

private def alone (r : ℚ) (positive : 0 < r) (i : Fin 2) : Edit voltageDriven where
  face := i
  delta := (both r positive).delta i
  positive := (both r positive).positive i

private theorem unit_voltage_result (i j : Fin 2) :
    unitResponse voltageDriven i 0 voltageColumn j = if i = j then 1 / 2 else -(1 / 2) := by
  revert i j
  decide +kernel

private theorem voltage_replay_result (i : Fin 2) :
    voltageDriven.replay 0 i = if i = 0 then 1 else -1 := by
  revert i
  decide +kernel

private def solution (r : ℚ) : Fin 2 → ℚ := ![1 / r, -(1 / r)]

private theorem check_uniform_patch (r : ℚ) (positive : 0 < r) :
    (both r positive).verify 0 (fun _ => voltageColumn) (solution r) = true := by
  have oldCheck : voltageDriven.checkFeasible (voltageDriven.replay 0) = true := by decide +kernel
  have columnsCheck :
      (List.ofFn (fun i : Fin 2 =>
        let unit := unitDrive voltageDriven i
        unit.checkFeasible (unit.replay voltageColumn))).all id = true := by decide +kernel
  suffices (both r positive).systemAction 0 (fun _ => voltageColumn) (solution r) =
      (both r positive).systemRhs 0 by
    simpa only [Patch.verify, Patch.columnCircuit, both, Function.Embedding.refl_apply,
      oldCheck, columnsCheck, Bool.true_and, decide_eq_true_eq]
  funext i
  fin_cases i <;>
    norm_num [Patch.systemAction, Patch.systemRhs, both, Function.Embedding.refl_apply, solution,
      Fin.sum_univ_two, unit_voltage_result, voltage_replay_result, Matrix.cons_val] <;>
    field_simp <;> ring

private theorem conductance_of_both (r : ℚ) (positive : 0 < r) (i : Fin 2) :
    (both r positive).circuit.conductance i = r⁻¹ := by
  have hp : (both r positive).changeAt i = r - 1 := (both r positive).changeAt_index i
  rw [show (both r positive).circuit.conductance i = ((both r positive).resistanceAt i)⁻¹ by rfl]
  rw [Patch.resistanceAt, hp]
  change ((1 : ℚ)⁻¹ + (r - 1))⁻¹ = r⁻¹
  congr 1
  norm_num

/-- Every isolated denominator stays above one half while the joint gain is `1/r`. -/
theorem isolated_margins_do_not_bound_joint_response (r : ℚ) (positive : 0 < r) :
    let patch := both r positive
    (∀ i, (1 / 2 : ℚ) ≤ (alone r positive i).margin (unitResponse voltageDriven i 0 voltageColumn)) ∧
    patch.circuit.Steady (patch.potential 0 (fun _ => voltageColumn) (solution r)) ∧
    patch.circuit.replay (patch.potential 0 (fun _ => voltageColumn) (solution r)) = solution r ∧
    patch.circuit.heat (solution r) = 2 / r := by
  let patch := both r positive
  obtain ⟨steady, _, faces⟩ := patch.verify_sound (check_uniform_patch r positive)
  have replay : patch.circuit.replay (patch.potential 0 (fun _ => voltageColumn) (solution r)) =
      solution r := funext faces
  refine ⟨?_, steady, replay, ?_⟩
  · intro i
    change (1 / 2 : ℚ) ≤ 1 + (r - 1) * unitResponse voltageDriven i 0 voltageColumn i
    rw [unit_voltage_result, if_pos rfl]
    linarith
  · simp [Circuit.heat, Circuit.faceHeat, finiteSum, conductance_of_both r positive, solution]
    field_simp
    ring

/-- The individual lower margins permit arbitrarily large simultaneous heat gain. -/
theorem unbounded_joint_heat_gain (g : ℚ) (nonnegative : 0 ≤ g) :
    ∃ (r : ℚ) (positive : 0 < r),
      (∀ i, (1 / 2 : ℚ) ≤ (alone r positive i).margin (unitResponse voltageDriven i 0 voltageColumn)) ∧
      (both r positive).circuit.heat ((both r positive).circuit.replay
        ((both r positive).potential 0 (fun _ => voltageColumn) (solution r))) >
        g * voltageDriven.heat (voltageDriven.replay 0) := by
  let r := 1 / (g + 1)
  have positive : 0 < r := div_pos zero_lt_one (by linarith)
  obtain ⟨margin, _, replay, heat⟩ := isolated_margins_do_not_bound_joint_response r positive
  refine ⟨r, positive, margin, ?_⟩
  rw [replay, heat, show voltageDriven.heat (voltageDriven.replay 0) = 2 by decide +kernel]
  have hg : g + 1 ≠ 0 := ne_of_gt (by linarith)
  change 2 / (1 / (g + 1)) > g * 2
  field_simp [hg]
  linarith

/-- Adding the two isolated responses uses a stale diagonal solve and is rejected. -/
theorem naive_independent_corrections_rejected :
    let patch := both 2 (by norm_num)
    patch.verify 0 (fun _ => voltageColumn) ![1 / 2, -1 / 2] = true ∧
      patch.verify 0 (fun _ => voltageColumn) ![1 / 3, -1 / 3] = false := by
  decide +kernel

private def threeFaces : Circuit 1 1 3 := parallel ![1, -1, 0] 0

private def mixedFace : Fin 2 → Fin 3 := ![2, 0]

private def mixedPatch : Patch threeFaces 2 where
  index := ⟨mixedFace, by
    intro i j
    revert i j
    decide +kernel⟩
  delta := ![-(1 / 2), 1]
  positive := by decide +kernel

private def mixedColumns : Fin 2 → Fin 1 → ℚ := fun _ _ => -(1 / 3)
private def mixedSolution : Fin 2 → ℚ := ![2 / 7, 4 / 7]

/-- Unequal mixed-sign edits store the currents in edit order and reconstruct the original face order. -/
theorem mixed_patch_preserves_face_binding :
    mixedPatch.verify 0 mixedColumns mixedSolution = true ∧
    mixedPatch.verify 0 mixedColumns ![4 / 7, 2 / 7] = false ∧
    mixedPatch.circuit.Steady (mixedPatch.potential 0 mixedColumns mixedSolution) ∧
    mixedPatch.circuit.replay (mixedPatch.potential 0 mixedColumns mixedSolution) =
      ![4 / 7, -6 / 7, 2 / 7] ∧
    mixedPatch.circuit.heat (mixedPatch.circuit.replay (mixedPatch.potential 0 mixedColumns mixedSolution)) =
      10 / 7 := by
  have accepted : mixedPatch.verify 0 mixedColumns mixedSolution = true := by decide +kernel
  obtain ⟨steady, replay, _⟩ := mixedPatch.verify_sound accepted
  have current : mixedPatch.current 0 mixedColumns mixedSolution = ![4 / 7, -6 / 7, 2 / 7] := by
    decide +kernel
  refine ⟨accepted, by decide +kernel, steady, replay.trans current, ?_⟩
  rw [replay, current]
  decide +kernel

/-- An empty patch keeps the base replay and accepts the empty system. -/
theorem empty_patch :
    let patch : Patch voltageDriven 0 :=
      ⟨⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩, Fin.elim0, fun i => Fin.elim0 i⟩
    patch.verify 0 Fin.elim0 Fin.elim0 = true ∧
      patch.circuit.replay (patch.potential 0 Fin.elim0 Fin.elim0) = voltageDriven.replay 0 := by
  decide +kernel

end Max.SteadyResistanceUpdateControls

/-- info: 'Max.SteadyResistanceUpdateControls.one_edit_opposite_heat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdateControls.one_edit_opposite_heat

/-- info: 'Max.SteadyResistanceUpdateControls.cut_edit_has_zero_current_change' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdateControls.cut_edit_has_zero_current_change

/-- info: 'Max.SteadyResistanceUpdateControls.unbounded_joint_heat_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdateControls.unbounded_joint_heat_gain

/-- info: 'Max.SteadyResistanceUpdateControls.naive_independent_corrections_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdateControls.naive_independent_corrections_rejected

/-- info: 'Max.SteadyResistanceUpdateControls.mixed_patch_preserves_face_binding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdateControls.mixed_patch_preserves_face_binding

/-- info: 'Max.SteadyResistanceUpdateControls.empty_patch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyResistanceUpdateControls.empty_patch
