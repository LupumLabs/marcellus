import Max.Heat.HeatPublicCertificate
import Max.Arithmetic.BoxSixthMoment
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Work at the accepted replay and at true steady current on the represented
circuit uses the same motional voltage words. The voltage sign gives the
negative of the fluid's Lorentz work. A separate transfer bound compares
the retained action at true steady current with the full physical pairing. -/

namespace Max.TransferSolveBudget

open Aeneas.Std
open Max.CurrentCertificate (Circuit finiteSum)
open Max.HeatCertificate (CertificateClaim Physical Potential)
open Max.HeatReplay (ReplayWords)
open Max.RootOrder (wordValue)
open MaxHeatDispatchSource.heat (HeatCertificate)

set_option autoImplicit false

noncomputable section

/-- Signed work in watts from oriented face voltage and current. -/
def faceWork {faces : Nat} (voltage current : Fin faces → ℝ) : ℝ :=
  ∑ f, voltage f * current f

/-- Positive conductance identifies the dual weights of work and current error. -/
theorem faceWork_sq_le {faces : Nat} (gain voltage current : Fin faces → ℝ)
    (positive : ∀ f, 0 < gain f) :
    faceWork voltage current ^ 2 ≤
      (∑ f, gain f * (voltage f) ^ 2) * ∑ f, (current f) ^ 2 / gain f := by
  unfold faceWork
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun f _ => mul_nonneg (positive f).le (sq_nonneg _))
    (fun f _ => div_nonneg (sq_nonneg _) (positive f).le) (fun f _ => ?_)
  apply le_of_eq
  field_simp [ne_of_gt (positive f)]

variable {cells electrodes faces : Nat}

/-- The motional voltage norm squared, in watts, uses the stored conductance. -/
def motionEnergy (c : Circuit cells electrodes faces) : ℝ :=
  ∑ f, (c.conductance f : ℝ) * (c.motionalVoltage f : ℝ) ^ 2

private theorem motionEnergy_nonneg (c : Circuit cells electrodes faces) : 0 ≤ motionEnergy c := by
  refine Finset.sum_nonneg fun f _ => mul_nonneg ?_ (sq_nonneg _)
  exact_mod_cast (c.conductance_pos f).le

/-- Replay pairs the exact current with the represented motional voltage. -/
def replayWork (c : Circuit cells electrodes faces) (p : Fin cells → Rat) : ℝ :=
  faceWork (fun f => (c.motionalVoltage f : ℝ)) (fun f => (c.replay p f : ℝ))

private theorem currentErrorSq_eq_sum (c : Circuit cells electrodes faces) (p pStar : Fin cells → Rat) :
    (c.currentErrorSq p pStar : ℝ) =
      ∑ f, ((c.replay p f : ℝ) - (c.replay pStar f : ℝ)) ^ 2 / (c.conductance f : ℝ) := by
  simp [Circuit.currentErrorSq, Circuit.heat, Circuit.faceHeat, finiteSum, List.sum_ofFn]

/-- The same voltage weights the accepted and steady replays. -/
theorem replay_work_error_sq_le (c : Circuit cells electrodes faces) (p pStar : Fin cells → Rat) :
    (replayWork c p - replayWork c pStar) ^ 2 ≤
      (c.currentErrorSq p pStar : ℝ) * motionEnergy c := by
  have workDifference : replayWork c p - replayWork c pStar =
      faceWork (fun f => (c.motionalVoltage f : ℝ))
        (fun f => (c.replay p f : ℝ) - (c.replay pStar f : ℝ)) := by
    simp [replayWork, faceWork, mul_sub, Finset.sum_sub_distrib]
  rw [workDifference, mul_comm, currentErrorSq_eq_sum, motionEnergy]
  refine faceWork_sq_le (fun f => (c.conductance f : ℝ)) _ _ (fun f => ?_)
  exact_mod_cast c.conductance_pos f

/-- The successful public heat claim gives a solve debit in watts. Its model
matches the evaluator's motion words and the accepted replay potential. -/
theorem solve_work_debit {data : ReplayWords} {c : Physical data} {p pStar : Potential data}
    {reported : U64} {certificate : HeatCertificate}
    (claim : CertificateClaim c p reported certificate) (steady : c.Steady pStar) :
    |replayWork c p - replayWork c pStar| ≤
      Real.sqrt (wordValue certificate.gap_upper * motionEnergy c) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((replay_work_error_sq_le c p pStar).trans
    (mul_le_mul_of_nonneg_right (claim.solveGap pStar steady) (motionEnergy_nonneg c)))

/-- The physical transfer debit is taken on the true steady current. Roundoff
covers both comparisons with the represented replays, including voltage
application and re-encoding when reading either work order. -/
theorem work_ledger_of_certificate {data : ReplayWords} {c : Physical data} {p pStar : Potential data}
    {reported : U64} {certificate : HeatCertificate}
    {transferVoltage steadyFlux : Fin data.faces.length → ℝ}
    {reportedWork fullWork transferDebit roundingDebit : ℝ}
    (claim : CertificateClaim c p reported certificate) (steady : c.Steady pStar)
    (currentMatch : ∀ f, steadyFlux f = (c.replay pStar f : ℝ))
    (transfer : |faceWork transferVoltage steadyFlux - fullWork| ≤ transferDebit)
    (rounding : |reportedWork - replayWork c p| +
      |faceWork (fun f => (c.motionalVoltage f : ℝ)) steadyFlux -
        faceWork transferVoltage steadyFlux| ≤ roundingDebit) :
    |reportedWork - fullWork| ≤
      transferDebit + Real.sqrt (wordValue certificate.gap_upper * motionEnergy c) + roundingDebit := by
  let reportedError := reportedWork - replayWork c p
  let solveError := replayWork c p - replayWork c pStar
  let rowError := replayWork c pStar - faceWork transferVoltage steadyFlux
  let transferError := faceWork transferVoltage steadyFlux - fullWork
  have replayMatch : faceWork (fun f => (c.motionalVoltage f : ℝ)) steadyFlux = replayWork c pStar := by
    rw [show steadyFlux = _ from funext currentMatch, replayWork]
  rw [replayMatch] at rounding
  have solve := solve_work_debit claim steady
  calc
    |reportedWork - fullWork| = |reportedError + solveError + rowError + transferError| := by
      congr 1
      dsimp [reportedError, solveError, rowError, transferError]
      ring
    _ ≤ |reportedError + solveError + rowError| + |transferError| := abs_add_le _ _
    _ ≤ |reportedError + solveError| + |rowError| + |transferError| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |reportedError| + |solveError| + |rowError| + |transferError| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ transferDebit + Real.sqrt (wordValue certificate.gap_upper * motionEnergy c) + roundingDebit := by
      change |reportedError| + |rowError| ≤ roundingDebit at rounding
      change |solveError| ≤ Real.sqrt (wordValue certificate.gap_upper * motionEnergy c) at solve
      change |transferError| ≤ transferDebit at transfer
      linarith

section RetainedCube

open Matrix Max.MixedPairing Max.ProjectedResidual Max.RetainedBoxPhysical
open Aeneas Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer (BoxTransfer)
open Max.BoxTransferConstructor (conductorAxes fieldAxes)
open Max.MixedPairingFixtureBox (unitAllocation unitAxis)
open Max.RetainedBoxActions (currentInput fieldInput nativeCurrentMap nativeFieldMap omitted_cell_native_actions)
open Max.WindingBoxWork (decode)

/-- The retained-cube bound contributes at most 2/3 W² for the probe's physical
current 1/2 A and field 2y e_x. The budget uses a dyadic upper of 7/8 W. -/
theorem retained_cube_transfer_debit :
    |mixed ideal ![1 / 2] ![0, 2] - mixed reference ![1 / 2] ![0, 2]| ≤ 7 / 8 := by
  let i : Fin 1 → ℝ := ![1 / 2]
  let e : Fin 2 → ℝ := ![0, 2]
  have h := (component_bound_iff mask currentMetric fieldMetric (1 - projector) (1 / 8)).mp
    Max.BoxSixthMoment.complement_mask_bound i e
  rw [current_metric_eq, field_metric_eq, (projector_coordinates e).2] at h
  have workDifference : mixed ideal i e - mixed reference i e =
      mixed mask i ((1 - projector) *ᵥ e) := by
    rw [← mixed_sub, ideal, raw,
      (projected_raw_identities reference mask projector projector_idempotent reference_compatible).1]
    simp only [mixed, Matrix.mulVec_mulVec]
  change |mixed ideal i e - mixed reference i e| ≤ _
  rw [workDifference, (projector_coordinates e).2]
  refine abs_le_of_sq_le_sq (h.trans ?_) (by norm_num)
  norm_num [i, e]

/-- Successful registered outputs at the fixture's steady current and field counts. -/
structure RetainedCubeActions where
  table : BoxTransfer
  faceCount : table.faces.length = 6
  edgeCount : table.edges.length = 12
  voltage : alloc.vec.Vec I128
  load : alloc.vec.Vec I128
  voltageShape : voltage.length = table.faces.length
  loadShape : load.length = table.edges.length
  built : BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
    (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok table)
  voltageRun : BoxTransfer.voltage true table (fieldInput 16#i32) = ok (.Ok voltage)
  loadRun : BoxTransfer.weak_load true table (currentInput 2#i32) = ok (.Ok load)

theorem RetainedCubeActions.nonempty : Nonempty RetainedCubeActions := by
  obtain ⟨table, faceCount, edgeCount, voltage, load, voltageShape, loadShape, built,
    _, _, _, voltageRun, loadRun, _⟩ := omitted_cell_native_actions 2#i32 16#i32 0
  exact ⟨⟨table, faceCount, edgeCount, voltage, load, voltageShape, loadShape,
    built, voltageRun, loadRun⟩⟩

/-- Decode the registered coefficient denominator, then use four counts per
amp and eight per volt to express the voltage pairing in watts. -/
def RetainedCubeActions.voltageWork (run : RetainedCubeActions) : ℝ :=
  ((nativeCurrentMap run.faceCount *ᵥ ![((2#i32).val : ℝ)]) ⬝ᵥ
    (fun k => (decode run.table run.voltage run.voltageShape k : ℝ))) / (4 * 8)

/-- The weak load pairs with the same field counts and work scale. -/
def RetainedCubeActions.loadWork (run : RetainedCubeActions) : ℝ :=
  ((fun k => (decode run.table run.load run.loadShape k : ℝ)) ⬝ᵥ
    (nativeFieldMap run.edgeCount *ᵥ ![0, ((16#i32).val : ℝ)])) / (4 * 8)

/-- The two decoded orders realize the retained physical pairing at steady current. -/
theorem RetainedCubeActions.work_pairings (run : RetainedCubeActions) :
    run.voltageWork = run.loadWork ∧ run.voltageWork = mixed ideal ![1 / 2] ![0, 2] := by
  obtain ⟨table, _, _, voltage, load, _, _, built, _, _, _, voltageRun, loadRun, _, _, sameWork,
    exactWork, _⟩ := omitted_cell_native_actions 2#i32 16#i32 0
  have tableMatch : run.table = table :=
    core.result.Result.Ok.inj (Result.ok.inj (run.built.symm.trans built))
  subst table
  have voltageMatch : run.voltage = voltage :=
    core.result.Result.Ok.inj (Result.ok.inj (run.voltageRun.symm.trans voltageRun))
  have loadMatch : run.load = load :=
    core.result.Result.Ok.inj (Result.ok.inj (run.loadRun.symm.trans loadRun))
  subst voltage
  subst load
  have scaled : run.voltageWork = ((2#i32).val : ℝ) * ((16#i32).val : ℝ) / 2 / (4 * 8) :=
    congrArg (fun work : ℝ => work / (4 * 8)) exactWork
  refine ⟨congrArg (fun work : ℝ => work / (4 * 8)) sameWork, ?_⟩
  rw [scaled]
  norm_num [ideal_eq, mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Compose the physical omitted-cell debit with the public solve debit for
the registered forward and adjoint actions. The fluid's mechanical work
compares with the negative of the full integral given by `reference_action`. -/
theorem retained_cube_work_ledger_of_certificate {data : ReplayWords} {c : Physical data}
    {p pStar : Potential data} {reported : U64} {certificate : HeatCertificate}
    {transferVoltage steadyFlux : Fin data.faces.length → ℝ} {mechanicalWork roundingDebit : ℝ}
    (actions : RetainedCubeActions)
    (claim : CertificateClaim c p reported certificate) (steady : c.Steady pStar)
    (currentMatch : ∀ f, steadyFlux f = (c.replay pStar f : ℝ))
    (retained : faceWork transferVoltage steadyFlux = actions.voltageWork)
    (rounding : |-mechanicalWork - replayWork c p| +
      |faceWork (fun f => (c.motionalVoltage f : ℝ)) steadyFlux -
        faceWork transferVoltage steadyFlux| ≤ roundingDebit) :
    faceWork transferVoltage steadyFlux = actions.loadWork ∧
    |mechanicalWork - (-mixed reference ![1 / 2] ![0, 2])| ≤
      7 / 8 + Real.sqrt (wordValue certificate.gap_upper * motionEnergy c) + roundingDebit := by
  obtain ⟨adjoint, physical⟩ := actions.work_pairings
  refine ⟨retained.trans adjoint, ?_⟩
  have transferBound :
      |faceWork transferVoltage steadyFlux - mixed reference ![1 / 2] ![0, 2]| ≤ 7 / 8 := by
    rw [retained, physical]
    exact retained_cube_transfer_debit
  have signedError : mechanicalWork - (-mixed reference ![1 / 2] ![0, 2]) =
      -(-mechanicalWork - mixed reference ![1 / 2] ![0, 2]) := by ring
  rw [signedError, abs_neg]
  exact work_ledger_of_certificate claim steady currentMatch transferBound rounding

end RetainedCube

end

end Max.TransferSolveBudget

/-- info: 'Max.TransferSolveBudget.faceWork_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferSolveBudget.faceWork_sq_le

/-- info: 'Max.TransferSolveBudget.work_ledger_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferSolveBudget.work_ledger_of_certificate

/-- info: 'Max.TransferSolveBudget.RetainedCubeActions.work_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferSolveBudget.RetainedCubeActions.work_pairings

/-- info: 'Max.TransferSolveBudget.retained_cube_work_ledger_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferSolveBudget.retained_cube_work_ledger_of_certificate
