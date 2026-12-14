import Navier.Semantics.FreeSurfaceSourceGlobalCertificate
import Navier.Semantics.FreeSurfaceSourcePrefixRegressions
import Navier.Semantics.FreeSurfaceWeakLocalizationRegressions

/-! Actual source loads, independent global weak evidence and null endpoint values. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceCellCertificate
  FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate FreeSurfaceSourceCell FreeSurfaceSourceDual
  FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin FreeSurfaceSourcePrefix FreeSurfaceWeakLocalization
  FreeSurfaceSourceGlobalCertificate FreeSurfaceSourcePrefixRegressions FreeSurfaceSourceChargesRegressions
  FreeSurfaceSourceJoinRegressions FreeSurfaceSourceStateCertificateRegressions FreeSurfaceWeakEnergy
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem constant_packet_byte (index : Fin 3) (event : Bool) (byte : ℕ)
    (inside : byte < 128) (notSequence : byte ≠ 8) :
    Admission.byteWord (prefixPacket index true event) byte =
      AdmissionRegressions.frame signedPayload (if event then 1#u8 else 0#u8) byte := by
  unfold Admission.byteWord prefixPacket AdmissionRegressions.packetBytes
  rw [getElem!_pos _ byte (by simpa using inside)]
  simp only [List.getElem_ofFn, if_neg notSequence]
  rfl

private theorem constant_packet_fields (index : Fin 3) (event : Bool) :
    Admission.startPhase (prefixPacket index true event) = signedForce ∧
      Admission.endPhase (prefixPacket index true event) = signedForce := by
  constructor <;> apply Success.phase_eq <;> intro phase <;> fin_cases phase <;>
    apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.startPhase, Admission.endPhase, signedForce, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      constant_packet_byte, AdmissionRegressions.frame, signedPayload]

private theorem constant_receipt_fields {owner final : free_surface.Producer}
    {remaining : free_surface.UpdateBudget} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets true) receipts final remaining}
    (view : ExecutionView execution) (length : receipts.length = 3) (i : Fin receipts.length) :
    (view.receipt i).reconstruction.force_start = signedForce ∧
      (view.receipt i).reconstruction.force_end = signedForce := by
  have packet : view.packet i = prefixPacket ⟨i.val, by omega⟩ true (i.val != 1) := by
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases cases with value | value | value <;>
      simp only [ExecutionView.packet, prefixPackets, value, List.getElem_cons_zero,
        List.getElem_cons_succ] <;> rfl
  obtain ⟨piece, _, _, pieceMeaning, _, _, _, forceStart, forceEnd, _⟩ := view.meaning i
  have first := pieceMeaning.1
  have last := pieceMeaning.2.1
  change piece.force_start = Admission.startPhase (view.packet i) at first
  change piece.force_end = Admission.endPhase (view.packet i) at last
  rw [packet, (constant_packet_fields _ _).1] at first
  rw [packet, (constant_packet_fields _ _).2] at last
  exact ⟨forceStart.trans first, forceEnd.trans last⟩

private theorem constant_assembled_phase {owner final : free_surface.Producer}
    {remaining : free_surface.UpdateBudget} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets true) receipts final remaining}
    (view : ExecutionView execution) (length : receipts.length = 3) (start : ℝ) :
    phaseLoad view start =ᵐ[timeMeasure start (cellStart start receipts.length)] fun _ => decode signedForce := by
  have force (i : Fin receipts.length) (t : ℝ) :
      forcing (view.receipt i).reconstruction (cellStart start i.val) t = decode signedForce := by
    obtain ⟨first, last⟩ := constant_receipt_fields view length i
    simp [forcing, affine, first, last]
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne start),
    ae_restrict_of_ae (volume.ae_ne (cellStart start 1)),
    ae_restrict_of_ae (volume.ae_ne (cellStart start 2)),
    ae_restrict_of_ae (volume.ae_ne (cellStart start receipts.length))] with t ht ne0 ne1 ne2 ne3
  have lower : start < t := lt_of_le_of_ne ht.1 ne0.symm
  have upper : t < cellStart start 3 := by simpa only [length] using lt_of_le_of_ne ht.2 ne3
  by_cases first : t < cellStart start 1
  · have inside : t ∈ Ioo (cellStart start 0) (cellStart start 0 + step) := by
      simpa only [cellStart_zero, cellStart_succ] using (show t ∈ Ioo start (cellStart start 1) from ⟨lower, first⟩)
    exact (phaseLoad_cell view start ⟨0, by omega⟩ inside).trans (force _ t)
  · have afterFirst : cellStart start 1 < t := lt_of_le_of_ne (le_of_not_gt first) ne1.symm
    by_cases second : t < cellStart start 2
    · have inside : t ∈ Ioo (cellStart start 1) (cellStart start 1 + step) := by
        simpa only [show 2 = 1 + 1 from rfl, cellStart_succ] using
          (show t ∈ Ioo (cellStart start 1) (cellStart start 2) from ⟨afterFirst, second⟩)
      exact (phaseLoad_cell view start ⟨1, by omega⟩ inside).trans (force _ t)
    · have afterSecond : cellStart start 2 < t := lt_of_le_of_ne (le_of_not_gt second) ne2.symm
      have inside : t ∈ Ioo (cellStart start 2) (cellStart start 2 + step) := by
        simpa only [show 3 = 2 + 1 from rfl, cellStart_succ] using
          (show t ∈ Ioo (cellStart start 2) (cellStart start 3) from ⟨afterSecond, upper⟩)
      exact (phaseLoad_cell view start ⟨2, by omega⟩ inside).trans (force _ t)

theorem actual_ramps_are_the_assembled_load (chart : free_surface.Chart) (start : ℝ) :
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets false) receipts final remaining,
      ∃ view : ExecutionView execution, ∃ length : receipts.length = 3,
        (∀ i : Fin receipts.length, phaseLoad view start =ᵐ[cellMeasure (cellStart start i.val)]
          forcing (view.receipt i).reconstruction (cellStart start i.val)) ∧
        phaseLoad view start (cellStart start receipts.length) = 0 ∧
        Success.swap (view.packet ⟨0, by omega⟩) = true ∧
        Success.swap (view.packet ⟨1, by omega⟩) = false ∧
        Success.swap (view.packet ⟨2, by omega⟩) = true ∧
        (decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end -
          decode (view.receipt ⟨0, by omega⟩).reconstruction.force_start) 0 ≠
        (decode (view.receipt ⟨1, by omega⟩).reconstruction.force_end -
          decode (view.receipt ⟨1, by omega⟩).reconstruction.force_start) 0 ∧
        decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end 0 = 1 / 2 ^ 44 ∧
        decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end 1 = -(1 / 2 ^ 44) := by
  obtain ⟨owner, receipts, final, remaining, execution, view, length, _, _, swap0, swap1, swap2,
    _, _, _, slopes, signed0, signed1⟩ := three_signed_ramp_source_links chart start
  exact ⟨owner, receipts, final, remaining, execution, view, length,
    phaseLoad_cell_ae view start, phaseLoad_terminal view start, swap0, swap1, swap2, slopes, signed0, signed1⟩

theorem actual_signed_global_equilibrium (chart : free_surface.Chart) (start : ℝ) :
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets true) receipts final remaining,
      ∃ view : ExecutionView execution, ∃ length : receipts.length = 3,
      ∃ nonempty : 0 < receipts.length, ∃ u : ℝ → W (view.point ⟨0, nonempty⟩),
        MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
        HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
          u (referenceDerivative view nonempty start u) ∧
      ∃ U : ℝ → X (view.point ⟨0, nonempty⟩),
        ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
        (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
        ReferenceEvidence view nonempty start (localReference view nonempty u) U ∧
        0 < ‖U start‖ ∧ U (cellStart start receipts.length) = U start ∧
        announcedLoad view nonempty start (cellStart start receipts.length) = 0 ∧
        (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
          ‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
        (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
          ‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖U start - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) := by
  obtain ⟨owner, receipts, final, remaining, execution, view, length, nonempty, _, _, _, _, _, _, _⟩ :=
    three_cell_equilibrium_prefix_bound chart start
  let first : Fin receipts.length := ⟨0, nonempty⟩
  let p := view.point first
  let v := equilibriumForm (view.receipt first).reconstruction (view.parameters first)
  let u : ℝ → W p := fun _ => v
  have ordered : start < cellStart start receipts.length := by
    rw [length]
    norm_num [cellStart, step]
  have hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)) := memLp_const _
  have restoring : coupledForm p v = momentumInsert p (normalForceDual p (decode signedForce)) := by
    obtain ⟨firstForce, lastForce⟩ := constant_receipt_fields view length first
    have result := equilibrium_restoring_is_same_announced_load (view.receipt first).reconstruction
      (view.parameters first) start start (lastForce.trans firstForce.symm)
    simpa only [announcedForceDual, forcing, affine_start, firstForce] using result
  have derivativeZero : referenceDerivative view nonempty start u =ᵐ[timeMeasure start
      (cellStart start receipts.length)] fun _ => 0 := by
    filter_upwards [constant_assembled_phase view length start] with t ht
    change -coupledForm p v + momentumInsert p (normalForceDual p (phaseLoad view start t)) = 0
    rw [ht, ← restoring, neg_add_cancel]
  have weak : HasWeakTimeDerivative p start (cellStart start receipts.length)
      u (referenceDerivative view nonempty start u) :=
    HasWeakTimeDerivative.congr p (FreeSurfaceWeakEnergyRegressions.constant_weak_time_derivative p ordered v)
      Filter.EventuallyEq.rfl derivativeZero.symm
  obtain ⟨U, continuousU, aeU, evidence, post, pre⟩ := global_state_certificate view nonempty start u hu weak
  have same := continuous_representative_unique p ordered u U (fun _ => stateInclusion p v)
    continuousU continuousOn_const aeU Filter.EventuallyEq.rfl
  have initial : U start = stateInclusion p v := same ⟨le_rfl, ordered.le⟩
  have positive : 0 < ‖U start‖ := by
    rw [initial]
    apply norm_pos_iff.mpr
    intro zero
    have component := congrArg (fun x => physicalHeight p x 0) zero
    change physicalHeight p (stateInclusion p (equilibriumForm _ _)) 0 = _ at component
    rw [equilibriumForm, stateInclusion_encodeForm, encodeState_physicalHeight,
      (constant_receipt_fields view length first).1] at component
    simp only [map_zero, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, signed_force_both_phases.1] at component
    exact (ne_of_gt (mul_pos (inv_pos.mpr (FreeSurfaceStateSpace.kappa_pos p))
      (by norm_num : (0 : ℝ) < 1 / 16384))) component
  refine ⟨owner, receipts, final, remaining, execution, view, length, nonempty, u, hu, weak,
    U, continuousU, aeU, evidence, positive, ?_, ?_, post, pre⟩
  · exact (same ⟨ordered.le, le_rfl⟩).trans initial.symm
  · rw [announcedLoad, phaseLoad_terminal, map_zero]

section NullEdit

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

theorem endpoint_edit_does_not_select_the_trace (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (u : ℝ → W (view.point ⟨0, nonempty⟩))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
      u (referenceDerivative view nonempty start u)) (edited : W (view.point ⟨0, nonempty⟩)) :
    let changed := Function.update u start edited
    changed start = edited ∧ ∃ U V : ℝ → X (view.point ⟨0, nonempty⟩),
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      ContinuousOn V (Icc start (cellStart start receipts.length)) ∧
      ReferenceEvidence view nonempty start (localReference view nonempty u) U ∧
      ReferenceEvidence view nonempty start (localReference view nonempty changed) V ∧
      EqOn U V (Icc start (cellStart start receipts.length)) := by
  dsimp only
  have ae : u =ᵐ[timeMeasure start (cellStart start receipts.length)] Function.update u start edited := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne start)] with t ht
    simp only [Function.update_of_ne ht]
  have derivativeAE : referenceDerivative view nonempty start u =ᵐ[timeMeasure start
      (cellStart start receipts.length)] referenceDerivative view nonempty start (Function.update u start edited) := by
    filter_upwards [ae] with t ht
    simp only [referenceDerivative, ht]
  have changedWeak := HasWeakTimeDerivative.congr _ weak ae derivativeAE
  obtain ⟨U, cU, aeU, evidenceU⟩ := global_reference view nonempty start u hu weak
  obtain ⟨V, cV, aeV, evidenceV⟩ := global_reference view nonempty start (Function.update u start edited)
    (hu.ae_eq ae) changedWeak
  have ordered : start < cellStart start receipts.length := by
    unfold cellStart
    have positive : (0 : ℝ) < receipts.length := by exact_mod_cast nonempty
    exact lt_add_of_pos_right start (mul_pos positive (by norm_num [step]))
  have aeChanged : U =ᵐ[timeMeasure start (cellStart start receipts.length)]
      fun t => stateInclusion _ (Function.update u start edited t) := by
    filter_upwards [aeU, ae] with t ht hu
    rw [ht, hu]
  exact ⟨Function.update_self _ _ _, U, V, cU, cV, evidenceU, evidenceV,
    continuous_representative_unique _ ordered _ U V cU cV aeChanged aeV⟩

end NullEdit

theorem empty_actual_run_needs_no_physical_point (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner) (start : ℝ) :
    ∃ view : ExecutionView (Success.Executed.nil owner budget), phaseLoad view start = 0 ∧
      residualSum [] 0 = 0 ∧ kinematicSum [] 0 = 0 ∧ internalJumpSum [] 0 = 0 ∧ allJumpSum [] 0 = 0 := by
  obtain ⟨view⟩ := execution_view (.nil owner budget) invariant True.intro (by simp)
  exact ⟨view, (empty_global_source (.nil owner budget) view start 0).2.2.2⟩

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ {first second : Point} (same : first = second),
    W first ≃ₗᵢ[ℝ] W second :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.formTransport

example : ∀ {first second : Point} (same : first = second) (w : W second),
    stateTransport same (stateInclusion first ((formTransport same).symm w)) = stateInclusion second w :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.transport_inclusion_symm

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start t : ℝ),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ) (i : Fin receipts.length)
    {t : ℝ} (inside : t ∈ Ioo (cellStart start i.val) (cellStart start i.val + step)),
    phaseLoad view start t = forcing (view.receipt i).reconstruction (cellStart start i.val) t :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_cell

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ) (i : Fin receipts.length),
    phaseLoad view start =ᵐ[cellMeasure (cellStart start i.val)]
      forcing (view.receipt i).reconstruction (cellStart start i.val) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_cell_ae

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ),
    MemLp (phaseLoad view start) 2 (timeMeasure start (cellStart start receipts.length)) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_memLp

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ),
    phaseLoad view start (cellStart start receipts.length) = 0 :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_terminal

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start t : ℝ),
    StrongDual ℝ (V (view.point ⟨0, nonempty⟩)) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ),
    MemLp (announcedLoad view nonempty start) 2 (timeMeasure start (cellStart start receipts.length)) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad_memLp

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (i : Fin receipts.length),
    announcedLoad view nonempty start =ᵐ[cellMeasure (cellStart start i.val)]
      (fun t => normalForceDual (view.point ⟨0, nonempty⟩)
        (forcing (view.receipt i).reconstruction (cellStart start i.val) t)) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad_cell_ae

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (u : ℝ → W (view.point ⟨0, nonempty⟩)) (t : ℝ),
    StrongDual ℝ (W (view.point ⟨0, nonempty⟩)) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.referenceDerivative

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (u : ℝ → W (view.point ⟨0, nonempty⟩))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length))),
    MemLp (referenceDerivative view nonempty start u) 2 (timeMeasure start (cellStart start receipts.length)) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.referenceDerivative_memLp

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (u : ℝ → W (view.point ⟨0, nonempty⟩)) (i : Fin receipts.length) (t : ℝ),
    W (view.point i) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.localReference

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (u : ℝ → W (view.point ⟨0, nonempty⟩))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
      u (referenceDerivative view nonempty start u)),
    ∃ U : ℝ → X (view.point ⟨0, nonempty⟩),
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
      ReferenceEvidence view nonempty start (localReference view nonempty u) U :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.global_reference

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (u : ℝ → W (view.point ⟨0, nonempty⟩))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
      u (referenceDerivative view nonempty start u)),
    ∃ U : ℝ → X (view.point ⟨0, nonempty⟩),
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
      ReferenceEvidence view nonempty start (localReference view nonempty u) U ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖U t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖U t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖U start - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.global_state_certificate

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget [] receipts final remaining)
    (view : ExecutionView execution) (start : ℝ) (count : ℕ),
    receipts = [] ∧ final = owner ∧ remaining = budget ∧ phaseLoad view start = 0 ∧
      residualSum receipts count = 0 ∧ kinematicSum receipts count = 0 ∧
        internalJumpSum receipts count = 0 ∧ allJumpSum receipts count = 0 :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificate.empty_global_source

example : ∀ (chart : free_surface.Chart) (start : ℝ),
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets false) receipts final remaining,
      ∃ view : ExecutionView execution, ∃ length : receipts.length = 3,
        (∀ i : Fin receipts.length, phaseLoad view start =ᵐ[cellMeasure (cellStart start i.val)]
          forcing (view.receipt i).reconstruction (cellStart start i.val)) ∧
        phaseLoad view start (cellStart start receipts.length) = 0 ∧
        Success.swap (view.packet ⟨0, by omega⟩) = true ∧
        Success.swap (view.packet ⟨1, by omega⟩) = false ∧
        Success.swap (view.packet ⟨2, by omega⟩) = true ∧
        (decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end -
          decode (view.receipt ⟨0, by omega⟩).reconstruction.force_start) 0 ≠
        (decode (view.receipt ⟨1, by omega⟩).reconstruction.force_end -
          decode (view.receipt ⟨1, by omega⟩).reconstruction.force_start) 0 ∧
        decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end 0 = 1 / 2 ^ 44 ∧
        decode (view.receipt ⟨0, by omega⟩).reconstruction.force_end 1 = -(1 / 2 ^ 44) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.actual_ramps_are_the_assembled_load

example : ∀ (chart : free_surface.Chart) (start : ℝ),
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets true) receipts final remaining,
      ∃ view : ExecutionView execution, ∃ length : receipts.length = 3,
      ∃ nonempty : 0 < receipts.length, ∃ u : ℝ → W (view.point ⟨0, nonempty⟩),
        MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
        HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
          u (referenceDerivative view nonempty start u) ∧
      ∃ U : ℝ → X (view.point ⟨0, nonempty⟩),
        ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
        (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
        ReferenceEvidence view nonempty start (localReference view nonempty u) U ∧
        0 < ‖U start‖ ∧ U (cellStart start receipts.length) = U start ∧
        announcedLoad view nonempty start (cellStart start receipts.length) = 0 ∧
        (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
          ‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
        (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
          ‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖U start - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.actual_signed_global_equilibrium

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (u : ℝ → W (view.point ⟨0, nonempty⟩))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
      u (referenceDerivative view nonempty start u)) (edited : W (view.point ⟨0, nonempty⟩)),
    let changed := Function.update u start edited
    changed start = edited ∧ ∃ U V : ℝ → X (view.point ⟨0, nonempty⟩),
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      ContinuousOn V (Icc start (cellStart start receipts.length)) ∧
      ReferenceEvidence view nonempty start (localReference view nonempty u) U ∧
      ReferenceEvidence view nonempty start (localReference view nonempty changed) V ∧
      EqOn U V (Icc start (cellStart start receipts.length)) :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.endpoint_edit_does_not_select_the_trace

example : ∀ (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner) (start : ℝ),
    ∃ view : ExecutionView (Success.Executed.nil owner budget), phaseLoad view start = 0 ∧
      residualSum [] 0 = 0 ∧ kinematicSum [] 0 = 0 ∧ internalJumpSum [] 0 = 0 ∧ allJumpSum [] 0 = 0 :=
  @Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.empty_actual_run_needs_no_physical_point

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.formTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.formTransport

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.transport_inclusion_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.transport_inclusion_symm

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_cell

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_cell_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_cell_ae

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.phaseLoad_terminal

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad_cell_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.announcedLoad_cell_ae

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.referenceDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.referenceDerivative

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.referenceDerivative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.referenceDerivative_memLp

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.localReference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.localReference

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.global_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.global_reference

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.global_state_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.global_state_certificate

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificate.empty_global_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificate.empty_global_source

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.actual_ramps_are_the_assembled_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.actual_ramps_are_the_assembled_load

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.actual_signed_global_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.actual_signed_global_equilibrium

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.endpoint_edit_does_not_select_the_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.endpoint_edit_does_not_select_the_trace

/-- info: 'Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.empty_actual_run_needs_no_physical_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions.empty_actual_run_needs_no_physical_point
