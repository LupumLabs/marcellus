import Navier.Semantics.FreeSurfaceSourceLoadComparison
import Navier.Semantics.FreeSurfaceEvolutionResolventRegressions
import Navier.Semantics.FreeSurfaceSourceChargesRegressions

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceCellCertificate
  FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate FreeSurfaceSourceCell FreeSurfaceSourceCharges
  FreeSurfaceSourceReconstruction FreeSurfaceSourcePrefix FreeSurfaceSourceGlobalCertificate
  FreeSurfaceSourceReferenceExistence FreeSurfaceSourceLoadComparison FreeSurfaceEvolutionWeakSolution
  FreeSurfaceEvolutionResolventRegressions FreeSurfaceSourceChargesRegressions
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem fixture_byte (event : Bool) (index : ℕ) (inside : index < 128) :
    Admission.byteWord (signedPacket event) index =
      AdmissionRegressions.frame signedPayload (if event then 1#u8 else 0#u8) index := by
  unfold Admission.byteWord signedPacket AdmissionRegressions.packet AdmissionRegressions.packetBytes
  rw [getElem!_pos _ index (by simpa using inside)]
  simp only [List.getElem_ofFn]

private theorem fixture_start (event : Bool) : Admission.startPhase (signedPacket event) = signedForce := by
  apply Success.phase_eq
  intro i
  fin_cases i <;>
    apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.startPhase, signedForce, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      fixture_byte, AdmissionRegressions.frame, signedPayload]

private theorem fixture_end (event : Bool) : Admission.endPhase (signedPacket event) = signedForce := by
  apply Success.phase_eq
  intro i
  fin_cases i <;>
    apply UScalar.eq_of_val_eq <;>
    norm_num [Evolution.phaseWord, Admission.endPhase, signedForce, Array.make,
      Admission.wordLE_value, Admission.littleEndian, Finset.sum_range_succ,
      fixture_byte, AdmissionRegressions.frame, signedPayload]

private theorem fixture_amplitude : Admission.AmplitudeAdmitted signedForce := by
  norm_num [Admission.AmplitudeAdmitted, Admission.phaseNormSquared, Admission.phaseWord,
    signedForce, Array.make, Word.wordValue]

private theorem fixture_admitted (event : Bool) :
    Admission.PacketAdmitted (signedPacket event) 0#u16 signedForce := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · simp [signedPacket, AdmissionRegressions.packet, AdmissionRegressions.packetBytes]
  · constructor
    · intro index inside
      rw [fixture_byte _ _ (by omega)]
      simp only [AdmissionRegressions.frame, if_pos inside]
    · norm_num [fixture_byte, AdmissionRegressions.frame]
  · norm_num [Admission.littleEndian, Finset.sum_range_succ, fixture_byte, AdmissionRegressions.frame]
  · cases event <;> norm_num [fixture_byte, AdmissionRegressions.frame]
  · intro index lower upper
    rw [fixture_byte _ _ upper]
    simp [AdmissionRegressions.frame, signedPayload, show ¬index < 8 by omega,
      show index ≠ 10 by omega, show index ≠ 11 by omega, show ¬index < 12 by omega,
      show index ≠ 15 by omega, show index ≠ 31 by omega,
      show index ≠ 23 by omega, show index ≠ 39 by omega, show ¬index < 28 by omega,
      show ¬index < 44 by omega]
  · rw [Admission.Continuous, fixture_start]
    exact ⟨rfl, rfl⟩
  · rw [fixture_start]
    exact fixture_amplitude
  · rw [fixture_end]
    exact fixture_amplitude
  · rw [fixture_start, fixture_end]
    norm_num [Admission.SlewAdmitted, Admission.differenceNormSquared, Admission.phaseWord,
      signedForce, Array.make]

private theorem fixture_swap (event : Bool) : Success.swap (signedPacket event) = event := by
  cases event <;> norm_num [Success.swap, fixture_byte, AdmissionRegressions.frame]

private theorem unit_ratios : Admission.RatiosAdmitted (AdmissionRegressions.uniformRatios 1#u32 1#u32) := by
  intro index inside
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Admission.RatioAdmitted, Admission.numerator, Admission.denominator,
      Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

private theorem signed_singleton (chart : free_surface.Chart) (event : Bool) :
    ∃ owner receipt after remaining,
      ∃ execution : Success.Executed owner ⟨1#u32⟩ [signedPacket event] [receipt] after remaining,
      ∃ _view : ExecutionView execution,
        free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ =
          ok (.Ok receipt, after, remaining) ∧
        receipt.reconstruction.old_chart = chart ∧
        receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 0 = 1 / 16384 ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 1 = -(1 / 16384) := by
  obtain ⟨parameters, parameterCall, _⟩ := Admission.parameters_total _ unit_ratios
  have ball : Evolution.QBall parameters signedForce AdmissionRegressions.zeroPhase := by
    norm_num [Evolution.QBall, Evolution.qNumerator, Evolution.phaseWord, signedForce,
      AdmissionRegressions.zeroPhase, Array.make, Word.wordValue]
    nlinarith [sq_nonneg (parameters.kappa_denominator.val : ℤ)]
  let initial : free_surface.InitialCore := ⟨chart, AdmissionRegressions.zeroPhase, signedForce⟩
  obtain ⟨ledger, constructor, invariant, ledgerCall⟩ := Success.constructor_total parameters initial
    (Success.parameters_of_constructor _ _ parameterCall) fixture_amplitude ball
  let owner : free_surface.Producer := ⟨parameters, initial, initial, ledger, 0#u16⟩
  have history := SuccessWindow.new_events ledger ledgerCall
  have window : (SuccessWindow.events owner.ledger).tail.sum + (Success.swap (signedPacket event)).toNat ≤ 4 := by
    simp only [owner, history, List.tail_replicate, List.sum_replicate, fixture_swap]
    cases event <;> norm_num
  obtain ⟨receipt, after, remaining, actual, _, _, _, _, _, _, _, meaning⟩ :=
    Success.step_total owner (signedPacket event) ⟨1#u32⟩ invariant (fixture_admitted event) (by norm_num) window
  let execution : Success.Executed owner ⟨1#u32⟩ [signedPacket event] [receipt] after remaining :=
    .cons actual meaning (.nil after remaining)
  have legal : Success.LegalPrefix owner.sequence owner.current.force
      (SuccessWindow.events owner.ledger) [signedPacket event] := by
    refine ⟨fixture_admitted event, ?_, True.intro⟩
    simpa only [Success.nextEvents, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] using window
  obtain ⟨view⟩ := execution_view execution invariant legal (by norm_num)
  have fields : receipt.reconstruction.old_chart = chart ∧
      receipt.reconstruction.eta_start = AdmissionRegressions.zeroPhase ∧
      receipt.reconstruction.force_start = signedForce := by
    obtain ⟨piece, _, _, pieceMeaning, _, _, etaStart, forceStart, _, oldChart, _⟩ := meaning
    exact ⟨oldChart, etaStart, forceStart.trans (pieceMeaning.1.trans (fixture_start event))⟩
  have transition := receipt_chart_transition owner _ receipt meaning
  rw [fixture_swap, fields.1] at transition
  have coefficient := signed_joint_boundary_coefficient receipt.reconstruction.parameters
  rw [← fields.2.1, ← fields.2.2] at coefficient
  exact ⟨owner, receipt, after, remaining, execution, view, actual,
    fields.1, transition, coefficient.1, coefficient.2.1⟩

private theorem offset_mismatch (p : Point) (f : ℝ → StrongDual ℝ (V p))
    (offset : StrongDual ℝ (V p)) (start t : ℝ) :
    (∫ x in start..t, ‖f x - (f x + offset)‖ ^ 2) = (t - start) * ‖offset‖ ^ 2 := by
  simp only [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  rw [intervalIntegral.integral_const, smul_eq_mul]

section Execution

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

theorem announced_load_recovers_both_closed_endpoints (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (initial : X (view.point ⟨0, nonempty⟩)) :
    ∃ (v : ℝ → W (view.point ⟨0, nonempty⟩)) (V : ℝ → X (view.point ⟨0, nonempty⟩)),
      MemLp v 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length) v
        (evolutionRhs _ (announcedLoad view nonempty start) v) ∧
      ContinuousOn V (Icc start (cellStart start receipts.length)) ∧
      (V =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (v t)) ∧
      V start = initial ∧
      ∀ i : Fin receipts.length, ∀ t ∈ ({cellStart start i.val, cellStart start i.val + step} : Set ℝ),
        (‖V t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
        (‖V t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) := by
  obtain ⟨v, V, hv, weak, continuous, ae, atInitial, post, pre⟩ :=
    external_source_certificate_exists view nonempty start (announcedLoad view nonempty start)
      (announcedLoad_memLp view nonempty start) initial
  refine ⟨v, V, hv, weak, continuous, ae, atInitial, ?_⟩
  intro i t endpoint
  have inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step) := by
    simp only [mem_insert_iff, mem_singleton_iff] at endpoint
    rcases endpoint with rfl | rfl
    · exact ⟨le_rfl, le_add_of_nonneg_right (by norm_num [step])⟩
    · exact ⟨le_add_of_nonneg_right (by norm_num [step]), le_rfl⟩
  constructor
  · simpa only [sub_self, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num,
      intervalIntegral.integral_zero, mul_zero, Real.sqrt_zero, add_zero] using post i t inside
  · simpa only [sub_self, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num,
      intervalIntegral.integral_zero, mul_zero, Real.sqrt_zero, add_zero] using pre i t inside

theorem external_initial_outside_form_range (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length))) :
    ∃ initial : X (view.point ⟨0, nonempty⟩),
      (∀ w : W (view.point ⟨0, nonempty⟩), stateInclusion _ w ≠ initial) ∧
      ∃ (v : ℝ → W (view.point ⟨0, nonempty⟩)) (V : ℝ → X (view.point ⟨0, nonempty⟩)),
        MemLp v 2 (timeMeasure start (cellStart start receipts.length)) ∧
        HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
          (cellStart start receipts.length) v (evolutionRhs _ external v) ∧
        ContinuousOn V (Icc start (cellStart start receipts.length)) ∧
        (V =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (v t)) ∧
        V start = initial := by
  have proper := stateInclusion_not_surjective (view.point ⟨0, nonempty⟩)
  simp only [Function.Surjective, not_forall, not_exists] at proper
  obtain ⟨initial, outside⟩ := proper
  obtain ⟨v, V, hv, weak, continuous, ae, atInitial, _, _⟩ :=
    external_source_certificate_exists view nonempty start external hf initial
  exact ⟨initial, outside, v, V, hv, weak, continuous, ae, atInitial⟩

end Execution

theorem actual_signed_chart_with_positive_external_mismatch
    (chart : free_surface.Chart) (event : Bool) (start : ℝ) :
    ∃ owner receipt after remaining,
      ∃ execution : Success.Executed owner ⟨1#u32⟩ [signedPacket event] [receipt] after remaining,
      ∃ view : ExecutionView execution,
        free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ =
          ok (.Ok receipt, after, remaining) ∧
        receipt.reconstruction.old_chart = chart ∧
        receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 0 = 1 / 16384 ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 1 = -(1 / 16384) ∧
        let p := view.point ⟨0, Nat.zero_lt_succ 0⟩
        let offset := normalForceDual p (FreeSurfacePhysical.kappa p.1 • signedHeight)
        let external : ℝ → StrongDual ℝ (V p) :=
          fun t => announcedLoad view (Nat.zero_lt_succ 0) start t + offset
        offset ≠ 0 ∧
        (∀ t : ℝ, (∫ x in start..t, ‖announcedLoad view (Nat.zero_lt_succ 0) start x - external x‖ ^ 2) =
          (t - start) * ‖offset‖ ^ 2) ∧
        0 < ∫ x in start..(start + step), ‖announcedLoad view (Nat.zero_lt_succ 0) start x - external x‖ ^ 2 ∧
        ∀ initial : X p, ∃ (v : ℝ → W p) (V : ℝ → X p),
          MemLp v 2 (timeMeasure start (cellStart start [receipt].length)) ∧
          HasWeakTimeDerivative p start (cellStart start [receipt].length) v (evolutionRhs p external v) ∧
          ContinuousOn V (Icc start (cellStart start [receipt].length)) ∧
          (V =ᵐ[timeMeasure start (cellStart start [receipt].length)] fun t => stateInclusion p (v t)) ∧
          V start = initial ∧
          ∀ t ∈ Icc start (start + step),
            (‖V t - prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ t‖ ≤
              Real.sqrt (‖initial - prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ start‖ ^ 2 +
                (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                  (receipt.charge.kinematic.val : ℝ) / 2 ^ 64 +
                    Real.sqrt ((1 / 2 : ℝ) * ((t - start) * ‖offset‖ ^ 2))) ∧
            (‖V t - prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ t‖ ≤
              Real.sqrt (‖initial - prefixOldBoundary view (Nat.zero_lt_succ 0) ⟨0, Nat.zero_lt_succ 0⟩‖ ^ 2 +
                (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                  ((receipt.charge.kinematic.val : ℝ) + receipt.charge.jump.val) / 2 ^ 64 +
                    Real.sqrt ((1 / 2 : ℝ) * ((t - start) * ‖offset‖ ^ 2))) := by
  obtain ⟨owner, receipt, after, remaining, execution, view, call, old, new, positive, negative⟩ :=
    signed_singleton chart event
  refine ⟨owner, receipt, after, remaining, execution, view, call, old, new, positive, negative, ?_⟩
  dsimp only
  let p := view.point ⟨0, Nat.zero_lt_succ 0⟩
  let offset := normalForceDual p (FreeSurfacePhysical.kappa p.1 • signedHeight)
  let external : ℝ → StrongDual ℝ (V p) := fun t => announcedLoad view (Nat.zero_lt_succ 0) start t + offset
  have nonzero : offset ≠ 0 := (signed_joint_physical_load_is_nonzero p).1
  have exactMismatch := offset_mismatch p (announcedLoad view (Nat.zero_lt_succ 0) start) offset start
  refine ⟨nonzero, exactMismatch, ?_, ?_⟩
  · rw [exactMismatch]
    exact mul_pos (by norm_num [step]) (sq_pos_of_pos (norm_pos_iff.mpr nonzero))
  · intro initial
    have hf : MemLp external 2 (timeMeasure start (cellStart start [receipt].length)) :=
      (announcedLoad_memLp view (Nat.zero_lt_succ 0) start).add (memLp_const offset)
    obtain ⟨v, V, hv, weak, continuous, ae, atInitial, post, pre⟩ :=
      external_source_certificate_exists view (Nat.zero_lt_succ 0) start external hf initial
    refine ⟨v, V, hv, weak, continuous, ae, atInitial, ?_⟩
    intro t inside
    have cellInside : t ∈ Icc (cellStart start 0) (cellStart start 0 + step) := by
      simpa only [cellStart_zero] using inside
    have post := post ⟨0, Nat.zero_lt_succ 0⟩ t cellInside
    have pre := pre ⟨0, Nat.zero_lt_succ 0⟩ t cellInside
    rw [exactMismatch] at post pre
    constructor
    · simpa only [residualSum, kinematicSum, internalJumpSum, List.take_succ_cons,
        List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.cast_zero, add_zero] using post
    · simpa only [residualSum, kinematicSum, allJumpSum, List.take_succ_cons,
        List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.cast_zero, add_zero] using pre

theorem empty_execution_needs_no_external_carrier (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner) (start : ℝ) :
    ∃ view : ExecutionView (Success.Executed.nil owner budget),
      phaseLoad view start = 0 ∧ residualSum [] 0 = 0 ∧ kinematicSum [] 0 = 0 ∧
        internalJumpSum [] 0 = 0 ∧ allJumpSum [] 0 = 0 := by
  obtain ⟨view⟩ := execution_view (.nil owner budget) invariant True.intro (by simp)
  exact ⟨view, (empty_source_history (.nil owner budget) view start 0).2.2.2⟩

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (v : ℝ → W (view.point ⟨0, nonempty⟩)) (V : ℝ → X (view.point ⟨0, nonempty⟩))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (hv : MemLp v 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
      (cellStart start receipts.length) v (evolutionRhs _ external v))
    (continuous : ContinuousOn V (Icc start (cellStart start receipts.length)))
    (ae : V =ᵐ[timeMeasure start (cellStart start receipts.length)]
      fun t => stateInclusion _ (v t)),
    (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖V t - prefixSource view nonempty start i t‖ ≤
        Real.sqrt (‖V start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
          (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
            ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64 +
              Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
                ‖announcedLoad view nonempty start x - external x‖ ^ 2)) ∧
    (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖V t - prefixSource view nonempty start i t‖ ≤
        Real.sqrt (‖V start - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
          (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
            ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64 +
              Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
                ‖announcedLoad view nonempty start x - external x‖ ^ 2)) :=
  @Navier.Semantics.FreeSurfaceSourceLoadComparison.external_source_certificate

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩)),
    ∃ (v : ℝ → W (view.point ⟨0, nonempty⟩))
      (V : ℝ → X (view.point ⟨0, nonempty⟩)),
      MemLp v 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
        (cellStart start receipts.length) v (evolutionRhs _ external v) ∧
      ContinuousOn V (Icc start (cellStart start receipts.length)) ∧
      (V =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (v t)) ∧
      V start = initial ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖V t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64 +
                Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
                  ‖announcedLoad view nonempty start x - external x‖ ^ 2)) ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖V t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64 +
                Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
                  ‖announcedLoad view nonempty start x - external x‖ ^ 2)) :=
  @Navier.Semantics.FreeSurfaceSourceLoadComparison.external_source_certificate_exists

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (initial : X (view.point ⟨0, nonempty⟩)),
    ∃ (v : ℝ → W (view.point ⟨0, nonempty⟩)) (V : ℝ → X (view.point ⟨0, nonempty⟩)),
      MemLp v 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length) v
        (evolutionRhs _ (announcedLoad view nonempty start) v) ∧
      ContinuousOn V (Icc start (cellStart start receipts.length)) ∧
      (V =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (v t)) ∧
      V start = initial ∧
      ∀ i : Fin receipts.length, ∀ t ∈ ({cellStart start i.val, cellStart start i.val + step} : Set ℝ),
        (‖V t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
        (‖V t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) :=
  @Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.announced_load_recovers_both_closed_endpoints

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length))),
    ∃ initial : X (view.point ⟨0, nonempty⟩),
      (∀ w : W (view.point ⟨0, nonempty⟩), stateInclusion _ w ≠ initial) ∧
      ∃ (v : ℝ → W (view.point ⟨0, nonempty⟩)) (V : ℝ → X (view.point ⟨0, nonempty⟩)),
        MemLp v 2 (timeMeasure start (cellStart start receipts.length)) ∧
        HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
          (cellStart start receipts.length) v (evolutionRhs _ external v) ∧
        ContinuousOn V (Icc start (cellStart start receipts.length)) ∧
        (V =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (v t)) ∧
        V start = initial :=
  @Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.external_initial_outside_form_range

example : ∀ (chart : free_surface.Chart) (event : Bool) (start : ℝ),
    ∃ owner receipt after remaining,
      ∃ execution : Success.Executed owner ⟨1#u32⟩ [signedPacket event] [receipt] after remaining,
      ∃ view : ExecutionView execution,
        free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ =
          ok (.Ok receipt, after, remaining) ∧
        receipt.reconstruction.old_chart = chart ∧
        receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 0 = 1 / 16384 ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 1 = -(1 / 16384) ∧
        let p := view.point ⟨0, Nat.zero_lt_succ 0⟩
        let offset := normalForceDual p (FreeSurfacePhysical.kappa p.1 • signedHeight)
        let external : ℝ → StrongDual ℝ (V p) :=
          fun t => announcedLoad view (Nat.zero_lt_succ 0) start t + offset
        offset ≠ 0 ∧
        (∀ t : ℝ, (∫ x in start..t, ‖announcedLoad view (Nat.zero_lt_succ 0) start x - external x‖ ^ 2) =
          (t - start) * ‖offset‖ ^ 2) ∧
        0 < ∫ x in start..(start + step), ‖announcedLoad view (Nat.zero_lt_succ 0) start x - external x‖ ^ 2 ∧
        ∀ initial : X p, ∃ (v : ℝ → W p) (V : ℝ → X p),
          MemLp v 2 (timeMeasure start (cellStart start [receipt].length)) ∧
          HasWeakTimeDerivative p start (cellStart start [receipt].length) v (evolutionRhs p external v) ∧
          ContinuousOn V (Icc start (cellStart start [receipt].length)) ∧
          (V =ᵐ[timeMeasure start (cellStart start [receipt].length)] fun t => stateInclusion p (v t)) ∧
          V start = initial ∧
          ∀ t ∈ Icc start (start + step),
            (‖V t - prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ t‖ ≤
              Real.sqrt (‖initial - prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ start‖ ^ 2 +
                (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                  (receipt.charge.kinematic.val : ℝ) / 2 ^ 64 +
                    Real.sqrt ((1 / 2 : ℝ) * ((t - start) * ‖offset‖ ^ 2))) ∧
            (‖V t - prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ t‖ ≤
              Real.sqrt (‖initial - prefixOldBoundary view (Nat.zero_lt_succ 0) ⟨0, Nat.zero_lt_succ 0⟩‖ ^ 2 +
                (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                  ((receipt.charge.kinematic.val : ℝ) + receipt.charge.jump.val) / 2 ^ 64 +
                    Real.sqrt ((1 / 2 : ℝ) * ((t - start) * ‖offset‖ ^ 2))) :=
  @Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.actual_signed_chart_with_positive_external_mismatch

example : ∀ (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner) (start : ℝ),
    ∃ view : ExecutionView (Success.Executed.nil owner budget),
      phaseLoad view start = 0 ∧ residualSum [] 0 = 0 ∧ kinematicSum [] 0 = 0 ∧
        internalJumpSum [] 0 = 0 ∧ allJumpSum [] 0 = 0 :=
  @Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.empty_execution_needs_no_external_carrier

end PublicStatementGuards

end

end Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions

/-- info: 'Navier.Semantics.FreeSurfaceSourceLoadComparison.external_source_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceLoadComparison.external_source_certificate

/-- info: 'Navier.Semantics.FreeSurfaceSourceLoadComparison.external_source_certificate_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceLoadComparison.external_source_certificate_exists

/-- info: 'Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.announced_load_recovers_both_closed_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.announced_load_recovers_both_closed_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.external_initial_outside_form_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.external_initial_outside_form_range

/-- info: 'Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.actual_signed_chart_with_positive_external_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.actual_signed_chart_with_positive_external_mismatch

/-- info: 'Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.empty_execution_needs_no_external_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions.empty_execution_needs_no_external_carrier
