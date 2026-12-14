import Navier.Semantics.FreeSurfaceSourceReferenceExistence
import Navier.Semantics.FreeSurfaceSourceGlobalCertificateRegressions

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceCellCertificate
  FreeSurfacePolynomial
  FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate FreeSurfaceSourceCell
  FreeSurfaceSourceReconstruction FreeSurfaceSourcePrefix FreeSurfaceSourceGlobalCertificate
  FreeSurfaceSourcePrefixRegressions FreeSurfaceSourceReferenceExistence
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

private theorem force_dual_nonzero (p : Point) (f : PhaseVector) (nonzero : f ≠ 0) :
    normalForceDual p f ≠ 0 := by
  intro zero
  have tested := congrArg (fun L => L (chartLift p .Cubic f)) zero
  change inner ℝ f (normalTrace p (inclusion p (chartLift p .Cubic f))) = 0 at tested
  rw [chartLift_normalTrace, inner_smul_right, real_inner_self_eq_norm_sq] at tested
  have positive : (0 : ℝ) < beta (Meaning.semanticWords .Cubic) := by
    norm_num [Meaning.semanticWords, cubic_beta]
  exact (mul_pos positive (sq_pos_of_pos (norm_pos_iff.mpr nonzero))).ne' tested

section Execution

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

private theorem first_cell_nonzero_load (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (nonzero : decode (view.receipt ⟨0, nonempty⟩).reconstruction.force_end ≠ 0) :
    ∃ t ∈ Ioo start (cellStart start receipts.length), announcedLoad view nonempty start t ≠ 0 := by
  classical
  let first : Fin receipts.length := ⟨0, nonempty⟩
  let p := view.point first
  have ordered : start < start + step := by norm_num [step]
  have end_le : start + step ≤ cellStart start receipts.length := by
    simpa [cellStart] using
      cellStart_mono start (show 1 ≤ receipts.length by omega)
  by_contra none
  push Not at none
  have zero_ae : (fun t => normalForceDual p (forcing (view.receipt first).reconstruction start t))
      =ᵐ[cellMeasure start] fun _ => 0 := by
    have aligned := announcedLoad_cell_ae view nonempty start first
    simp only [first, cellStart_zero] at aligned
    filter_upwards [aligned, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne start),
      ae_restrict_of_ae (volume.ae_ne (start + step))] with t alignment inside left right
    have interior : t ∈ Ioo start (start + step) :=
      ⟨lt_of_le_of_ne inside.1 left.symm, lt_of_le_of_ne inside.2 right⟩
    exact alignment.symm.trans (none t ⟨interior.1, interior.2.trans_le end_le⟩)
  have continuous_load : Continuous
      (fun t => normalForceDual p (forcing (view.receipt first).reconstruction start t)) :=
    (normalForceDual p).continuous.comp (affine_continuous _ _ _)
  have same := Measure.eqOn_Icc_of_ae_eq volume ordered.ne zero_ae
    continuous_load.continuousOn continuousOn_const
  have at_end := same ⟨ordered.le, le_rfl⟩
  change normalForceDual p (forcing (view.receipt first).reconstruction start (start + step)) = 0 at at_end
  rw [forcing, affine_end] at at_end
  exact force_dual_nonzero p _ nonzero at_end

theorem source_initial_outside_form_range (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) :
    ∃ initial : X (view.point ⟨0, nonempty⟩),
      (∀ w : W (view.point ⟨0, nonempty⟩), stateInclusion _ w ≠ initial) ∧
      ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
        (U : ℝ → X (view.point ⟨0, nonempty⟩)),
        MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
        HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
          (cellStart start receipts.length) u (referenceDerivative view nonempty start u) ∧
        ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
        (U =ᵐ[timeMeasure start (cellStart start receipts.length)]
          fun t => stateInclusion _ (u t)) ∧ U start = initial ∧
        ReferenceEvidence view nonempty start (localReference view nonempty u) U := by
  have proper := stateInclusion_not_surjective (view.point ⟨0, nonempty⟩)
  simp only [Function.Surjective, not_forall, not_exists] at proper
  obtain ⟨initial, outside⟩ := proper
  exact ⟨initial, outside, source_reference_exists view nonempty start initial⟩

theorem both_initial_conventions_at_cell_endpoints (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (initial : X (view.point ⟨0, nonempty⟩)) :
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
      (U : ℝ → X (view.point ⟨0, nonempty⟩)),
      ReferenceEvidence view nonempty start (localReference view nonempty u) U ∧ U start = initial ∧
      ∀ i : Fin receipts.length,
        ∀ t ∈ ({cellStart start i.val, cellStart start i.val + step} : Set ℝ),
          (‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
          (‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) := by
  obtain ⟨u, U, _, _, _, _, atInitial, evidence, post, pre⟩ :=
    source_state_certificate_exists view nonempty start initial
  refine ⟨u, U, evidence, atInitial, ?_⟩
  intro i t endpoint
  have inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step) := by
    simp only [mem_insert_iff, mem_singleton_iff] at endpoint
    rcases endpoint with rfl | rfl
    · exact ⟨le_rfl, le_add_of_nonneg_right (by norm_num [step])⟩
    · exact ⟨le_add_of_nonneg_right (by norm_num [step]), le_rfl⟩
  exact ⟨post i t inside, pre i t inside⟩

end Execution

theorem actual_signed_ramps_have_constructed_reference (chart : free_surface.Chart) (start : ℝ) :
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets false) receipts final remaining,
      ∃ view : ExecutionView execution, receipts.length = 3 ∧
      ∃ nonempty : 0 < receipts.length,
        (∃ t ∈ Ioo start (cellStart start receipts.length), announcedLoad view nonempty start t ≠ 0) ∧
        ∀ initial : X (view.point ⟨0, nonempty⟩),
          ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
            (U : ℝ → X (view.point ⟨0, nonempty⟩)),
            MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
            HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
              (cellStart start receipts.length) u (referenceDerivative view nonempty start u) ∧
            ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
            (U =ᵐ[timeMeasure start (cellStart start receipts.length)]
              fun t => stateInclusion _ (u t)) ∧ U start = initial ∧
            ReferenceEvidence view nonempty start (localReference view nonempty u) U := by
  obtain ⟨owner, receipts, final, remaining, execution, view, length,
    _, _, _, _, _, _, _, _, _, signed0, _⟩ := three_signed_ramp_source_links chart start
  have nonempty : 0 < receipts.length := by omega
  have force_nonzero : decode (view.receipt ⟨0, nonempty⟩).reconstruction.force_end ≠ 0 := by
    intro zero
    have component := congrArg (fun f => f 0) zero
    rw [signed0] at component
    norm_num at component
  exact ⟨owner, receipts, final, remaining, execution, view, length, nonempty,
    first_cell_nonzero_load view nonempty start force_nonzero,
    source_reference_exists view nonempty start⟩

theorem empty_actual_history_needs_no_point (owner : free_surface.Producer)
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
    (initial : X (view.point ⟨0, nonempty⟩)),
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
      (U : ℝ → X (view.point ⟨0, nonempty⟩)),
      MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
        (cellStart start receipts.length) u (referenceDerivative view nonempty start u) ∧
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)]
        fun t => stateInclusion _ (u t)) ∧ U start = initial ∧
      ReferenceEvidence view nonempty start (localReference view nonempty u) U :=
  @Navier.Semantics.FreeSurfaceSourceReferenceExistence.source_reference_exists

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (initial : X (view.point ⟨0, nonempty⟩)),
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
      (U : ℝ → X (view.point ⟨0, nonempty⟩)),
      MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
        (cellStart start receipts.length) u (referenceDerivative view nonempty start u) ∧
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)]
        fun t => stateInclusion _ (u t)) ∧ U start = initial ∧
      ReferenceEvidence view nonempty start (localReference view nonempty u) U ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖U t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖U t - prefixSource view nonempty start i t‖ ≤
          Real.sqrt (‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
            (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
              ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) :=
  @Navier.Semantics.FreeSurfaceSourceReferenceExistence.source_state_certificate_exists

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget [] receipts final remaining)
    (view : ExecutionView execution) (start : ℝ) (count : ℕ),
    receipts = [] ∧ final = owner ∧ remaining = budget ∧ phaseLoad view start = 0 ∧
      residualSum receipts count = 0 ∧ kinematicSum receipts count = 0 ∧
        internalJumpSum receipts count = 0 ∧ allJumpSum receipts count = 0 :=
  @Navier.Semantics.FreeSurfaceSourceReferenceExistence.empty_source_history

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ),
    ∃ initial : X (view.point ⟨0, nonempty⟩),
      (∀ w : W (view.point ⟨0, nonempty⟩), stateInclusion _ w ≠ initial) ∧
      ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
        (U : ℝ → X (view.point ⟨0, nonempty⟩)),
        MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
        HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
          (cellStart start receipts.length) u (referenceDerivative view nonempty start u) ∧
        ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
        (U =ᵐ[timeMeasure start (cellStart start receipts.length)]
          fun t => stateInclusion _ (u t)) ∧ U start = initial ∧
        ReferenceEvidence view nonempty start (localReference view nonempty u) U :=
  @Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.source_initial_outside_form_range

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (initial : X (view.point ⟨0, nonempty⟩)),
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
      (U : ℝ → X (view.point ⟨0, nonempty⟩)),
      ReferenceEvidence view nonempty start (localReference view nonempty u) U ∧ U start = initial ∧
      ∀ i : Fin receipts.length,
        ∀ t ∈ ({cellStart start i.val, cellStart start i.val + step} : Set ℝ),
          (‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64) ∧
          (‖U t - prefixSource view nonempty start i t‖ ≤
            Real.sqrt (‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
              (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
                ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) :=
  @Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.both_initial_conventions_at_cell_endpoints

example : ∀ (chart : free_surface.Chart) (start : ℝ),
    ∃ owner receipts final remaining,
      ∃ execution : Success.Executed owner ⟨3#u32⟩ (prefixPackets false) receipts final remaining,
      ∃ view : ExecutionView execution, receipts.length = 3 ∧
      ∃ nonempty : 0 < receipts.length,
        (∃ t ∈ Ioo start (cellStart start receipts.length), announcedLoad view nonempty start t ≠ 0) ∧
        ∀ initial : X (view.point ⟨0, nonempty⟩),
          ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
            (U : ℝ → X (view.point ⟨0, nonempty⟩)),
            MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
            HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
              (cellStart start receipts.length) u (referenceDerivative view nonempty start u) ∧
            ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
            (U =ᵐ[timeMeasure start (cellStart start receipts.length)]
              fun t => stateInclusion _ (u t)) ∧ U start = initial ∧
            ReferenceEvidence view nonempty start (localReference view nonempty u) U :=
  @Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.actual_signed_ramps_have_constructed_reference

example : ∀ (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner) (start : ℝ),
    ∃ view : ExecutionView (Success.Executed.nil owner budget),
      phaseLoad view start = 0 ∧ residualSum [] 0 = 0 ∧ kinematicSum [] 0 = 0 ∧
        internalJumpSum [] 0 = 0 ∧ allJumpSum [] 0 = 0 :=
  @Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.empty_actual_history_needs_no_point

end PublicStatementGuards

end

end Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions

/-- info: 'Navier.Semantics.FreeSurfaceSourceReferenceExistence.source_reference_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReferenceExistence.source_reference_exists

/-- info: 'Navier.Semantics.FreeSurfaceSourceReferenceExistence.source_state_certificate_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReferenceExistence.source_state_certificate_exists

/-- info: 'Navier.Semantics.FreeSurfaceSourceReferenceExistence.empty_source_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReferenceExistence.empty_source_history

/-- info: 'Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.source_initial_outside_form_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.source_initial_outside_form_range

/-- info: 'Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.both_initial_conventions_at_cell_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.both_initial_conventions_at_cell_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.actual_signed_ramps_have_constructed_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.actual_signed_ramps_have_constructed_reference

/-- info: 'Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.empty_actual_history_needs_no_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceReferenceExistenceRegressions.empty_actual_history_needs_no_point
