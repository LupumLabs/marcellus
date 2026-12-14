import Navier.Semantics.FreeSurfaceSourceGlobalCertificate
import Navier.Semantics.FreeSurfaceEvolutionWeakSolution

/-! Constructed references for the actual finite announced load. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceReferenceExistence

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace
  FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate FreeSurfaceCellCertificate
  FreeSurfaceSourcePrefix
  FreeSurfaceSourceGlobalCertificate FreeSurfaceEvolutionWeakSolution
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

theorem source_reference_exists (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (initial : X (view.point ⟨0, nonempty⟩)) :
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
      (U : ℝ → X (view.point ⟨0, nonempty⟩)),
      MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
        (cellStart start receipts.length) u (referenceDerivative view nonempty start u) ∧
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)]
        fun t => stateInclusion _ (u t)) ∧ U start = initial ∧
      ReferenceEvidence view nonempty start (localReference view nonempty u) U := by
  have ordered : start < cellStart start receipts.length := by
    unfold cellStart
    have positive : (0 : ℝ) < receipts.length := by exact_mod_cast nonempty
    exact lt_add_of_pos_right start (mul_pos positive (by norm_num [step]))
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial⟩ :=
    weak_solution_exists (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
      ordered (announcedLoad view nonempty start) (announcedLoad_memLp view nonempty start) initial
  have original : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
      (cellStart start receipts.length) u (referenceDerivative view nonempty start u) := by
    have rhs : (fun t => momentumInsert _ (announcedLoad view nonempty start t) -
        coupledForm _ (u t)) = referenceDerivative view nonempty start u := by
      funext t
      simp only [referenceDerivative, sub_eq_add_neg, add_comm]
    rw [rhs] at weak
    exact weak
  obtain ⟨Z, continuousZ, aeZ, evidence⟩ := global_reference view nonempty start u hu original
  have same := FreeSurfaceWeakEnergy.continuous_representative_unique
    (view.point ⟨0, nonempty⟩) ordered u Z U continuousZ continuousU aeZ aeU
  exact ⟨u, Z, hu, original, continuousZ, aeZ,
    (same ⟨le_rfl, ordered.le⟩).trans atInitial, evidence⟩

theorem source_state_certificate_exists (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (initial : X (view.point ⟨0, nonempty⟩)) :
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
              ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) := by
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, evidence⟩ :=
    source_reference_exists view nonempty start initial
  refine ⟨u, U, hu, weak, continuousU, aeU, atInitial, evidence, ?_, ?_⟩
  · simpa only [atInitial] using
      prefix_post_bound view nonempty start (localReference view nonempty u) U evidence
  · simpa only [atInitial] using
      prefix_pre_bound view nonempty start (localReference view nonempty u) U evidence

theorem empty_source_history
    (execution : Success.Executed owner budget [] receipts final remaining)
    (view : ExecutionView execution) (start : ℝ) (count : ℕ) :
    receipts = [] ∧ final = owner ∧ remaining = budget ∧ phaseLoad view start = 0 ∧
      residualSum receipts count = 0 ∧ kinematicSum receipts count = 0 ∧
        internalJumpSum receipts count = 0 ∧ allJumpSum receipts count = 0 :=
  empty_global_source execution view start count

end

end Navier.Semantics.FreeSurfaceSourceReferenceExistence
