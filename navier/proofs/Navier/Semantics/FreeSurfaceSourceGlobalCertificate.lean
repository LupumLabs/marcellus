import Navier.Semantics.FreeSurfaceSourcePrefix
import Navier.Semantics.FreeSurfaceWeakLocalization

/-! One global weak reference for the actual finite announced load. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceGlobalCertificate

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceCellCertificate
  FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate FreeSurfaceSourceCell FreeSurfaceSourceDual
  FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin FreeSurfaceSourcePrefix FreeSurfaceWeakLocalization
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def formTransport {first second : Point} (same : first = second) : W first ≃ₗᵢ[ℝ] W second := by
  subst second
  exact LinearIsometryEquiv.refl ℝ (W first)

theorem transport_inclusion_symm {first second : Point} (same : first = second) (w : W second) :
    stateTransport same (stateInclusion first ((formTransport same).symm w)) = stateInclusion second w := by
  subst second
  rfl

private theorem transport_memLp {first second : Point} (same : first = second)
    {a b : ℝ} {u : ℝ → W second} (hu : MemLp u 2 (timeMeasure a b)) :
    MemLp (fun t => (formTransport same).symm (u t)) 2 (timeMeasure a b) := by
  subst second
  exact hu

private theorem transport_weak {first second : Point} (same : first = second)
    {a b : ℝ} {u : ℝ → W second} {f : ℝ → PhaseVector}
    (weak : HasWeakTimeDerivative second a b u
      (fun t => -coupledForm second (u t) + momentumInsert second (normalForceDual second (f t)))) :
    HasWeakTimeDerivative first a b (fun t => (formTransport same).symm (u t))
      (fun t => -coupledForm first ((formTransport same).symm (u t)) +
        momentumInsert first (normalForceDual first (f t))) := by
  subst second
  exact weak

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hf : Continuous f) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine (memLp_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

section Execution

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

def phaseLoad (view : ExecutionView execution) (start t : ℝ) : PhaseVector :=
  ∑ i : Fin receipts.length, (Ico (cellStart start i.val) (cellStart start i.val + step)).indicator
    (forcing (view.receipt i).reconstruction (cellStart start i.val)) t

theorem phaseLoad_cell (view : ExecutionView execution) (start : ℝ) (i : Fin receipts.length)
    {t : ℝ} (inside : t ∈ Ioo (cellStart start i.val) (cellStart start i.val + step)) :
    phaseLoad view start t = forcing (view.receipt i).reconstruction (cellStart start i.val) t := by
  have off (j : Fin receipts.length) (different : j ≠ i) :
      t ∉ Ico (cellStart start j.val) (cellStart start j.val + step) := by
    intro other
    have differentValue : j.val ≠ i.val := fun h => different (Fin.ext h)
    rcases lt_or_gt_of_ne differentValue with before | after
    · have ordered : cellStart start j.val + step ≤ cellStart start i.val := by
        rw [← cellStart_succ]
        exact cellStart_mono start (by omega)
      exact (not_lt_of_ge (ordered.trans inside.1.le)) other.2
    · have ordered : cellStart start i.val + step ≤ cellStart start j.val := by
        rw [← cellStart_succ]
        exact cellStart_mono start (by omega)
      exact (not_lt_of_ge (ordered.trans other.1)) inside.2
  rw [phaseLoad, Finset.sum_eq_single i]
  · exact indicator_of_mem (show t ∈ Ico (cellStart start i.val) (cellStart start i.val + step)
      from ⟨inside.1.le, inside.2⟩) _
  · intro j _ different
    exact indicator_of_notMem (off j different) _
  · simp

theorem phaseLoad_cell_ae (view : ExecutionView execution) (start : ℝ) (i : Fin receipts.length) :
    phaseLoad view start =ᵐ[cellMeasure (cellStart start i.val)]
      forcing (view.receipt i).reconstruction (cellStart start i.val) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (volume.ae_ne (cellStart start i.val)),
    ae_restrict_of_ae (volume.ae_ne (cellStart start i.val + step))] with t ht left right
  exact phaseLoad_cell view start i ⟨lt_of_le_of_ne ht.1 left.symm, lt_of_le_of_ne ht.2 right⟩

theorem phaseLoad_memLp (view : ExecutionView execution) (start : ℝ) :
    MemLp (phaseLoad view start) 2 (timeMeasure start (cellStart start receipts.length)) := by
  apply memLp_finsetSum
  intro i _
  exact MemLp.indicator measurableSet_Ico (continuous_memL2 (affine_continuous _ _ _))

theorem phaseLoad_terminal (view : ExecutionView execution) (start : ℝ) :
    phaseLoad view start (cellStart start receipts.length) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply indicator_of_notMem
  intro inside
  have ordered : cellStart start i.val + step ≤ cellStart start receipts.length := by
    rw [← cellStart_succ]
    exact cellStart_mono start i.isLt
  exact (not_lt_of_ge ordered) inside.2

def announcedLoad (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start t : ℝ) :
    StrongDual ℝ (V (view.point ⟨0, nonempty⟩)) :=
  normalForceDual (view.point ⟨0, nonempty⟩) (phaseLoad view start t)

theorem announcedLoad_memLp (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ) :
    MemLp (announcedLoad view nonempty start) 2 (timeMeasure start (cellStart start receipts.length)) :=
  (normalForceDual (view.point ⟨0, nonempty⟩)).comp_memLp' (phaseLoad_memLp view start)

theorem announcedLoad_cell_ae (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (i : Fin receipts.length) :
    announcedLoad view nonempty start =ᵐ[cellMeasure (cellStart start i.val)]
      (fun t => normalForceDual (view.point ⟨0, nonempty⟩)
        (forcing (view.receipt i).reconstruction (cellStart start i.val) t)) := by
  filter_upwards [phaseLoad_cell_ae view start i] with t ht
  rw [announcedLoad, ht]

def referenceDerivative (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (u : ℝ → W (view.point ⟨0, nonempty⟩)) (t : ℝ) :
    StrongDual ℝ (W (view.point ⟨0, nonempty⟩)) :=
  -coupledForm (view.point ⟨0, nonempty⟩) (u t) +
    momentumInsert (view.point ⟨0, nonempty⟩) (announcedLoad view nonempty start t)

theorem referenceDerivative_memLp (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (u : ℝ → W (view.point ⟨0, nonempty⟩))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length))) :
    MemLp (referenceDerivative view nonempty start u) 2 (timeMeasure start (cellStart start receipts.length)) :=
  ((coupledForm _).comp_memLp' hu).neg.add
    ((momentumInsert _).comp_memLp' (announcedLoad_memLp view nonempty start))

def localReference (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (u : ℝ → W (view.point ⟨0, nonempty⟩)) (i : Fin receipts.length) (t : ℝ) : W (view.point i) :=
  (formTransport (view.point_eq i ⟨0, nonempty⟩)).symm (u t)

theorem global_reference (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (u : ℝ → W (view.point ⟨0, nonempty⟩))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
      u (referenceDerivative view nonempty start u)) :
    ∃ U : ℝ → X (view.point ⟨0, nonempty⟩),
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
      ReferenceEvidence view nonempty start (localReference view nonempty u) U := by
  have ordered : start < cellStart start receipts.length := by
    unfold cellStart
    have positive : (0 : ℝ) < receipts.length := by exact_mod_cast nonempty
    exact lt_add_of_pos_right start (mul_pos positive (by norm_num [step]))
  have hg := referenceDerivative_memLp view nonempty start u hu
  obtain ⟨U, continuousU, aeU, _, _, _⟩ := global_common_reference _ ordered hu hg weak
  refine ⟨U, continuousU, aeU, continuousU, ?_, ?_, ?_⟩
  · intro i
    have lower : start ≤ cellStart start i.val := by
      simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le i.val)
    have upper : cellStart start i.val + step ≤ cellStart start receipts.length := by
      rw [← cellStart_succ]
      exact cellStart_mono start i.isLt
    exact transport_memLp (view.point_eq i ⟨0, nonempty⟩) (memL2_localize lower upper hu)
  · intro i
    have lower : start ≤ cellStart start i.val := by
      simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le i.val)
    have upper : cellStart start i.val + step ≤ cellStart start receipts.length := by
      rw [← cellStart_succ]
      exact cellStart_mono start i.isLt
    have aligned : referenceDerivative view nonempty start u =ᵐ[timeMeasure (cellStart start i.val)
        (cellStart start i.val + step)]
        (fun t => -coupledForm (view.point ⟨0, nonempty⟩) (u t) +
          momentumInsert (view.point ⟨0, nonempty⟩) (normalForceDual (view.point ⟨0, nonempty⟩)
            (forcing (view.receipt i).reconstruction (cellStart start i.val) t))) := by
      filter_upwards [phaseLoad_cell_ae view start i] with t ht
      simp only [referenceDerivative, announcedLoad, ht]
    have localWeak := (localize_congr _ lower upper hu hg weak Filter.EventuallyEq.rfl aligned).2.2
    exact transport_weak (view.point_eq i ⟨0, nonempty⟩) localWeak
  · intro i
    have lower : start ≤ cellStart start i.val := by
      simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le i.val)
    have upper : cellStart start i.val + step ≤ cellStart start receipts.length := by
      rw [← cellStart_succ]
      exact cellStart_mono start i.isLt
    filter_upwards [ae_localize lower upper aeU] with t ht
    rw [ht]
    exact (transport_inclusion_symm (view.point_eq i ⟨0, nonempty⟩) (u t)).symm

theorem global_state_certificate (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (u : ℝ → W (view.point ⟨0, nonempty⟩))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
      u (referenceDerivative view nonempty start u)) :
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
              ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64) := by
  obtain ⟨U, continuousU, aeU, evidence⟩ := global_reference view nonempty start u hu weak
  exact ⟨U, continuousU, aeU, evidence,
    prefix_post_bound view nonempty start _ U evidence, prefix_pre_bound view nonempty start _ U evidence⟩

theorem empty_global_source (execution : Success.Executed owner budget [] receipts final remaining)
    (view : ExecutionView execution) (start : ℝ) (count : ℕ) :
    receipts = [] ∧ final = owner ∧ remaining = budget ∧ phaseLoad view start = 0 ∧
      residualSum receipts count = 0 ∧ kinematicSum receipts count = 0 ∧
        internalJumpSum receipts count = 0 ∧ allJumpSum receipts count = 0 := by
  obtain ⟨rfl, rfl, rfl⟩ := empty_execution execution
  refine ⟨rfl, rfl, rfl, ?_, empty_sums count⟩
  funext t
  apply Finset.sum_eq_zero
  intro i _
  exact Fin.elim0 i

end Execution

end
end Navier.Semantics.FreeSurfaceSourceGlobalCertificate
