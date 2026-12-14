import Navier.Semantics.FreeSurfaceSourceReferenceExistence
import Navier.Semantics.FreeSurfaceEvolutionLoadComparison

/-! Source certificates with a separate external-load discrepancy. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceLoadComparison

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceCellCertificate
  FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate FreeSurfaceSourcePrefix
  FreeSurfaceSourceGlobalCertificate FreeSurfaceSourceReferenceExistence
  FreeSurfaceEvolutionWeakSolution FreeSurfaceEvolutionLoadComparison
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

private theorem prefix_ordered (nonempty : 0 < receipts.length) (start : ℝ) :
    start < cellStart start receipts.length := by
  unfold cellStart
  have positive : (0 : ℝ) < receipts.length := by exact_mod_cast nonempty
  exact lt_add_of_pos_right start (mul_pos positive (by norm_num [step]))

private theorem cell_in_global (start : ℝ) (i : Fin receipts.length) {t : ℝ}
    (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
    t ∈ Icc start (cellStart start receipts.length) := by
  have lower : start ≤ cellStart start i.val := by
    simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le i.val)
  have upper : cellStart start i.val + step ≤ cellStart start receipts.length := by
    rw [← cellStart_succ]
    exact cellStart_mono start i.isLt
  exact ⟨lower.trans inside.1, inside.2.trans upper⟩

theorem external_source_certificate (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (v : ℝ → W (view.point ⟨0, nonempty⟩)) (V : ℝ → X (view.point ⟨0, nonempty⟩))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (hv : MemLp v 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
      (cellStart start receipts.length) v (evolutionRhs _ external v))
    (continuous : ContinuousOn V (Icc start (cellStart start receipts.length)))
    (ae : V =ᵐ[timeMeasure start (cellStart start receipts.length)]
      fun t => stateInclusion _ (v t)) :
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
                ‖announcedLoad view nonempty start x - external x‖ ^ 2)) := by
  obtain ⟨u, U, hu, original, continuousU, aeU, atInitial, _, post, pre⟩ :=
    source_state_certificate_exists view nonempty start (V start)
  have rhs : referenceDerivative view nonempty start u =
      evolutionRhs _ (announcedLoad view nonempty start) u := by
    funext t
    simp only [referenceDerivative, evolutionRhs, sub_eq_add_neg, add_comm]
  rw [rhs] at original
  have compare (t : ℝ) (inside : t ∈ Icc start (cellStart start receipts.length)) :
      ‖V t - U t‖ ≤ Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
        ‖announcedLoad view nonempty start x - external x‖ ^ 2) := by
    have bound := load_comparison _ (prefix_ordered nonempty start) U V
      (announcedLoad_memLp view nonempty start) hf hu hv original weak continuousU continuous aeU ae
        start ⟨le_rfl, (prefix_ordered nonempty start).le⟩ t inside inside.1
    rw [norm_sub_rev]
    simpa only [atInitial, sub_self, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num,
      zero_add, Pi.sub_apply] using bound
  constructor
  · intro i t inside
    calc
      ‖V t - prefixSource view nonempty start i t‖ ≤
          ‖V t - U t‖ + ‖U t - prefixSource view nonempty start i t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (compare t (cell_in_global start i inside)) (post i t inside)
      _ = _ := add_comm _ _
  · intro i t inside
    calc
      ‖V t - prefixSource view nonempty start i t‖ ≤
          ‖V t - U t‖ + ‖U t - prefixSource view nonempty start i t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (compare t (cell_in_global start i inside)) (pre i t inside)
      _ = _ := add_comm _ _

theorem external_source_certificate_exists (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩)) :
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
                  ‖announcedLoad view nonempty start x - external x‖ ^ 2)) := by
  obtain ⟨v, V, hv, weak, continuous, ae, atInitial⟩ :=
    weak_solution_exists _ start (cellStart start receipts.length) (prefix_ordered nonempty start)
      external hf initial
  obtain ⟨post, pre⟩ := external_source_certificate view nonempty start external v V hf hv weak continuous ae
  exact ⟨v, V, hv, weak, continuous, ae, atInitial, by simpa only [atInitial] using post,
    by simpa only [atInitial] using pre⟩

end

end Navier.Semantics.FreeSurfaceSourceLoadComparison
