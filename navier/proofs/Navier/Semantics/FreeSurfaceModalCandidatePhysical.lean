import Navier.Semantics.FreeSurfaceModalCandidatePrefix
import Navier.Semantics.FreeSurfaceModalCandidateUnit

/-! Physical single-mode slopes of the actual source candidate. -/

namespace Navier.Semantics.FreeSurfaceModalCandidatePhysical

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceModalCandidateLift FreeSurfaceModalCandidateBounds FreeSurfaceModalCandidateComparison
  FreeSurfaceModalCandidatePrefix FreeSurfaceSourcePrefix
  FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open scoped Topology ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

theorem gradient_derivative (k : Frequency) (a : PhaseVector) (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => height k.wavevector a (x + s • Pi.single j 1))
      (gradient k.wavevector a x j) 0 := by
  rw [gradient_apply]
  exact height_hasDerivAt k.wavevector a (Pi.single j 1) x

theorem gradient_sub (k : Frequency) (a b : PhaseVector) (x : Horizontal) :
    gradient k.wavevector (a - b) x = gradient k.wavevector a x - gradient k.wavevector b x := by
  rw [sub_eq_add_neg, gradient_add, ← neg_one_smul ℝ b, gradient_smul]
  simp only [Pi.add_apply, neg_one_smul, Pi.neg_apply, sub_eq_add_neg]

theorem gradient_norm (k : Frequency) (a : PhaseVector) (x : Horizontal) :
    ‖gradient k.wavevector a x‖ = waveNumber k * |height k.wavevector (rotate a) x| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (waveNumber_pos k).le (abs_nonneg _))).mp
  have inner := gradient_inner k.wavevector k.wavevector a a x
  rw [real_inner_self_eq_norm_mul_norm] at inner
  calc
    _ = waveSquare k * (height k.wavevector (rotate a) x) ^ 2 := by
      dsimp [waveSquare]
      nlinarith only [inner]
    _ = _ := by rw [mul_pow, waveNumber_sq, sq_abs]

theorem gradient_bound (k : Frequency) (a : PhaseVector) (x : Horizontal) :
    ‖gradient k.wavevector a x‖ ≤ Real.sqrt 2 * waveNumber k * ‖a‖ := by
  rw [gradient_norm]
  have bound := mul_le_mul_of_nonneg_left (height_bound k.wavevector (rotate a) x) (waveNumber_pos k).le
  rw [rotate_norm] at bound
  exact bound.trans_eq (by ring)

theorem physicalHeight_bound (p : Point) (k : Frequency) (x : X p k) :
    ‖physicalHeight p k x‖ ≤ (heightScale p k)⁻¹ * ‖x‖ := by
  change ‖(heightScale p k)⁻¹ • heightEnergy p k x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (heightScale_pos p k))]
  exact mul_le_mul_of_nonneg_left (heightEnergy_norm p k x) (inv_nonneg.2 (heightScale_pos p k).le)

def slopeFactor (p : Point) (k : Frequency) : ℝ := Real.sqrt 2 * waveNumber k / heightScale p k

theorem slopeFactor_pos (p : Point) (k : Frequency) : 0 < slopeFactor p k :=
  div_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) (waveNumber_pos k)) (heightScale_pos p k)

theorem physical_gradient_error (p : Point) (k : Frequency) (u v : X p k) (x : Horizontal) :
    ‖gradient k.wavevector (physicalHeight p k u) x - gradient k.wavevector (physicalHeight p k v) x‖ ≤
      slopeFactor p k * ‖u - v‖ := by
  rw [← gradient_sub, ← map_sub]
  exact (gradient_bound k _ x).trans ((mul_le_mul_of_nonneg_left (physicalHeight_bound p k (u - v))
    (mul_nonneg (Real.sqrt_nonneg _) (waveNumber_pos k).le)).trans_eq (by dsimp [slopeFactor]; ring))

theorem transport_physicalHeight {first second : Point} (same : first = second) (k : Frequency) (u : X first k) :
    physicalHeight second k (stateTransport same k u) = physicalHeight first k u := by
  subst second
  rfl

section Execution
variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

theorem prefixCandidate_physicalHeight (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ) (i : Fin receipts.length) (t : ℝ) :
    physicalHeight (view.positivePoint ⟨0, nonempty⟩) k (prefixCandidate view nonempty k start i t) =
      FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) t := by
  rw [prefixCandidate, transport, transport_physicalHeight, candidateState_physicalHeight]

theorem prefix_slope_post_bound (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U) :
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step), ∀ x,
      ‖gradient k.wavevector (physicalHeight _ k (U t)) x -
        gradient k.wavevector (FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) t) x‖ ≤
      slopeFactor (view.positivePoint ⟨0, nonempty⟩) k *
        (Real.sqrt (‖U start - prefixCandidate view nonempty k start ⟨0, nonempty⟩ start‖ ^ 2 +
          accumulated (energyCost view k start external) (i.val + 1)) +
            accumulated (linearCost view k) (i.val + 1)) := by
  intro i t ht x
  have result := (physical_gradient_error _ k (U t) (prefixCandidate view nonempty k start i t) x).trans
    (mul_le_mul_of_nonneg_left (prefix_post_bound view nonempty k start external reference U evidence i t ht)
      (slopeFactor_pos _ k).le)
  rwa [prefixCandidate_physicalHeight] at result

theorem prefix_slope_pre_bound (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U) :
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step), ∀ x,
      ‖gradient k.wavevector (physicalHeight _ k (U t)) x -
        gradient k.wavevector (FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) t) x‖ ≤
      slopeFactor (view.positivePoint ⟨0, nonempty⟩) k *
        (Real.sqrt (‖U start - prefixBefore view nonempty k ⟨0, nonempty⟩‖ ^ 2 +
          accumulated (energyCost view k start external) (i.val + 1)) +
            accumulated (linearCost view k) (i.val + 1) + jumpCost view k ⟨0, nonempty⟩) := by
  intro i t ht x
  have result := (physical_gradient_error _ k (U t) (prefixCandidate view nonempty k start i t) x).trans
    (mul_le_mul_of_nonneg_left (prefix_pre_bound view nonempty k start external reference U evidence i t ht)
      (slopeFactor_pos _ k).le)
  rwa [prefixCandidate_physicalHeight] at result

end Execution

theorem transcript_modal_comparison (producer : free_surface.Producer)
    (cells : Slice NavierFreeSurfaceObservationSource.free_surface.observation.CellMass)
    (shutter : NavierFreeSurfaceObservationSource.free_surface.observation.Shutter)
    (history final : Observation.History) (budget remaining : free_surface.UpdateBudget)
    (attempts packets : List (Slice Std.U8)) (receipts : List free_surface.CellReceipt)
    (shutterCall : NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : NavierFreeSurfaceObservationSource.free_surface.observation.History.new producer shutter = ok history)
    (transcript : ObservationExecution.Transcript history budget attempts packets receipts final remaining)
    (complete : final.completed = final.shutter.length)
    (invariant : Success.OwnerInvariant producer)
    (legal : Success.LegalPrefix producer.sequence producer.current.force (SuccessWindow.events producer.ledger) packets) :
    ∃ debit, ∃ wrapper : Observation.Executed history ⟨513#u32⟩ packets receipts final debit,
      ∃ view : ExecutionView (Observation.executed_source wrapper), ∃ nonempty : 0 < receipts.length,
        final.start = producer.current ∧ final.shutter = shutter ∧ receipts.length = shutter.length.val ∧
        ∀ (mode : FreeSurfaceModeIndex.Index) (start : ℝ)
          (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) (FreeSurfaceModeIndex.frequency mode)))
          (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) (FreeSurfaceModeIndex.frequency mode))
          (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) (FreeSurfaceModeIndex.frequency mode)),
          CompatiblePrefix view nonempty (FreeSurfaceModeIndex.frequency mode) start external reference U →
          (∀ a x j, HasDerivAt (fun s : ℝ => height mode.1 a (x + s • Pi.single j 1))
            (gradient mode.1 a x j) 0) ∧
          (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
            ‖U t - prefixCandidate view nonempty (FreeSurfaceModeIndex.frequency mode) start i t‖ ≤
              Real.sqrt (‖U start - prefixBefore view nonempty (FreeSurfaceModeIndex.frequency mode) ⟨0, nonempty⟩‖ ^ 2 +
                accumulated (energyCost view (FreeSurfaceModeIndex.frequency mode) start external) (i.val + 1)) +
              accumulated (linearCost view (FreeSurfaceModeIndex.frequency mode)) (i.val + 1) +
                jumpCost view (FreeSurfaceModeIndex.frequency mode) ⟨0, nonempty⟩) ∧
          (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step), ∀ x,
            ‖gradient mode.1 (physicalHeight _ (FreeSurfaceModeIndex.frequency mode) (U t)) x -
              gradient mode.1 (FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) t) x‖ ≤
            slopeFactor (view.positivePoint ⟨0, nonempty⟩) (FreeSurfaceModeIndex.frequency mode) *
              (Real.sqrt (‖U start - prefixBefore view nonempty (FreeSurfaceModeIndex.frequency mode) ⟨0, nonempty⟩‖ ^ 2 +
                accumulated (energyCost view (FreeSurfaceModeIndex.frequency mode) start external) (i.val + 1)) +
                accumulated (linearCost view (FreeSurfaceModeIndex.frequency mode)) (i.val + 1) +
                  jumpCost view (FreeSurfaceModeIndex.frequency mode) ⟨0, nonempty⟩)) := by
  obtain ⟨debit, wrapper, ⟨view⟩, atStart, fixed, length, nonempty⟩ := ObservationExecution.transcript_view
    producer cells shutter history final budget remaining attempts packets receipts shutterCall historyCall transcript complete invariant legal
  refine ⟨debit, wrapper, view, nonempty, atStart, fixed, length, ?_⟩
  intro mode start external reference U evidence
  exact ⟨gradient_derivative (FreeSurfaceModeIndex.frequency mode),
    prefix_pre_bound view nonempty _ start external reference U evidence,
    prefix_slope_pre_bound view nonempty _ start external reference U evidence⟩

end
end Navier.Semantics.FreeSurfaceModalCandidatePhysical
