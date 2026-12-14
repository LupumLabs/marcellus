import Navier.Semantics.FreeSurfaceModalPresentationCore

/-! The five physical comparison charges remain separately inspectable. -/

namespace Navier.Semantics.FreeSurfaceModalPresentation

open FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceSourcePrefix
  FreeSurfaceModalCandidatePrefix FreeSurfaceModalCandidateBounds FreeSurfaceModalCandidateComparison
  FreeSurfaceModeIndex
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

theorem accumulated_add {n : ℕ} (f g : Fin n → ℝ) (count : ℕ) :
    accumulated (fun i => f i + g i) count = accumulated f count + accumulated g count := by
  unfold accumulated
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

namespace Track
variable {p : Point} {mode : Index} {a b : ℝ}

def sourceResidualCharge (track : Track p mode a b) : ℝ :=
  accumulated (fun i => step * residualCap (track.source.view.receipt i).reconstruction
    (track.source.view.parameters i) (frequency mode) ^ 2) (track.cell.val + 1)

def externalLoadCharge (track : Track p mode a b) : ℝ :=
  accumulated (fun i => loadCharge (track.source.view.receipt i).reconstruction
    (track.source.view.parameters i) (frequency mode) (cellStart track.start i.val) (track.external i)) (track.cell.val + 1)

def kinematicCharge (track : Track p mode a b) : ℝ :=
  accumulated (kinematicCost track.source.view (frequency mode)) (track.cell.val + 1)

def chartJumpCharge (track : Track p mode a b) : ℝ :=
  accumulated (fun i => if i.val = 0 then 0 else jumpCost track.source.view (frequency mode) i) (track.cell.val + 1) +
    jumpCost track.source.view (frequency mode) track.source.first

theorem energyCharge_split (track : Track p mode a b) :
    track.energyCharge = track.sourceResidualCharge + track.externalLoadCharge :=
  accumulated_add _ _ _

theorem linearCharge_split (track : Track p mode a b) :
    track.linearCharge = track.kinematicCharge + track.chartJumpCharge := by
  unfold linearCharge linearCost
  rw [accumulated_add]
  simp only [kinematicCharge, chartJumpCharge, add_assoc]

theorem radius_accounting (track : Track p mode a b) :
    track.radius = Real.sqrt (track.initialCharge + track.sourceResidualCharge + track.externalLoadCharge) +
      track.kinematicCharge + track.chartJumpCharge := by
  rw [radius, energyCharge_split, linearCharge_split]
  simp only [add_assoc]

end Track

namespace Family
variable {p : Point} {modes : Finset Index} {a b : ℝ}

/-- One common point/time carries both the uniform field comparison and the
actual coordinate derivatives of the finite physical height fields. -/
theorem physical_presentation (family : Family p modes a b) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (x : FreeSurfaceHorizontalRealization.Horizontal) :
    (|family.referenceHeight t x - family.candidateHeight t x| ≤ family.heightRadius ∧
      ‖family.referenceGradient t x - family.candidateGradient t x‖ ≤ family.slopeRadius) ∧
    (∀ j : Fin 2,
      HasDerivAt (fun s : ℝ => family.referenceHeight t (x + s • Pi.single j 1)) (family.referenceGradient t x j) 0 ∧
      HasDerivAt (fun s : ℝ => family.candidateHeight t (x + s • Pi.single j 1)) (family.candidateGradient t x j) 0) :=
  ⟨family.uniform_error ht x, fun j => family.actual_derivatives t x j⟩

end Family
end
end Navier.Semantics.FreeSurfaceModalPresentation
