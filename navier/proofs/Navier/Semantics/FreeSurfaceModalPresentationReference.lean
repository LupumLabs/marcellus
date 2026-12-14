import Navier.Semantics.FreeSurfaceModalPresentationCore
import Navier.Semantics.FreeSurfaceModalCandidateReference

/-! Independently constructed references for actual one-cell presentations. -/

namespace Navier.Semantics.FreeSurfaceModalPresentation

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourcePrefix FreeSurfaceModalCandidatePrefix FreeSurfaceModalCandidateReference
  FreeSurfaceModalCandidateLift
open scoped Topology ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

/-- A length-one typed transcript admits an arbitrary kinetic initial state and
an independently chosen constant normal-load discrepancy. -/
theorem one_cell_reference (source : Source) (length : source.receipts.length = 1)
    (mode : FreeSurfaceModeIndex.Index) (start : ℝ)
    (initial : X source.point (FreeSurfaceModeIndex.frequency mode)) (mismatch : PhaseVector) :
    ∃ (external : (i : Fin source.receipts.length) → ℝ → StrongDual ℝ (V (source.view.positivePoint i) (FreeSurfaceModeIndex.frequency mode)))
      (reference : (i : Fin source.receipts.length) → ℝ → W (source.view.positivePoint i) (FreeSurfaceModeIndex.frequency mode))
      (U : ℝ → X source.point (FreeSurfaceModeIndex.frequency mode)),
      CompatiblePrefix source.view source.nonempty (FreeSurfaceModeIndex.frequency mode) start external reference U ∧
      U start = initial ∧ external source.first = displacedLoad (source.view.receipt source.first).reconstruction
        (source.view.parameters source.first) (FreeSurfaceModeIndex.frequency mode) start mismatch := by
  let first := source.first
  let k := FreeSurfaceModeIndex.frequency mode
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, _⟩ :=
    cell_reference_exists (source.view.receipt first).reconstruction (source.view.parameters first) k start initial mismatch
  have index_eq (i : Fin source.receipts.length) : i = first :=
    Fin.ext (by
      have h : i.val < 1 := by simpa only [length] using i.isLt
      change i.val = 0
      omega)
  let external : (i : Fin source.receipts.length) → ℝ → StrongDual ℝ (V (source.view.positivePoint i) k) := fun i => by
    have same := index_eq i
    subst i
    exact displacedLoad (source.view.receipt first).reconstruction (source.view.parameters first) k start mismatch
  let reference : (i : Fin source.receipts.length) → ℝ → W (source.view.positivePoint i) k := fun i => by
    have same := index_eq i
    subst i
    exact u
  refine ⟨external, reference, U, ?_, atInitial, rfl⟩
  constructor
  · simpa only [length, cellStart, Nat.cast_one, one_mul] using continuousU
  · intro i
    have same := index_eq i
    subst i
    simpa only [external, first, Source.first, cellStart_zero] using
      displacedLoad_memLp (source.view.receipt first).reconstruction (source.view.parameters first) k start mismatch
  · intro i
    have same := index_eq i
    subst i
    simpa only [reference, first, Source.first, cellStart_zero] using hu
  · intro i
    have same := index_eq i
    subst i
    simpa only [external, reference, first, Source.first, cellStart_zero] using weak
  · intro i
    have same := index_eq i
    subst i
    have transport_id (x : X source.point k) : transport source.view source.nonempty k source.first x = x := rfl
    simp only [reference, first, Source.first, cellStart_zero]
    apply aeU.trans
    filter_upwards [] with t
    exact (transport_id (stateInclusion _ k (u t))).symm

end
end Navier.Semantics.FreeSurfaceModalPresentation
