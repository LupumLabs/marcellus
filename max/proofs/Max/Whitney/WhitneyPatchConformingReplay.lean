import Max.Whitney.WhitneyPatchBipyramidData
import Max.Whitney.WhitneyPatchConforming

/-! The two independently split axial meshes pass the rational shape admission. -/

namespace Max.WhitneyPatchConformingReplay

open AffineTetrahedralOverlap WhitneyPatchConforming

set_option autoImplicit false
set_option maxRecDepth 8192

open WhitneyPatchBipyramidData

private def axialVertices (corners : Fin 6 → Fin 4 → Fin 7) (i : Fin 6) : Vertices :=
  fun j => point (corners i j)

def axialSource (i : Fin 6) : Tet := ⟨axialVertices sourceCorners i,
  (by decide +kernel : ∀ j, signedDetQ (axialVertices sourceCorners j) ≠ 0) i⟩

def axialTarget (i : Fin 6) : Tet := ⟨axialVertices targetCorners i,
  (by decide +kernel : ∀ j, signedDetQ (axialVertices targetCorners j) ≠ 0) i⟩

theorem axial_source_faceToFace : ∀ i j, i ≠ j → FaceToFace (axialSource i) (axialSource j) := by
  decide +kernel

theorem axial_target_faceToFace : ∀ i j, i ≠ j → FaceToFace (axialTarget i) (axialTarget j) := by
  decide +kernel

end Max.WhitneyPatchConformingReplay
