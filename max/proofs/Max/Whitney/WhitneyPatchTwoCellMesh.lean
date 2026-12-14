import Max.Whitney.WhitneyPatchConforming
import Max.Whitney.WhitneyPatchExterior
import Max.Whitney.WhitneyPatchMeshAssembly

/-! Two unit tetrahedra whose common face has different local vertex orders. -/

namespace Max.WhitneyPatchTwoCellMesh

open AffineTetrahedralOverlap WhitneyPatchFrame WhitneyPatchConforming
open WhitneyPatchExterior WhitneyPatchWeakCurl WhitneyPatchMeshAssembly

set_option autoImplicit false
set_option maxRecDepth 8192

private def xAxis : VecQ := ![1, 0, 0]
private def yAxis : VecQ := ![0, 1, 0]
private def zAxis : VecQ := ![0, 0, 1]

private def vertices (lower : Bool) : Vertices :=
  if lower then ![0, yAxis, xAxis, -zAxis] else ![0, xAxis, yAxis, zAxis]

/-- Upper and lower cells, each with the common face opposite local vertex 3. -/
def cells (c : Bool) : Tet := ⟨vertices c,
  (by decide +kernel : ∀ b, signedDetQ (vertices b) ≠ 0) c⟩

private def endpoints : Fin 3 → VecQ × VecQ := ![(0, xAxis), (0, zAxis), (0, -zAxis)]

private def incidence (lower : Bool) : Fin 3 → Option (Fin 4 × Fin 4) :=
  if lower then ![some (0, 2), none, some (0, 3)] else ![some (0, 1), some (0, 3), none]

/-- The shared directed edge followed by the upper and lower private edges. -/
def frame : Frame cells (Fin 3) :=
  ⟨endpoints, by decide +kernel, by decide +kernel, incidence, by decide +kernel⟩

private abbrev Face := Bool × Fin 4

private def mateOf (f : Face) : Face :=
  if f.2 = 3 then (!f.1, f.2) else f

private theorem mate_involutive : Function.Involutive mateOf := by
  change ∀ f, mateOf (mateOf f) = f
  decide +kernel

private def mate : Equiv.Perm Face := mate_involutive.toPerm mateOf

private def permutation (f : Face) : Equiv.Perm (Fin 3) :=
  if f.2 = 3 then Equiv.swap 1 2 else Equiv.refl _

private theorem supports : ∀ f, mate f = f → SupportsMesh cells f := by decide +kernel

private theorem face_to_face : ∀ a b : Bool, a ≠ b → FaceToFace (cells a) (cells b) := by
  decide +kernel

/-- With the identity reference change, retained corner 1 has different physical vertices. -/
theorem identity_corner_mismatch :
    (cells true).vertex ((3 : Fin 4).succAbove (1 : Fin 3)) ≠
      (cells false).vertex ((3 : Fin 4).succAbove (1 : Fin 3)) := by decide +kernel

/-- The two cells define an assembled weak-curl mesh at unit tick length. -/
noncomputable def mesh : CertifiedMesh frame (1 : ℝ) :=
  ⟨FacetCertificate.ofRatCorners frame 1 zero_lt_one mate mate_involutive
    (by decide +kernel)
    (fun f fixed q _ => face_not_mem_interior cells 1 zero_lt_one f (supports f fixed) q)
    permutation (by decide +kernel) (by decide +kernel),
    fun a b ne => cellDomain_disjoint 1 zero_lt_one (face_to_face a b ne).aeDisjoint⟩

/-- For this control the original and target partitions have the same covering pieces. -/
theorem overlap : Certificate cells cells cells id id :=
  Certificate.ofFacetChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Max.WhitneyPatchTwoCellMesh
