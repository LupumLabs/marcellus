import Max.Whitney.WhitneyFanGeometryData
import Max.Whitney.AffinePieceField

/-!
# Overlay certificates for the square fan

`face i` lists the faces of `fan i` of `Max.WhitneyFanGeometryData` as rational triangles, and
`box` is the union of the faces of fan `0`. `mesh_certificate i` is the certificate of fan `i`
with itself, and `c10_certificate`, `c21_certificate`, `c32_certificate`, `c03_certificate`,
`c20_certificate` and `c31_certificate` are the certificates with rows fan `p` and columns fan
`q` for the pairs `pq = 10, 21, 32, 03, 20, 31`. They come from `Certificate.ofMesh` and
`Certificate.ofEdgeChecks`, whose premises are kernel-checked for these `Fin`-indexed meshes.
`domain_eq i`: the union of the faces of fan `i` is almost everywhere `box`.
-/

namespace Max.WhitneyFanGeometry

open MeasureTheory Set
open RemeshingWhitneyNoDwellGeometry (Point)
open WhitneyWriteHaloControlsGeometry (facePoints triangleDet)
open AffineTriangleOverlap PlanarMeshAssembly WhitneyOverlapMass WhitneyFanGeometryData

set_option autoImplicit false

theorem fan_det : ∀ i f, triangleDet (facePoints (fan i) f) ≠ 0 := by decide +kernel

/-- The faces of fan `i` as rational triangles. -/
abbrev face (i : Fin 4) : Fin 20 → Tri := faces (fan i) (fan_det i)

theorem mesh_certificate (i : Fin 4) : Certificate (face i) (face i) (face i) id id :=
  Certificate.ofMesh _ (by revert i; decide +kernel)

theorem c10_det : ∀ c, triangleDet (c10Child c) ≠ 0 := by decide +kernel
theorem c21_det : ∀ c, triangleDet (c21Child c) ≠ 0 := by decide +kernel
theorem c32_det : ∀ c, triangleDet (c32Child c) ≠ 0 := by decide +kernel
theorem c03_det : ∀ c, triangleDet (c03Child c) ≠ 0 := by decide +kernel
theorem c20_det : ∀ c, triangleDet (c20Child c) ≠ 0 := by decide +kernel
theorem c31_det : ∀ c, triangleDet (c31Child c) ≠ 0 := by decide +kernel

/-- The children of the overlay with rows fan `1` and columns fan `0`. -/
def c10Tri (c : Fin c10Size) : Tri := ⟨c10Child c, c10_det c⟩
/-- The children of the overlay with rows fan `2` and columns fan `1`. -/
def c21Tri (c : Fin c21Size) : Tri := ⟨c21Child c, c21_det c⟩
/-- The children of the overlay with rows fan `3` and columns fan `2`. -/
def c32Tri (c : Fin c32Size) : Tri := ⟨c32Child c, c32_det c⟩
/-- The children of the overlay with rows fan `0` and columns fan `3`. -/
def c03Tri (c : Fin c03Size) : Tri := ⟨c03Child c, c03_det c⟩
/-- The children of the overlay with rows fan `2` and columns fan `0`. -/
def c20Tri (c : Fin c20Size) : Tri := ⟨c20Child c, c20_det c⟩
/-- The children of the overlay with rows fan `3` and columns fan `1`. -/
def c31Tri (c : Fin c31Size) : Tri := ⟨c31Child c, c31_det c⟩

theorem c10_certificate : Certificate (face 1) (face 0) c10Tri c10Row c10Col :=
  Certificate.ofEdgeChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem c21_certificate : Certificate (face 2) (face 1) c21Tri c21Row c21Col :=
  Certificate.ofEdgeChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem c32_certificate : Certificate (face 3) (face 2) c32Tri c32Row c32Col :=
  Certificate.ofEdgeChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem c03_certificate : Certificate (face 0) (face 3) c03Tri c03Row c03Col :=
  Certificate.ofEdgeChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem c20_certificate : Certificate (face 2) (face 0) c20Tri c20Row c20Col :=
  Certificate.ofEdgeChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem c31_certificate : Certificate (face 3) (face 1) c31Tri c31Row c31Col :=
  Certificate.ofEdgeChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

noncomputable section

/-- The union of the faces of fan `0`. -/
def box : Set Point := domain fun f => carrier (face 0 f)

/-- The union of the faces of every fan is almost everywhere `box`. -/
theorem domain_eq (i : Fin 4) : domain (fun f => carrier (face i f)) =ᵐ[volume] box := by
  fin_cases i
  · exact Filter.EventuallyEq.rfl
  · exact (domain_ae_eq_left c10_certificate).trans (domain_ae_eq_right c10_certificate).symm
  · exact (domain_ae_eq_left c20_certificate).trans (domain_ae_eq_right c20_certificate).symm
  · exact (domain_ae_eq_right c03_certificate).trans (domain_ae_eq_left c03_certificate).symm

theorem compact_box : IsCompact box := isCompact_iUnion fun f => compact_carrier (face 0 f)

end

end Max.WhitneyFanGeometry

/-- info: 'Max.WhitneyFanGeometry.c31_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.c31_certificate

/-- info: 'Max.WhitneyFanGeometry.domain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.domain_eq
