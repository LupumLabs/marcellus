import Max.Whitney.WhitneyFanGeometryCertificates

/-!
# Affine pieces of the square fan and their vertex samples

`activeAff i k f` and `commonAff a f` are the rational affine fields of the triples
`activePiece i k f` and `commonPiece a f` of `Max.WhitneyFanGeometryData`, and `globalAff g` is
`(1, 0)`, `(0, 1)` or `(-y, x)` (checked in `Max.WhitneyFanGeometry.globalAff_eval`). The kernel
checks, at the vertices of the relevant triangles:

* `common_samples`: for every edge `extEdge a` off the unit square, `commonAff` has the vertex
  samples of the Whitney field of that edge on every face of fan `0`;
* `common_global`: the last three common pieces are `globalAff` on every face;
* `active_samples_0` to `active_samples_3`: on the children of the certificate of fan `i` with fan
  `0` (fan `0` with itself for `i = 0`, and the overlay with rows fan `0` and columns fan `3` for
  `i = 3`), the samples of the active piece of field `k` of center `i` are those of the Whitney
  field of `repEdge k` of fan `i` minus `∑ a, coef i k a` times those of the common pieces.
-/

namespace Max.WhitneyFanGeometry

open WhitneyWriteHaloControlsGeometry (facePoints whitneyQ)
open AffineTriangleOverlap WhitneyOverlapMass AffinePieceField WhitneyFanGeometryData

set_option autoImplicit false

/-- Active piece `k` of center `i` on face `f` of fan `i`. -/
def activeAff (i : Fin 4) (k : Fin 5) (f : Fin 20) : AffineQ := rotation (activePiece i k f)

/-- Common piece `a` on face `f` of fan `0`. -/
def commonAff (a : Fin 31) (f : Fin 20) : AffineQ := rotation (commonPiece a f)

/-- The triples of `(1, 0)`, `(0, 1)` and `(-y, x)` (checked in `globalAff_eval`). -/
def globalTriple : Fin 3 → ℚ × ℚ × ℚ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- The global fields `(1, 0)`, `(0, 1)` and `(-y, x)` (checked in `globalAff_eval`). -/
def globalAff (g : Fin 3) : AffineQ := rotation (globalTriple g)

theorem common_samples (a : Fin 28) (f : Fin 20) (l : Fin 3) :
    (commonAff (a.castAdd 3) f).evalQ (facePoints (fan 0) f l) =
      whitneyQ (fan 0).vertex ((fan 0).face f) ((fan 0).edge (extEdge a))
        (facePoints (fan 0) f l) := by
  revert a f l
  decide +kernel

theorem common_global (g : Fin 3) (f : Fin 20) : commonAff (g.natAdd 28) f = globalAff g := by
  have h : ∀ g : Fin 3, ∀ f : Fin 20, commonPiece (g.natAdd 28) f = globalTriple g := by
    decide +kernel
  rw [commonAff, globalAff, h]

theorem active_samples_0 (f : Fin 20) (k : Fin 5) (l : Fin 3) :
    (activeAff 0 k f).evalQ ((face 0 f).vertex l) =
      whitneyQ (fan 0).vertex ((fan 0).face f) ((fan 0).edge (repEdge k)) ((face 0 f).vertex l) -
        ∑ a, coef 0 k a • (commonAff a f).evalQ ((face 0 f).vertex l) := by
  revert f k l
  decide +kernel

theorem active_samples_1 (c : Fin c10Size) (k : Fin 5) (l : Fin 3) :
    (activeAff 1 k (c10Row c)).evalQ ((c10Tri c).vertex l) =
      whitneyQ (fan 1).vertex ((fan 1).face (c10Row c)) ((fan 1).edge (repEdge k))
          ((c10Tri c).vertex l) -
        ∑ a, coef 1 k a • (commonAff a (c10Col c)).evalQ ((c10Tri c).vertex l) := by
  revert c k l
  decide +kernel

theorem active_samples_2 (c : Fin c20Size) (k : Fin 5) (l : Fin 3) :
    (activeAff 2 k (c20Row c)).evalQ ((c20Tri c).vertex l) =
      whitneyQ (fan 2).vertex ((fan 2).face (c20Row c)) ((fan 2).edge (repEdge k))
          ((c20Tri c).vertex l) -
        ∑ a, coef 2 k a • (commonAff a (c20Col c)).evalQ ((c20Tri c).vertex l) := by
  revert c k l
  decide +kernel

theorem active_samples_3 (c : Fin c03Size) (k : Fin 5) (l : Fin 3) :
    (activeAff 3 k (c03Col c)).evalQ ((c03Tri c).vertex l) =
      whitneyQ (fan 3).vertex ((fan 3).face (c03Col c)) ((fan 3).edge (repEdge k))
          ((c03Tri c).vertex l) -
        ∑ a, coef 3 k a • (commonAff a (c03Row c)).evalQ ((c03Tri c).vertex l) := by
  revert c k l
  decide +kernel

end Max.WhitneyFanGeometry
