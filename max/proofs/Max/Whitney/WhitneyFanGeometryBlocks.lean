import Max.Whitney.WhitneyFanGeometryTie
import Max.Whitney.FanConstantOne

/-!
# Square fan blocks from the affine pieces

The kernel evaluates `pieceMass` of the active pieces to the blocks of
`FanConstantOneData.middleGram`: `block_00` to `block_33` on each fan with itself, and
`block_10`, `block_21`, `block_32`, `block_03`, `block_20` and `block_31` on the children of the
overlays with rows the first fan and columns the second. `load_table` evaluates it for the read
`readQ`, which is `(x, 0)` by `Max.WhitneyFanGeometry.readQ_eval`, against the active pieces of
center `0` to `middleLoad`.
-/

namespace Max.WhitneyFanGeometry

open AffineTriangleOverlap WhitneyOverlapMass AffinePieceField WhitneyFanGeometryData
open FanConstantOne (block)
open FanConstantOneData (middleGram middleLoad)

set_option autoImplicit false

/-- The read `(x, 0)` (checked in `readQ_eval`). -/
def readQ : AffineQ := ⟨(0, 0), !![1, 0; 0, 0]⟩

theorem block_00 : ∀ k l,
    pieceMass (face 0) id id (activeAff 0 k) (activeAff 0 l) = block middleGram 0 0 k l := by
  decide +kernel

theorem block_11 : ∀ k l,
    pieceMass (face 1) id id (activeAff 1 k) (activeAff 1 l) = block middleGram 1 1 k l := by
  decide +kernel

theorem block_22 : ∀ k l,
    pieceMass (face 2) id id (activeAff 2 k) (activeAff 2 l) = block middleGram 2 2 k l := by
  decide +kernel

theorem block_33 : ∀ k l,
    pieceMass (face 3) id id (activeAff 3 k) (activeAff 3 l) = block middleGram 3 3 k l := by
  decide +kernel

theorem block_10 : ∀ k l,
    pieceMass c10Tri c10Row c10Col (activeAff 1 k) (activeAff 0 l) =
      block middleGram 1 0 k l := by
  decide +kernel

theorem block_21 : ∀ k l,
    pieceMass c21Tri c21Row c21Col (activeAff 2 k) (activeAff 1 l) =
      block middleGram 2 1 k l := by
  decide +kernel

theorem block_32 : ∀ k l,
    pieceMass c32Tri c32Row c32Col (activeAff 3 k) (activeAff 2 l) =
      block middleGram 3 2 k l := by
  decide +kernel

theorem block_03 : ∀ k l,
    pieceMass c03Tri c03Row c03Col (activeAff 0 k) (activeAff 3 l) =
      block middleGram 0 3 k l := by
  decide +kernel

theorem block_20 : ∀ k l,
    pieceMass c20Tri c20Row c20Col (activeAff 2 k) (activeAff 0 l) =
      block middleGram 2 0 k l := by
  decide +kernel

theorem block_31 : ∀ k l,
    pieceMass c31Tri c31Row c31Col (activeAff 3 k) (activeAff 1 l) =
      block middleGram 3 1 k l := by
  decide +kernel

theorem load_table : ∀ k,
    pieceMass (face 0) id id (fun _ => readQ) (activeAff 0 k) = middleLoad k := by
  decide +kernel

end Max.WhitneyFanGeometry
