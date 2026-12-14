import Max.Whitney.WhitneyFanGeometryTie

/-!
# Orthogonality of the square fan active pieces, centers 0 and 1

For each field `k`, the kernel evaluates `pieceMass` of the active pieces of center `0` and of
center `1` against every common piece to zero on the children of the certificate of that fan
with fan `0` (fan `0` with itself for center `0`). `Max.WhitneyFanGeometry` turns these sums
into the vanishing integrals that make the active fields orthogonal to the common space.
-/

namespace Max.WhitneyFanGeometry

open AffineTriangleOverlap AffinePieceField WhitneyFanGeometryData

set_option autoImplicit false

theorem orth_0_0 : ∀ a, pieceMass (face 0) id id (activeAff 0 0) (commonAff a) = 0 := by
  decide +kernel

theorem orth_0_1 : ∀ a, pieceMass (face 0) id id (activeAff 0 1) (commonAff a) = 0 := by
  decide +kernel

theorem orth_0_2 : ∀ a, pieceMass (face 0) id id (activeAff 0 2) (commonAff a) = 0 := by
  decide +kernel

theorem orth_0_3 : ∀ a, pieceMass (face 0) id id (activeAff 0 3) (commonAff a) = 0 := by
  decide +kernel

theorem orth_0_4 : ∀ a, pieceMass (face 0) id id (activeAff 0 4) (commonAff a) = 0 := by
  decide +kernel

theorem orth_1_0 : ∀ a, pieceMass c10Tri c10Row c10Col (activeAff 1 0) (commonAff a) = 0 := by
  decide +kernel

theorem orth_1_1 : ∀ a, pieceMass c10Tri c10Row c10Col (activeAff 1 1) (commonAff a) = 0 := by
  decide +kernel

theorem orth_1_2 : ∀ a, pieceMass c10Tri c10Row c10Col (activeAff 1 2) (commonAff a) = 0 := by
  decide +kernel

theorem orth_1_3 : ∀ a, pieceMass c10Tri c10Row c10Col (activeAff 1 3) (commonAff a) = 0 := by
  decide +kernel

theorem orth_1_4 : ∀ a, pieceMass c10Tri c10Row c10Col (activeAff 1 4) (commonAff a) = 0 := by
  decide +kernel

end Max.WhitneyFanGeometry
