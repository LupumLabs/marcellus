import Max.Whitney.WhitneyFanGeometryTie

/-!
# Orthogonality of the square fan active pieces, centers 2 and 3

For each field `k`, the kernel evaluates `pieceMass` of the active pieces of center `2` and of
center `3` against every common piece to zero on the children of the certificate of that fan
with fan `0` (the overlay with rows fan `0` and columns fan `3` for center `3`).
`Max.WhitneyFanGeometry` turns these sums into the vanishing integrals that make the active
fields orthogonal to the common space.
-/

namespace Max.WhitneyFanGeometry

open AffineTriangleOverlap AffinePieceField WhitneyFanGeometryData

set_option autoImplicit false

theorem orth_2_0 : ∀ a, pieceMass c20Tri c20Row c20Col (activeAff 2 0) (commonAff a) = 0 := by
  decide +kernel

theorem orth_2_1 : ∀ a, pieceMass c20Tri c20Row c20Col (activeAff 2 1) (commonAff a) = 0 := by
  decide +kernel

theorem orth_2_2 : ∀ a, pieceMass c20Tri c20Row c20Col (activeAff 2 2) (commonAff a) = 0 := by
  decide +kernel

theorem orth_2_3 : ∀ a, pieceMass c20Tri c20Row c20Col (activeAff 2 3) (commonAff a) = 0 := by
  decide +kernel

theorem orth_2_4 : ∀ a, pieceMass c20Tri c20Row c20Col (activeAff 2 4) (commonAff a) = 0 := by
  decide +kernel

theorem orth_3_0 : ∀ a, pieceMass c03Tri c03Row c03Col (commonAff a) (activeAff 3 0) = 0 := by
  decide +kernel

theorem orth_3_1 : ∀ a, pieceMass c03Tri c03Row c03Col (commonAff a) (activeAff 3 1) = 0 := by
  decide +kernel

theorem orth_3_2 : ∀ a, pieceMass c03Tri c03Row c03Col (commonAff a) (activeAff 3 2) = 0 := by
  decide +kernel

theorem orth_3_3 : ∀ a, pieceMass c03Tri c03Row c03Col (commonAff a) (activeAff 3 3) = 0 := by
  decide +kernel

theorem orth_3_4 : ∀ a, pieceMass c03Tri c03Row c03Col (commonAff a) (activeAff 3 4) = 0 := by
  decide +kernel

end Max.WhitneyFanGeometry
