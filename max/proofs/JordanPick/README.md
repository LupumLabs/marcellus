# Jordan curve theorem

The Lean sources in this directory come from Rado Kirov's
[JordanPick](https://github.com/rkirov/jordan_pick) at
[commit a8ad958](https://github.com/rkirov/jordan_pick/commit/a8ad9582be65fc929b4d8d119683296e4006e216).
The Lean proof bodies match upstream. The local headers select the Mathlib
imports used by the proofs. The sources are distributed under the
[upstream Apache 2.0 license](LICENSE).

The local library consumes the existing Mathlib pin and Lean toolchain.
`JordanPick.JordanCurve` proves planar separation and identifies the
frontiers of the complementary components. The
[planar disk adapter](../Max/Remeshing/MovingPlanarStaticJordan.lean) applies these results
to the ambient frontier of the authenticated disk and its image.
