import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Normed.Module.Basic

/-! # A convex crest region carries at most one maximum (claim P4 of the flow report)

`S` is the crest region written in the coordinates `u = (1 / r_a, 1 / r_b)`, `P` the potential
of the positive charges in these coordinates and `c` the pair of negative charges, so that
`fun u => P u - c ⬝ u` is the planar potential. If `S` is convex and `P` strictly concave
on it, two local maxima on `S` of the potential with the same charges coincide.

This is the Lean half of P4 in `reports/Flow.txt` (the step "Hess_u P negative definite on a
u-convex set gives `StrictConcaveOn`" is not in this file, as the verifier notes in
`reports/FlowCheck.txt`). With the conjecture (U) of the report it gives M ≤ 1 for one-sided
configurations. Written by the flow prover in the fifteenth session (`lean/Cap.lean` of
`max.JVwtkogh`), checked again by its verifier; moved here with narrower imports and a namespace,
the statement and the proof unchanged.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Cap

open Set

theorem eq_of_isLocalMaxOn_of_strictConcaveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {P : E → ℝ} (c : E →L[ℝ] ℝ) (concave : StrictConcaveOn ℝ S P) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) (mx : IsLocalMaxOn (fun u => P u - c u) S x)
    (my : IsLocalMaxOn (fun u => P u - c u) S y) : x = y := by
  have lin : ConvexOn ℝ S (fun u => c u) := (c.toLinearMap.convexOn concave.1)
  have strict : StrictConcaveOn ℝ S (fun u => P u - c u) := concave.sub_convexOn lin
  have gx : IsMaxOn (fun u => P u - c u) S x :=
    IsMaxOn.of_isLocalMaxOn_of_concaveOn hx mx strict.concaveOn
  have gy : IsMaxOn (fun u => P u - c u) S y :=
    IsMaxOn.of_isLocalMaxOn_of_concaveOn hy my strict.concaveOn
  exact strict.eq_of_isMaxOn gx gy hx hy

end Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Cap
