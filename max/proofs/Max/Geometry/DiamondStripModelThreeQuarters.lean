import Max.Geometry.DiamondStripModelWide
import Max.Remeshing.RemeshingProjectionDiamondOrderThreeQuarters

/-! # The diamond strip model on the interval `[-3/4, 3/4]`

All parameters are doubled coordinates. `Model`, `read`, `jumpField`, `mesh`, `uncommon` and the
facts about them are those of `Max.DiamondStripModel`. As there, Lean checks the `w` integrals; it
does not check the `Y` integrals behind `m(w)` and the read density, and it does not check the tie
from this model to the Whitney projectors of the physical diamond: the doubling of coordinates, the
reduction by the reflection across the seam, and the identification of `mesh a` with the even part
of the Whitney mass projector at center `a / 2`.

`closed_read_le_three_quarters`: for every word of the projectors `mesh` whose targets have centers
in `[-3/4, 3/4]` (`Visits tqCenters mesh τ w`) and whose last center is `τ w.length = a`, and every
input `x` with `mesh a x = x`, the absolute signed read of `read` is at most the norm of the
orthogonal projection of `read` onto the span of `jumpField a` times the root of twice the loss.
Its hypotheses are these three. The proof applies `tq_closed_read_le_odd` with `uncommon` in the
role of `Q`. A word whose centers lie in `[-1/2, 1/2]` or in `[-1/4, 1/4]` also has its centers in
`[-3/4, 3/4]` (`visits_three_quarters_of_wide`, `visits_three_quarters_of_centers`), so
`closed_read_le_wide_of_three_quarters` and `closed_read_le_of_three_quarters` give the conclusions
of `DiamondStripModelWide.closed_read_le_wide` and `DiamondStripModel.closed_read_le` from
`closed_read_le_three_quarters`.

The interval `[-3/4, 3/4]` is a hypothesis of the certificate of
`Max.SimplexBernsteinDiamondThreeQuarters`: for its frames the cross entry `(0, 1)` is negative at
the pair `(19/25, 761/1000)` (`tqCross_01_neg`). It is not known to be needed for the bound.
-/

namespace Max.DiamondStripModelThreeQuarters

open Set RemeshingProjectionCycle RemeshingProjectionGramOrder RemeshingProjectionDiamondOrder
  RemeshingProjectionDiamondOrderWide RemeshingProjectionDiamondOrderThreeQuarters
  SimplexBernsteinDiamond DiamondStripModel
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

theorem tqCenters_subset : tqCenters ⊆ Icc (-1 : ℝ) 1 :=
  fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `realizes` restricted to `tqCenters = [-3/4, 3/4]`. -/
theorem realizes_three_quarters : Realizes tqCenters jumpField gram :=
  fun s hs t ht hst => realizes s (tqCenters_subset hs) t (tqCenters_subset ht) hst

/-- For every word of the projectors `mesh` whose targets have centers in `[-3/4, 3/4]`
(`Visits tqCenters mesh τ w`) and whose last center is `τ w.length = a`, and for every input `x`
with `mesh a x = x`, the absolute signed read of `read` is at most the norm of the orthogonal
projection of `read` onto the span of `jumpField a` times the root of twice the loss. -/
theorem closed_read_le_three_quarters (w : List (Projection Model)) (τ : ℕ → ℝ) (a : ℝ)
    (x : Model) (visits : Visits tqCenters mesh τ w) (closed : τ w.length = a)
    (base : mesh a x = x) :
    |⟪read, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (jumpField a))).starProjection read‖ *
        Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h, wordMap_nil, sub_self, inner_zero_right, abs_zero]
    positivity
  have ha : a ∈ tqCenters := by
    have mem := (visits (w.length - 1) (by omega)).1
    rwa [Nat.sub_add_cancel h, closed] at mem
  exact tq_closed_read_le_odd mesh jumpField realizes_three_quarters
    (fun t _ j => mesh_jumpField t j) uncommon (fun t _ y => uncommon_mesh t y)
    (fun s hs j => Submodule.starProjection_eq_self_iff.mpr
      (jumpField_mem_orthogonal (tqCenters_subset hs) j))
    (fun t ht y hm hq => mem_span_of_fixed (tqCenters_subset ht) hm hq) w τ a 1 read x visits
    closed (fun j => by rw [one_mul, read_jumpField (tqCenters_subset ha) j])
    (Submodule.starProjection_eq_self_iff.mpr read_mem_orthogonal) base

/-- A word whose targets have centers in `[-1/2, 1/2]` has its centers in `[-3/4, 3/4]`. -/
theorem visits_three_quarters_of_wide {P : ℝ → Projection Model} {τ : ℕ → ℝ}
    {w : List (Projection Model)} (visits : Visits wideCenters P τ w) :
    Visits tqCenters P τ w :=
  fun n hn => ⟨⟨by linarith [(visits n hn).1.1], by linarith [(visits n hn).1.2]⟩,
    (visits n hn).2⟩

/-- A word whose targets have centers in `[-1/4, 1/4]` has its centers in `[-3/4, 3/4]`. -/
theorem visits_three_quarters_of_centers {P : ℝ → Projection Model} {τ : ℕ → ℝ}
    {w : List (Projection Model)} (visits : Visits centers P τ w) : Visits tqCenters P τ w :=
  fun n hn => ⟨⟨by linarith [(visits n hn).1.1], by linarith [(visits n hn).1.2]⟩,
    (visits n hn).2⟩

/-- The conclusion of `DiamondStripModelWide.closed_read_le_wide`, for words with centers in
`[-1/2, 1/2]`, from `closed_read_le_three_quarters`. -/
theorem closed_read_le_wide_of_three_quarters (w : List (Projection Model)) (τ : ℕ → ℝ) (a : ℝ)
    (x : Model) (visits : Visits wideCenters mesh τ w) (closed : τ w.length = a)
    (base : mesh a x = x) :
    |⟪read, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (jumpField a))).starProjection read‖ *
        Real.sqrt (2 * loss w x) :=
  closed_read_le_three_quarters w τ a x (visits_three_quarters_of_wide visits) closed base

/-- The conclusion of `DiamondStripModel.closed_read_le`, for words with centers in
`[-1/4, 1/4]`, from `closed_read_le_three_quarters`. -/
theorem closed_read_le_of_three_quarters (w : List (Projection Model)) (τ : ℕ → ℝ) (a : ℝ)
    (x : Model) (visits : Visits centers mesh τ w) (closed : τ w.length = a)
    (base : mesh a x = x) :
    |⟪read, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (jumpField a))).starProjection read‖ *
        Real.sqrt (2 * loss w x) :=
  closed_read_le_three_quarters w τ a x (visits_three_quarters_of_centers visits) closed base

end Max.DiamondStripModelThreeQuarters

/-- info: 'Max.DiamondStripModelThreeQuarters.closed_read_le_three_quarters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelThreeQuarters.closed_read_le_three_quarters

/-- info: 'Max.DiamondStripModelThreeQuarters.closed_read_le_wide_of_three_quarters' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelThreeQuarters.closed_read_le_wide_of_three_quarters

/-- info: 'Max.DiamondStripModelThreeQuarters.closed_read_le_of_three_quarters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelThreeQuarters.closed_read_le_of_three_quarters
