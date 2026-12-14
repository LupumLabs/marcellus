import Max.Geometry.DiamondStripModel
import Max.Remeshing.RemeshingProjectionDiamondOrderWide

/-! # The diamond strip model on the wider interval

All parameters are doubled coordinates. `Model`, `read`, `jumpField`, `mesh`, `uncommon` and the
facts about them are those of `Max.DiamondStripModel`. As there, Lean checks the `w` integrals; it
does not check the `Y` integrals behind `m(w)` and the read density, and it does not check the tie
from this model to the Whitney projectors of the physical diamond: the doubling of coordinates, the
reduction by the reflection across the seam, and the identification of `mesh a` with the even part
of the Whitney mass projector at center `a / 2`.

`closed_read_le_wide`: for every word of the projectors `mesh` whose targets have centers in
`[-1/2, 1/2]` (`Visits wideCenters mesh τ w`) and whose last center is `τ w.length = a`, and every
input `x` with `mesh a x = x`, the absolute signed read of `read` is at most the norm of the
orthogonal projection of `read` onto the span of `jumpField a` times the root of twice the loss. No
other hypothesis remains. The proof applies `wide_closed_read_le_odd` with `uncommon` in the role
of `Q`. A word whose centers lie in `[-1/4, 1/4]` also has its centers in `[-1/2, 1/2]`
(`visits_wide_of_centers`), so `closed_read_le_of_wide` gives the conclusion of
`DiamondStripModel.closed_read_le` from `closed_read_le_wide`.

The interval `[-1/2, 1/2]` is a hypothesis of the certificate of
`Max.SimplexBernsteinDiamondWide`: for its frames and fields the forward condition for `fieldHp`
fails at the pair `(-51/100, -1/2)` (`wideForward_fieldHp_fails`). It is not known to be needed for
the bound.
-/

namespace Max.DiamondStripModelWide

open Set RemeshingProjectionCycle RemeshingProjectionGramOrder RemeshingProjectionDiamondOrder
  RemeshingProjectionDiamondOrderWide SimplexBernsteinDiamond DiamondStripModel
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

theorem wideCenters_subset : wideCenters ⊆ Icc (-1 : ℝ) 1 :=
  fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `realizes` restricted to `wideCenters = [-1/2, 1/2]`. -/
theorem realizes_wide : Realizes wideCenters jumpField gram :=
  fun s hs t ht hst => realizes s (wideCenters_subset hs) t (wideCenters_subset ht) hst

/-- For every word of the projectors `mesh` whose targets have centers in `[-1/2, 1/2]`
(`Visits wideCenters mesh τ w`) and whose last center is `τ w.length = a`, and for every input `x`
with `mesh a x = x`, the absolute signed read of `read` is at most the norm of the orthogonal
projection of `read` onto the span of `jumpField a` times the root of twice the loss. -/
theorem closed_read_le_wide (w : List (Projection Model)) (τ : ℕ → ℝ) (a : ℝ) (x : Model)
    (visits : Visits wideCenters mesh τ w) (closed : τ w.length = a) (base : mesh a x = x) :
    |⟪read, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (jumpField a))).starProjection read‖ *
        Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h, wordMap_nil, sub_self, inner_zero_right, abs_zero]
    positivity
  have ha : a ∈ wideCenters := by
    have mem := (visits (w.length - 1) (by omega)).1
    rwa [Nat.sub_add_cancel h, closed] at mem
  exact wide_closed_read_le_odd mesh jumpField realizes_wide
    (fun t _ j => mesh_jumpField t j) uncommon (fun t _ y => uncommon_mesh t y)
    (fun s hs j => Submodule.starProjection_eq_self_iff.mpr
      (jumpField_mem_orthogonal (wideCenters_subset hs) j))
    (fun t ht y hm hq => mem_span_of_fixed (wideCenters_subset ht) hm hq) w τ a 1 read x visits
    closed (fun j => by rw [one_mul, read_jumpField (wideCenters_subset ha) j])
    (Submodule.starProjection_eq_self_iff.mpr read_mem_orthogonal) base

/-- A word whose targets have centers in `[-1/4, 1/4]` has its centers in `[-1/2, 1/2]`. -/
theorem visits_wide_of_centers {P : ℝ → Projection Model} {τ : ℕ → ℝ}
    {w : List (Projection Model)} (visits : Visits centers P τ w) : Visits wideCenters P τ w :=
  fun n hn => ⟨⟨by linarith [(visits n hn).1.1], by linarith [(visits n hn).1.2]⟩,
    (visits n hn).2⟩

/-- The conclusion of `DiamondStripModel.closed_read_le`, for words with centers in
`[-1/4, 1/4]`, from `closed_read_le_wide`. -/
theorem closed_read_le_of_wide (w : List (Projection Model)) (τ : ℕ → ℝ) (a : ℝ) (x : Model)
    (visits : Visits centers mesh τ w) (closed : τ w.length = a) (base : mesh a x = x) :
    |⟪read, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (jumpField a))).starProjection read‖ *
        Real.sqrt (2 * loss w x) :=
  closed_read_le_wide w τ a x (visits_wide_of_centers visits) closed base

end Max.DiamondStripModelWide

/-- info: 'Max.DiamondStripModelWide.closed_read_le_wide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelWide.closed_read_le_wide

/-- info: 'Max.DiamondStripModelWide.closed_read_le_of_wide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelWide.closed_read_le_of_wide
