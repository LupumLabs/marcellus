import Mhd.Bridges.RankOneKypMomentSparse

/-! Sparse leaf replay and independently checked assembly of indexed leaves. -/

namespace Mhd.RankOneKypMomentCover.Sparse

open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open Mhd.Certificates.PositiveDefinite Bernstein

/-- The inexpensive conditions can be checked for all leaves together. -/
def admissible (margin : ℕ) (c : Cell) (rows : List Row) : Bool :=
  decide (0 < margin ∧ 0 < rows.length ∧ rows.length ≤ 32 ∧
    0 < c.rho.lo.val ∧ 5 * c.rho.hi.val < 7 * 192000 ∧
    c.rho.lo.val < c.rho.hi.val ∧ c.t.lo.val < c.t.hi.val)

/-- The proposed indexed box must equal the actual box on the traversal stack. -/
def matchesBox {ι : Type} (boxes : ι → Cell) (c : Cell) (n : ι) : Bool :=
  Traversal.sameCell c (boxes n)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem leaf {c : Cell} {rows : List Row} {margin : ℕ}
    (h : admissible margin c rows = true)
    (hmats : ∀ i j, check (coeff c (shifted rows margin) i j) = true) : Excludes E c := by
  simp only [admissible, decide_eq_true_eq] at h
  obtain ⟨hm, _, _, hl, hu, hbox⟩ := h
  exact Replay.excludes hm hl hu hbox (shifted_eval rows margin) hmats

/-- Geometry is independent of the method used to certify each box. -/
theorem indexed {ι : Type} {region : Region} {nodes : List (Traversal.Node ι)}
    {boxes : ι → Cell} (geometry : Traversal.check (matchesBox boxes) region nodes = true)
    (leaves : ∀ n, Excludes E (boxes n)) : Covered E region := by
  refine Traversal.sound (fun c n h => ?_) geometry
  rw [Traversal.eq_of_sameCell (d := boxes n) h]
  exact leaves n

/-- Geometry, domain checks and per-leaf arithmetic can be verified independently.
All three checks use the same indexed boxes. -/
theorem cover {ι : Type} {region : Region} {nodes : List (Traversal.Node ι)}
    {boxes : ι → Cell} {rows : ι → List Row} {margin : ℕ}
    (geometry : Traversal.check (matchesBox boxes) region nodes = true)
    (domains : ∀ n, admissible margin (boxes n) (rows n) = true)
    (matrices : ∀ n i j, check (coeff (boxes n) (shifted (rows n) margin) i j) = true) :
    Covered E region :=
  indexed geometry fun n => leaf (domains n) (matrices n)

end Mhd.RankOneKypMomentCover.Sparse
