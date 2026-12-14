import Navier.HangingFaceFlux.Quadtree.RingComposition

/-! The parent-loss form of a coarsened parent and the joint ring form of a kept square, in exact
rational normals. With the four internal ties and a common child source, `parentChange` is
`side P ^ 2` times `m4` of the half defects plus `2/3` of the squared circulation offset
(`parentChange_eq_m4`). Under `FreshParents`, weak coarsening, with no rings, changes the fresh
field by exactly the parent changes (`coarsenWeak_change`). -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side)
open Cell

/-- The four internal continuities of the children of `P` and a common child source. -/
structure ParentTied (u : Field) (P : Cell) : Prop where
  x0 : u (P.child 0 0) .east = u (P.child 1 0) .west
  x1 : u (P.child 0 1) .east = u (P.child 1 1) .west
  y0 : u (P.child 0 0) .north = u (P.child 0 1) .south
  y1 : u (P.child 1 0) .north = u (P.child 1 1) .south
  src10 : net u (P.child 1 0) = net u (P.child 0 0)
  src11 : net u (P.child 1 1) = net u (P.child 0 0)
  src01 : net u (P.child 0 1) = net u (P.child 0 0)

instance (u : Field) (P : Cell) : Decidable (ParentTied u P) :=
  decidable_of_iff (u (P.child 0 0) .east = u (P.child 1 0) .west ∧
      u (P.child 0 1) .east = u (P.child 1 1) .west ∧
      u (P.child 0 0) .north = u (P.child 0 1) .south ∧
      u (P.child 1 0) .north = u (P.child 1 1) .south ∧
      net u (P.child 1 0) = net u (P.child 0 0) ∧ net u (P.child 1 1) = net u (P.child 0 0) ∧
      net u (P.child 0 1) = net u (P.child 0 0))
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
      fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- The parent-loss form on the half defects `d`. -/
def m4 (d : Side → ℚ) : ℚ :=
  (31 * (d .west ^ 2 + d .east ^ 2 + d .south ^ 2 + d .north ^ 2) - 2 * d .west * d .east -
    2 * d .south * d .north + 18 * (d .west + d .east) * (d .south + d .north)) / 96

/-- Circulation coordinate of the internal faces of the children of `P`, in the orientation of
`circ`. -/
def circCoord (u : Field) (P : Cell) : ℚ :=
  (u (P.child 0 0) .east + u (P.child 1 0) .north - u (P.child 0 1) .east -
    u (P.child 0 0) .north) / 4

/-- The circulation coordinate that minimizes the right side of `parentChange_eq_m4` for half
defects `d`. -/
def circStar (d : Side → ℚ) : ℚ := (d .west + d .east - d .south - d .north) / 8

/-- The parent-loss identity. With the four internal ties and a common child source,
`parentChange u P` is `side P ^ 2 * (m4 δ + 2/3 * (circCoord u P - circStar δ) ^ 2)` for the half
defects `δ = halfDefect u P`. -/
theorem parentChange_eq_m4 {u : Field} {P : Cell} (h : ParentTied u P) :
    parentChange u P = side P ^ 2 * (m4 (halfDefect u P) +
      2 / 3 * (circCoord u P - circStar (halfDefect u P)) ^ 2) := by
  obtain ⟨x0, x1, y0, y1, s10, s11, s01⟩ := h
  unfold net at s10 s11 s01
  simp only [parentChange, kidIndex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    side_child, meanSq, prolong, avgFaces, sideKids, halfDefect, m4, circCoord, circStar,
    sideVal_west, sideVal_east, sideVal_south, sideVal_north, if_true, Fin.isValue, one_ne_zero,
    if_false]
  rw [← x0, ← x1, ← y0, ← y1] at *
  have e10 : u (P.child 1 0) .east = u (P.child 0 0) .east - u (P.child 0 0) .west +
      u (P.child 0 0) .north - u (P.child 0 0) .south + u (P.child 0 0) .east -
      u (P.child 1 0) .north + u (P.child 1 0) .south := by linarith
  have e11 : u (P.child 1 1) .east = u (P.child 0 0) .east - u (P.child 0 0) .west +
      u (P.child 0 0) .north - u (P.child 0 0) .south + u (P.child 0 1) .east -
      u (P.child 1 1) .north + u (P.child 1 0) .north := by linarith
  have e01 : u (P.child 0 1) .north = u (P.child 0 0) .east - u (P.child 0 0) .west +
      u (P.child 0 0) .north - u (P.child 0 0) .south - u (P.child 0 1) .east +
      u (P.child 0 1) .west + u (P.child 0 0) .north := by linarith
  rw [e10, e11, e01]
  ring

/-- `m4 d - Σ d ^ 2 / 8` as a nonnegative combination of squares. -/
theorem m4_sub_eq (d : Side → ℚ) :
    m4 d - (d .west ^ 2 + d .east ^ 2 + d .south ^ 2 + d .north ^ 2) / 8 =
      (9 * (d .west + d .east + d .south + d .north) ^ 2 + 10 * (d .west - d .east) ^ 2 +
        10 * (d .south - d .north) ^ 2) / 96 := by
  unfold m4; ring

theorem m4_ge (d : Side → ℚ) :
    (d .west ^ 2 + d .east ^ 2 + d .south ^ 2 + d .north ^ 2) / 8 ≤ m4 d := by
  have := m4_sub_eq d
  have : 0 ≤ (9 * (d .west + d .east + d .south + d .north) ^ 2 + 10 * (d .west - d .east) ^ 2 +
      10 * (d .south - d .north) ^ 2) / 96 := by positivity
  linarith

/-- Equality in `m4_ge` on the half defects `(1, 1, -1, -1)`. -/
theorem m4_eq_at_sharp : m4 (sideVal 1 1 (-1) (-1)) = 4 / 8 := by
  norm_num [m4]

/-- With the four internal ties and a common child source, `parentChange u P` is at least
`side P ^ 2 * m4 δ`. -/
theorem parentChange_ge_m4 {u : Field} {P : Cell} (h : ParentTied u P) :
    side P ^ 2 * m4 (halfDefect u P) ≤ parentChange u P := by
  rw [parentChange_eq_m4 h]
  have := sq_nonneg (circCoord u P - circStar (halfDefect u P))
  have := sq_nonneg (side P)
  nlinarith

/-- With no condition on the children, `parentChange u P` is at least `side P ^ 2 * Σ δ ^ 2 / 8`:
`ring_costs_le_parent` rearranged. -/
theorem parentChange_ge_sum_sq (u : Field) (P : Cell) :
    side P ^ 2 * (halfDefect u P .west ^ 2 + halfDefect u P .east ^ 2 +
      halfDefect u P .south ^ 2 + halfDefect u P .north ^ 2) / 8 ≤ parentChange u P := by
  have := ring_costs_le_parent u P
  linarith

/-! ## The joint ring form of a kept square -/

/-- The joint ring form: `side B ^ 2 * h4 x` is the energy on the children of `B` of the four
splits of `B` with coefficients `x` (`energy_splits_eq_h4`). -/
def h4 (x : Side → ℚ) : ℚ :=
  (2 * (x .west ^ 2 + x .east ^ 2 + x .south ^ 2 + x .north ^ 2) +
    (x .west + x .east) * (x .south + x .north)) / 6

theorem energy_splits_eq_h4 (B : Cell) (x : Side → ℚ) :
    energy B.children (fun c σ => x .west * split .west B c σ + x .east * split .east B c σ +
      x .south * split .south B c σ + x .north * split .north B c σ) 0 = side B ^ 2 * h4 x := by
  simp only [energy, children, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    side_child, split, child_eq_child, meanSq, h4]
  simp
  ring

/-- The joint ring form is at most half the sum of squares (equality on `(1, 1, 1, 1)`:
`h4_eq_at_sharp`). -/
theorem h4_le (x : Side → ℚ) :
    h4 x ≤ (x .west ^ 2 + x .east ^ 2 + x .south ^ 2 + x .north ^ 2) / 2 := by
  unfold h4
  nlinarith [sq_nonneg (x .west + x .east - x .south - x .north), sq_nonneg (x .west - x .east),
    sq_nonneg (x .south - x .north)]

theorem h4_eq_at_sharp : h4 (sideVal 1 1 1 1) = 4 / 2 := by
  norm_num [h4]

/-! ## Weak coarsening -/

/-- Weak coarsening: each parent of `Ps` carries the means of its child halves, every other cell
the fresh field. -/
def coarsenWeak (u : Field) (Ps : List Cell) : Field := coarsenField u Ps []

theorem coarsenWeak_off {u : Field} {Ps : List Cell} {c : Cell} (h : c ∉ Ps) :
    coarsenWeak u Ps c = u c := by
  funext σ
  simp [coarsenWeak, coarsenField, h, jointDelta]

/-- Under `FreshParents L Ps` the squared change over `L` from the fresh field to `coarsenWeak`,
read on the fresh mesh, is the sum of the parent changes: `jointChange_eq_energy` with no
rings. -/
theorem coarsenWeak_change (u : Field) {L Ps : List Cell} (hf : FreshParents L Ps) :
    energy L (onFresh Ps (coarsenWeak u Ps)) u = (Ps.map (parentChange u)).sum := by
  have hs : RingSurvives L Ps [] := by simp [RingSurvives, ringKept]
  rw [coarsenWeak, jointChange_eq_energy u hf hs]
  simp [jointChange, ringKept, energy]

end Navier.HangingFaceFlux.Quadtree
