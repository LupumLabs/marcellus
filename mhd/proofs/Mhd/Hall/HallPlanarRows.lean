import Mhd.Hall.HallPlanarStencil
import Mathlib.Tactic.Eval

/-!
# Compact integer data for the two axial midpoints

An alternative rational construction for the planar obstruction. Solving
the polarized scalar equation for the center with a prescribed difference
gives the two edge primitives below. Their curls are the midpoint numerators.
The kernel checks the common data on every row and the zero strips needed
to extend the computation to larger periods.
-/

namespace Mhd.HallPlanarPair

abbrev Tile := Plane 13

private def readRows (r : Array (Array ℤ)) : Tile :=
  fun i j ↦ (r[i.val]!)[j.val]!

local macro "rows% " f:term : term =>
  `(readRows (eval% Array.ofFn fun i ↦ Array.ofFn fun j ↦ ($f : Tile) i j))

def edgeX : Tile := fun i j ↦
  if i.val = 2 then #[0, 0, 0, -7136, -560, 112, 2848, 1136, 1136][j.val]?.getD 0
  else 0

def edgeY (s : Bool) : Tile := fun i j ↦
  let b : ℤ := if s then 65 else -65
  let r : Array (Array ℤ) := #[
    #[], #[], #[],
    #[0, 0, -7136, 6576, 672, 2736, -1712, 0, -1136],
    #[0, 0, -5056, 4384, 2752, 544, 368, 0, -1136],
    #[0, 0, -1056, 4384, 2112-b, 1376, 848, 0, -656],
    #[0, 0, -1056, 2192, 2464, -688+b, -336-b, 0, -2656],
    #[0, 0, 0, 2192, 2816, -688+b, 2112, 0, -2656],
    #[0, 0, 0, 0, 1408, 0, 0, 0, -6880],
    #[0, 0, 0, 0, 1408, 0, 0, 0, -6880]]
  (r[i.val]?.getD #[])[j.val]?.getD 0

private def edgeCurl (s : Bool) : Tile := fun i j ↦
  edgeY s (finRotate 13 i) j - edgeY s i j - (edgeX i (finRotate 13 j) - edgeX i j)

def stageRows (s : Bool) : Tile :=
  if s then rows% (edgeCurl true) else rows% (edgeCurl false)

theorem stageRows_curl : ∀ s i j, edgeY s (finRotate 13 i) j - edgeY s i j -
    (edgeX i (finRotate 13 j) - edgeX i j) = stageRows s i j := by decide +kernel

theorem stageRows_ne : stageRows true 4 4 ≠ stageRows false 4 4 := by decide +kernel

private def smoothRows (s : Bool) : Tile :=
  if s then rows% (sx (sy (stageRows true))) else rows% (sx (sy (stageRows false)))

private theorem smooth_checked : ∀ s, sx (sy (stageRows s)) = smoothRows s := by decide +kernel

private def data (s : Bool) : Tile :=
  (4160 : ℤ) • stageRows s -
    (dx (dy (stageRows s) * smoothRows s) - dy (dx (stageRows s) * smoothRows s))

def startRows : Tile := rows% (data true)

theorem startRows_eq (s : Bool) :
    (4160 : ℤ) • stageRows s - stencil (stageRows s) = startRows := by
  rw [stencil, smooth_checked]
  change data s = startRows
  exact (show ∀ b, data b = startRows from by decide +kernel) s

/-- Both sides of the seam vanish, including the preceding row and column. -/
abbrev Padded (f : Tile) : Prop :=
  ∀ i, f i 0 = 0 ∧ f i 11 = 0 ∧ f i 12 = 0 ∧ f 0 i = 0 ∧ f 11 i = 0 ∧ f 12 i = 0

theorem edges_padded : Padded edgeX ∧ ∀ s, Padded (edgeY s) := by decide +kernel

theorem stage_padded : ∀ s, Padded (stageRows s) := by decide +kernel

theorem sy_padded : ∀ s, Padded (sy (stageRows s)) := by decide +kernel

theorem flux_padded (s : Bool) :
    Padded (dy (stageRows s) * sx (sy (stageRows s))) ∧
    Padded (dx (stageRows s) * sx (sy (stageRows s))) := by
  rw [smooth_checked]
  exact (show ∀ b, Padded (dy (stageRows b) * smoothRows b) ∧
    Padded (dx (stageRows b) * smoothRows b) from by decide +kernel) s

theorem start_padded : Padded startRows := by decide +kernel

theorem start_sq : (∑ i, ∑ j, startRows i j ^ 2) = 9621014907830514 := by decide +kernel

end Mhd.HallPlanarPair
