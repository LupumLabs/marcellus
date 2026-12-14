import Navier.HangingFaceFlux.NineCell.RepairGeometry.Admission

/-! Reference edge coordinates and positively oriented face circulation for the relative curl. -/

namespace Navier.HangingFaceFlux.NineCell.Octree.Excess.RelativeCurl

/-- The first and second tangential axes in the positive orientation of a coordinate face. -/
def p (t : Fin 3) : Fin 3 := ![1, 2, 0] t

def q (t : Fin 3) : Fin 3 := p (p t)

@[simp] theorem p_p (t : Fin 3) : p (p t) = q t := rfl

@[simp] theorem p_q (t : Fin 3) : p (q t) = t := by fin_cases t <;> rfl

@[simp] theorem q_p (t : Fin 3) : q (p t) = t := by fin_cases t <;> rfl

@[simp] theorem q_q (t : Fin 3) : q (q t) = p t := by fin_cases t <;> rfl

@[simp] theorem p_ne_axis (t : Fin 3) : p t ≠ t := by fin_cases t <;> decide

@[simp] theorem q_ne_axis (t : Fin 3) : q t ≠ t := by fin_cases t <;> decide

@[simp] theorem p_ne_q (t : Fin 3) : p t ≠ q t := by fin_cases t <;> decide

/-- Positive-axis line integrals on a child. The two transverse bits to `t` are on `p t, q t`. -/
abbrev CellLines := Fin 3 → Fin 2 → Fin 2 → ℚ

abbrev ChildBits := Fin 3 → Fin 2

theorem axis_cases (s t : Fin 3) : s = t ∨ s = p t ∨ s = q t := by
  fin_cases s <;> fin_cases t <;> decide

@[simp] theorem flip_flip (b : Fin 2) : 1 - (1 - b) = b := by fin_cases b <;> rfl

@[simp] theorem flip_ne (b : Fin 2) : 1 - b ≠ b := by fin_cases b <;> decide

/-- The upper- and lower-face signs associated with the midpoint of a bisected interval. -/
def midpointSign (b : Fin 2) : ℚ := if b = 0 then 1 else -1

@[simp] theorem side_childAt (B : Cube) (b : ChildBits) :
    side (RepairGeometry.childAt B b) = side B / 2 := by
  change 1 / (2 : ℚ) ^ (B.l + 1) = (1 / (2 : ℚ) ^ B.l) / 2
  rw [pow_succ, div_div]

/-- The line integral of the tangent `d` on one of the two edges of face `(t,e)` parallel to it.
For `d = 0` the edge is along `p t` and its bit `k` is along `q t`. For `d = 1` the edge is
along `q t` and `k` is along `p t`. -/
def traceLine (a : CellLines) (t : Fin 3) (e d k : Fin 2) : ℚ :=
  if d = 0 then a (p t) k e else a (q t) e k

/-- The tangential polynomial on a face, evaluated at local transverse coordinate `x`.
Its endpoint values divide the corresponding line integrals by the child side `h`. -/
def tangentialTrace (h : ℚ) (a : CellLines) (t : Fin 3) (e d : Fin 2) (x : ℚ) : ℚ :=
  ((1 - x) * traceLine a t e d 0 + x * traceLine a t e d 1) / h

/-- Integrated normal curl, with the positive coordinate normal on either side of the cube. -/
def circulation (a : CellLines) (t : Fin 3) (e : Fin 2) : ℚ :=
  (traceLine a t e 1 1 - traceLine a t e 1 0) - (traceLine a t e 0 1 - traceLine a t e 0 0)

/-- The `Flux` face coordinate is the integrated circulation divided by the face area `h²`. -/
def curlNormal (h : ℚ) (a : CellLines) (t : Fin 3) (e : Fin 2) : ℚ :=
  circulation a t e / h ^ 2

end Navier.HangingFaceFlux.NineCell.Octree.Excess.RelativeCurl
