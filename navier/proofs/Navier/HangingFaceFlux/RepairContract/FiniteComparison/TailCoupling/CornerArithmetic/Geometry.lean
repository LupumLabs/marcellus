import Mathlib.Data.Fin.SuccPredOrder
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational affine interpolation on the two counterclockwise triangles of a tensor cell. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic

structure Sides where
  width : ℚ
  height : ℚ
  width_pos : 0 < width
  height_pos : 0 < height

structure CellNodes (R : Type*) where
  lowerLeft : R
  lowerRight : R
  upperLeft : R
  upperRight : R

def CellNodes.map {R S : Type*} (f : R → S) (u : CellNodes R) : CellNodes S :=
  ⟨f u.lowerLeft, f u.lowerRight, f u.upperLeft, f u.upperRight⟩

/-- Both triangles start at the lower-left corner and use the lower-left–upper-right diagonal. -/
inductive Triangle
  | lower
  | upper
  deriving DecidableEq

@[ext] structure Affine where
  constant : ℚ
  gradient : ℚ × ℚ

def Affine.eval (p : Affine) (z : ℚ × ℚ) : ℚ :=
  p.constant + p.gradient.1 * z.1 + p.gradient.2 * z.2

theorem Affine.eval_segment (p : Affine) (z w : ℚ × ℚ) (r : ℚ) :
    p.eval ((1 - r) * z.1 + r * w.1, (1 - r) * z.2 + r * w.2) =
      (1 - r) * p.eval z + r * p.eval w := by
  unfold eval
  ring

namespace Triangle

/-- In coordinates relative to the lower-left corner, the first vertex is the origin. -/
def otherVertices (t : Triangle) (s : Sides) : (ℚ × ℚ) × (ℚ × ℚ) :=
  match t with
  | .lower => ((s.width, 0), (s.width, s.height))
  | .upper => ((s.width, s.height), (0, s.height))

def otherValues (t : Triangle) (u : CellNodes ℚ) : ℚ × ℚ :=
  match t with
  | .lower => (u.lowerRight, u.upperRight)
  | .upper => (u.upperRight, u.upperLeft)

/-- Horizontal and vertical directed nodal differences for the two affine interpolants. -/
def differences {R : Type*} [Sub R] (t : Triangle) (u : CellNodes R) : R × R :=
  match t with
  | .lower => (u.lowerRight - u.lowerLeft, u.upperRight - u.lowerRight)
  | .upper => (u.upperRight - u.upperLeft, u.upperLeft - u.lowerLeft)

def gradient (t : Triangle) (s : Sides) (u : CellNodes ℚ) : ℚ × ℚ :=
  ((t.differences u).1 / s.width, (t.differences u).2 / s.height)

def interpolate (t : Triangle) (s : Sides) (u : CellNodes ℚ) : Affine :=
  ⟨u.lowerLeft, t.gradient s u⟩

def Fits (t : Triangle) (s : Sides) (u : CellNodes ℚ) (p : Affine) : Prop :=
  p.eval (0, 0) = u.lowerLeft ∧ p.eval (t.otherVertices s).1 = (t.otherValues u).1 ∧
    p.eval (t.otherVertices s).2 = (t.otherValues u).2

@[simp] theorem gradient_x_mul_width (t : Triangle) (s : Sides) (u : CellNodes ℚ) :
    (t.gradient s u).1 * s.width = (t.differences u).1 :=
  div_mul_cancel₀ _ s.width_pos.ne'

@[simp] theorem gradient_y_mul_height (t : Triangle) (s : Sides) (u : CellNodes ℚ) :
    (t.gradient s u).2 * s.height = (t.differences u).2 :=
  div_mul_cancel₀ _ s.height_pos.ne'

theorem interpolate_fits (t : Triangle) (s : Sides) (u : CellNodes ℚ) :
    t.Fits s u (t.interpolate s u) := by
  cases t <;> simp [Fits, interpolate, otherVertices, otherValues, Affine.eval, differences]
  ring

/-- The nodal formulas give the unique affine interpolant on each nondegenerate triangle. -/
theorem eq_interpolate_of_fits (t : Triangle) (s : Sides) (u : CellNodes ℚ) {p : Affine}
    (hp : t.Fits s u p) : p = t.interpolate s u := by
  obtain ⟨h0, h1, h2⟩ := hp
  have hconstant : p.constant = u.lowerLeft := by simpa [Affine.eval] using h0
  have hx : p.gradient.1 * s.width = (t.differences u).1 := by
    cases t <;> simp [Affine.eval, otherVertices, otherValues, differences] at h1 h2 ⊢ <;>
      linarith
  have hy : p.gradient.2 * s.height = (t.differences u).2 := by
    cases t <;> simp [Affine.eval, otherVertices, otherValues, differences] at h1 h2 ⊢ <;>
      linarith
  exact Affine.ext hconstant (Prod.ext ((eq_div_iff s.width_pos.ne').mpr hx)
    ((eq_div_iff s.height_pos.ne').mpr hy))

/-- The common diagonal trace is the linear interpolation of its two shared nodal values. -/
theorem interpolate_diagonal (t : Triangle) (s : Sides) (u : CellNodes ℚ) (r : ℚ) :
    (t.interpolate s u).eval (r * s.width, r * s.height) =
      (1 - r) * u.lowerLeft + r * u.upperRight := by
  obtain ⟨h0, h1, h2⟩ := t.interpolate_fits s u
  have h := (t.interpolate s u).eval_segment (0, 0) (s.width, s.height) r
  have hUR : (t.interpolate s u).eval (s.width, s.height) = u.upperRight := by
    cases t
    · exact h2
    · exact h1
  simpa only [mul_zero, zero_add, h0, hUR] using h

theorem interpolate_bottom (s : Sides) (u : CellNodes ℚ) (r : ℚ) :
    (lower.interpolate s u).eval (r * s.width, 0) =
      (1 - r) * u.lowerLeft + r * u.lowerRight := by
  obtain ⟨h0, h1, _⟩ := lower.interpolate_fits s u
  change (lower.interpolate s u).eval (s.width, 0) = u.lowerRight at h1
  simpa only [mul_zero, zero_add, h0, h1] using
    (lower.interpolate s u).eval_segment (0, 0) (s.width, 0) r

theorem interpolate_right (s : Sides) (u : CellNodes ℚ) (r : ℚ) :
    (lower.interpolate s u).eval (s.width, r * s.height) =
      (1 - r) * u.lowerRight + r * u.upperRight := by
  obtain ⟨_, h0, h1⟩ := lower.interpolate_fits s u
  change (lower.interpolate s u).eval (s.width, 0) = u.lowerRight at h0
  change (lower.interpolate s u).eval (s.width, s.height) = u.upperRight at h1
  simpa only [← add_mul, sub_add_cancel, one_mul, mul_zero, zero_add, h0, h1] using
    (lower.interpolate s u).eval_segment (s.width, 0) (s.width, s.height) r

theorem interpolate_top (s : Sides) (u : CellNodes ℚ) (r : ℚ) :
    (upper.interpolate s u).eval (r * s.width, s.height) =
      (1 - r) * u.upperLeft + r * u.upperRight := by
  obtain ⟨_, h1, h0⟩ := upper.interpolate_fits s u
  change (upper.interpolate s u).eval (0, s.height) = u.upperLeft at h0
  change (upper.interpolate s u).eval (s.width, s.height) = u.upperRight at h1
  simpa only [← add_mul, sub_add_cancel, one_mul, mul_zero, zero_add, h0, h1] using
    (upper.interpolate s u).eval_segment (0, s.height) (s.width, s.height) r

theorem interpolate_left (s : Sides) (u : CellNodes ℚ) (r : ℚ) :
    (upper.interpolate s u).eval (0, r * s.height) =
      (1 - r) * u.lowerLeft + r * u.upperLeft := by
  obtain ⟨h0, _, h1⟩ := upper.interpolate_fits s u
  change (upper.interpolate s u).eval (0, s.height) = u.upperLeft at h1
  simpa only [mul_zero, zero_add, h0, h1] using
    (upper.interpolate s u).eval_segment (0, 0) (0, s.height) r

def twiceSignedArea (t : Triangle) (s : Sides) : ℚ :=
  let (p, q) := t.otherVertices s
  p.1 * q.2 - p.2 * q.1

theorem twiceSignedArea_eq (t : Triangle) (s : Sides) :
    t.twiceSignedArea s = s.width * s.height := by
  cases t <;> simp [twiceSignedArea, otherVertices]

theorem twiceSignedArea_pos (t : Triangle) (s : Sides) : 0 < t.twiceSignedArea s := by
  rw [twiceSignedArea_eq]
  exact mul_pos s.width_pos s.height_pos

def area (t : Triangle) (s : Sides) : ℚ := |t.twiceSignedArea s| / 2

theorem area_eq (t : Triangle) (s : Sides) : t.area s = s.width * s.height / 2 := by
  rw [area, abs_of_pos (t.twiceSignedArea_pos s), twiceSignedArea_eq]

theorem area_pos (t : Triangle) (s : Sides) : 0 < t.area s := by
  rw [area_eq]
  exact div_pos (mul_pos s.width_pos s.height_pos) (by decide)

end Triangle

/-- The connected step polygon, tested at a point in coefficient coordinates. -/
def inCornerPolygon (s t : ℚ) : Prop :=
  (-1 < s ∧ s < 2 ∧ 0 < t ∧ t < 1) ∨ (0 < s ∧ s < 2 ∧ 0 < t ∧ t < 2)

instance (s t : ℚ) : Decidable (inCornerPolygon s t) := by
  unfold inCornerPolygon
  infer_instance

/-- Strictly ordered coordinates; each vertical or horizontal grid line has one index. -/
structure Grid (nx ny : ℕ) where
  x : Fin (nx + 1) → ℚ
  y : Fin (ny + 1) → ℚ
  x_strict : StrictMono x
  y_strict : StrictMono y

namespace Grid

abbrev Cell (nx ny : ℕ) := Fin nx × Fin ny
abbrev NodalValues (R : Type*) (nx ny : ℕ) := Fin (nx + 1) → Fin (ny + 1) → R

variable {nx ny : ℕ}

def sides (grid : Grid nx ny) (c : Cell nx ny) : Sides where
  width := grid.x c.1.succ - grid.x c.1.castSucc
  height := grid.y c.2.succ - grid.y c.2.castSucc
  width_pos := sub_pos.mpr (grid.x_strict Fin.castSucc_lt_succ)
  height_pos := sub_pos.mpr (grid.y_strict Fin.castSucc_lt_succ)

/-- All triangles obtain their corners from the same nodal array. -/
def cellNodes {R : Type*} (u : NodalValues R nx ny) (c : Cell nx ny) : CellNodes R where
  lowerLeft := u c.1.castSucc c.2.castSucc
  lowerRight := u c.1.succ c.2.castSucc
  upperLeft := u c.1.castSucc c.2.succ
  upperRight := u c.1.succ c.2.succ

/-- Parametrize the common vertical edge by the same fraction of its height on each side. -/
theorem vertical_traces_agree (grid : Grid nx ny) (u : NodalValues ℚ nx ny) {i i' : Fin nx}
    (j : Fin ny) (h : i.succ = i'.castSucc) (r : ℚ) :
    (Triangle.lower.interpolate (grid.sides (i, j)) (cellNodes u (i, j))).eval
        ((grid.sides (i, j)).width, r * (grid.sides (i, j)).height) =
      (Triangle.upper.interpolate (grid.sides (i', j)) (cellNodes u (i', j))).eval
        (0, r * (grid.sides (i', j)).height) := by
  simp only [Triangle.interpolate_right, Triangle.interpolate_left, cellNodes, h]

/-- Parametrize the common horizontal edge by the same fraction of its width on each side. -/
theorem horizontal_traces_agree (grid : Grid nx ny) (u : NodalValues ℚ nx ny) (i : Fin nx)
    {j j' : Fin ny} (h : j.succ = j'.castSucc) (r : ℚ) :
    (Triangle.upper.interpolate (grid.sides (i, j)) (cellNodes u (i, j))).eval
        (r * (grid.sides (i, j)).width, (grid.sides (i, j)).height) =
      (Triangle.lower.interpolate (grid.sides (i, j')) (cellNodes u (i, j'))).eval
        (r * (grid.sides (i, j')).width, 0) := by
  simp only [Triangle.interpolate_top, Triangle.interpolate_bottom, cellNodes, h]

def ZeroBoundaryNodes (u : NodalValues ℚ nx ny) : Prop :=
  ∀ i j, i = 0 ∨ i = Fin.last nx ∨ j = 0 ∨ j = Fin.last ny → u i j = 0

/-- Each exterior affine edge vanishes when its two boundary nodes are zero. -/
theorem exterior_traces_zero (grid : Grid nx ny) {u : NodalValues ℚ nx ny}
    (hu : ZeroBoundaryNodes u) (c : Cell nx ny) (r : ℚ) :
    (c.1.castSucc = 0 →
      (Triangle.upper.interpolate (grid.sides c) (cellNodes u c)).eval
        (0, r * (grid.sides c).height) = 0) ∧
    (c.1.succ = Fin.last nx →
      (Triangle.lower.interpolate (grid.sides c) (cellNodes u c)).eval
        ((grid.sides c).width, r * (grid.sides c).height) = 0) ∧
    (c.2.castSucc = 0 →
      (Triangle.lower.interpolate (grid.sides c) (cellNodes u c)).eval
        (r * (grid.sides c).width, 0) = 0) ∧
    (c.2.succ = Fin.last ny →
      (Triangle.upper.interpolate (grid.sides c) (cellNodes u c)).eval
        (r * (grid.sides c).width, (grid.sides c).height) = 0) := by
  refine ⟨fun hl => ?_, fun hr => ?_, fun hb => ?_, fun ht => ?_⟩
  · simp [Triangle.interpolate_left, cellNodes, hu _ _ (Or.inl hl)]
  · simp [Triangle.interpolate_right, cellNodes, hu _ _ (Or.inr (Or.inl hr))]
  · simp [Triangle.interpolate_bottom, cellNodes, hu _ _ (Or.inr (Or.inr (Or.inl hb)))]
  · simp [Triangle.interpolate_top, cellNodes, hu _ _ (Or.inr (Or.inr (Or.inr ht)))]

structure CornerLines (grid : Grid nx ny) : Prop where
  bottom : ∃ j, grid.y j = 0
  left : ∃ i, grid.x i = -1
  verticalStep : ∃ i, grid.x i = 0
  right : ∃ i, grid.x i = 2
  horizontalStep : ∃ j, grid.y j = 1
  top : ∃ j, grid.y j = 2

def xMidpoint (grid : Grid nx ny) (i : Fin nx) : ℚ :=
  (grid.x i.castSucc + grid.x i.succ) / 2

def yMidpoint (grid : Grid nx ny) (j : Fin ny) : ℚ :=
  (grid.y j.castSucc + grid.y j.succ) / 2

/-- Test polygon membership at the cell midpoint. -/
def cornerMask (grid : Grid nx ny) (c : Cell nx ny) : Bool :=
  decide (inCornerPolygon (grid.xMidpoint c.1) (grid.yMidpoint c.2))

private theorem level_outside_cell {n : ℕ} {points : Fin (n + 1) → ℚ}
    (hmono : StrictMono points) (i : Fin n) (k : Fin (n + 1)) :
    points k ≤ points i.castSucc ∨ points i.succ ≤ points k := by
  rcases le_or_gt k i.castSucc with hlo | hhi
  · exact Or.inl (hmono.monotone hlo)
  · have h : i.succ ≤ k := by
      change i.val + 1 ≤ k.val
      have : i.val < k.val := hhi
      omega
    exact Or.inr (hmono.monotone h)

private theorem compare_in_cell {n : ℕ} {points : Fin (n + 1) → ℚ}
    (hmono : StrictMono points) (i : Fin n) {z w level : ℚ} (hlevel : ∃ k, points k = level)
    (hzlo : points i.castSucc < z) (hzhi : z < points i.succ)
    (hwlo : points i.castSucc < w) (hwhi : w < points i.succ) :
    (level < z ↔ level < w) ∧ (z < level ↔ w < level) := by
  obtain ⟨k, rfl⟩ := hlevel
  rcases level_outside_cell hmono i k with hlo | hhi
  · have hz := hlo.trans_lt hzlo
    have hw := hlo.trans_lt hwlo
    exact ⟨iff_of_true hz hw, iff_of_false (not_lt_of_gt hz) (not_lt_of_gt hw)⟩
  · have hz := hzhi.trans_le hhi
    have hw := hwhi.trans_le hhi
    exact ⟨iff_of_false (not_lt_of_gt hz) (not_lt_of_gt hw), iff_of_true hz hw⟩

/-- Aligned breakpoints make the midpoint test valid throughout the open cell. -/
theorem cornerMask_eq_true_iff (grid : Grid nx ny) (lines : grid.CornerLines) (c : Cell nx ny)
    {s t : ℚ} (hslo : grid.x c.1.castSucc < s) (hshi : s < grid.x c.1.succ)
    (htlo : grid.y c.2.castSucc < t) (hthi : t < grid.y c.2.succ) :
    grid.cornerMask c = true ↔ inCornerPolygon s t := by
  have hx := grid.x_strict (Fin.castSucc_lt_succ (i := c.1))
  have hy := grid.y_strict (Fin.castSucc_lt_succ (i := c.2))
  have hxMidLo : grid.x c.1.castSucc < grid.xMidpoint c.1 := by dsimp [xMidpoint]; linarith
  have hxMidHi : grid.xMidpoint c.1 < grid.x c.1.succ := by dsimp [xMidpoint]; linarith
  have hyMidLo : grid.y c.2.castSucc < grid.yMidpoint c.2 := by dsimp [yMidpoint]; linarith
  have hyMidHi : grid.yMidpoint c.2 < grid.y c.2.succ := by dsimp [yMidpoint]; linarith
  have hleft := compare_in_cell grid.x_strict c.1 lines.left hxMidLo hxMidHi hslo hshi
  have hstep := compare_in_cell grid.x_strict c.1 lines.verticalStep hxMidLo hxMidHi hslo hshi
  have hright := compare_in_cell grid.x_strict c.1 lines.right hxMidLo hxMidHi hslo hshi
  have hbottom := compare_in_cell grid.y_strict c.2 lines.bottom hyMidLo hyMidHi htlo hthi
  have hmid := compare_in_cell grid.y_strict c.2 lines.horizontalStep hyMidLo hyMidHi htlo hthi
  have htop := compare_in_cell grid.y_strict c.2 lines.top hyMidLo hyMidHi htlo hthi
  simp only [cornerMask, decide_eq_true_eq, inCornerPolygon, hleft.1, hright.2, hstep.1,
    hbottom.1, hmid.2, htop.2]

end Grid

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic
