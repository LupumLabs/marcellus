import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectRay
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Mirror

/-! # Exclusion for opposite corners of a rectangle

The marks form one diagonal, the observations the other. Equal diagonal lengths
and a common midpoint replace any equalities between marked distances. In
particular neither observation need be on the perpendicular bisector.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rectangle

open Electrostatics Challenge Jet Inversion Angular Pencil Cone Exclusion Actual
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x y p a b : V}

/-- The direction on the inverted ray, in the scale used by Pencil. -/
def direction (x y p : V) : V := (ratio x y p)⁻¹ • chart x y p

theorem unit (xy : x ≠ y) (px : p ≠ x) (py : p ≠ y) :
    radius (y - x) * radius (direction x y p) = 1 := by
  have hp := ratio_pos px py
  rw [direction, radius_smul (inv_pos.mpr hp).le, mul_left_comm, ← ratio_eq xy py,
    inv_mul_cancel₀ hp.ne']

private theorem mul_dot (v z : V) (c : ℝ) : dot v (c • z) = c * dot v z := by
  simp [dot]
  ring

private theorem add_dot (v z w : V) : dot v (z + w) = dot v z + dot v w := by
  simp [dot]
  ring

private theorem dot_self (v : V) : dot v v = radius v ^ 2 := by
  rw [radius_sq]
  unfold dot
  ring

/-- A right angle at p places its inverted image perpendicular to y−x. -/
theorem horizontal (xy : x ≠ y) (py : p ≠ y) (hp : dot (p - x) (p - y) = 0) :
    dot (y - x) (direction x y p) = 0 := by
  have h := radius_pos (sub_ne_zero.mpr xy.symm)
  have k := radius_pos (sub_ne_zero.mpr py)
  have e : dot (y - x) (p - y) = -(radius (p - y) ^ 2) := by
    rw [radius_sq]
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hp ⊢
    linear_combination hp
  rw [direction, mul_dot, chart, add_dot, anchor, invert, invert, mul_dot, mul_dot, dot_self, e]
  field_simp
  ring

theorem vertical (px : p ≠ x) (py : p ≠ y) :
    dot (twist (y - x)) (direction x y p) =
      dot (twist (y - x)) (p - y) / (radius (p - x) * radius (p - y)) := by
  have h := radius_pos (sub_ne_zero.mpr px)
  have k := radius_pos (sub_ne_zero.mpr py)
  have e (d : V) : dot (twist d) d = 0 := by simp [dot, twist]; ring
  rw [direction, mul_dot, chart, add_dot, anchor, invert, invert, mul_dot, mul_dot, e,
    mul_zero, zero_add, ratio]
  field_simp

private theorem swap_dist (h : a + b = x + y) : radius (a - x) = radius (b - y) := by
  have e : a - x = -(b - y) := by rw [eq_sub_iff_add_eq.mpr h]; abel
  rw [e]
  simp only [radius, Prod.fst_neg, Prod.snd_neg, neg_sq]

theorem reciprocal (h : a + b = x + y) : ratio x y b = 1 / ratio x y a := by
  rw [ratio, ratio, swap_dist h, swap_dist (h.trans (add_comm x y)), one_div, inv_div]

theorem reflected (h : a + b = x + y)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :
    dot (twist (y - x)) (direction x y b) =
      -dot (twist (y - x)) (direction x y a) := by
  have e : dot (twist (y - x)) (b - y) = -dot (twist (y - x)) (a - y) := by
    rw [eq_sub_iff_add_eq.mpr h]
    simp only [twist, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    ring
  rw [vertical bx by', vertical ax ay, swap_dist h, swap_dist (h.trans (add_comm x y)), e,
    mul_comm (radius (b - x)), neg_div]

/-- Equal diagonals with a common midpoint make the angle at each mark right. -/
theorem right_angle (h : a + b = x + y) (len : radius (b - a) = radius (y - x)) :
    dot (a - x) (a - y) = 0 ∧ dot (b - x) (b - y) = 0 := by
  have e := congrArg (fun t : ℝ => t ^ 2) len
  rw [radius_sq, radius_sq] at e
  have ha := eq_sub_iff_add_eq.mpr h
  rw [ha] at e ⊢
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at e ⊢
  constructor <;> linear_combination e / 4

private theorem oriented (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x)
    (by' : b ≠ y) (h : a + b = x + y) (ha : dot (a - x) (a - y) = 0)
    (hb : dot (b - x) (b - y) = 0) (angle : dot (twist (y - x)) (direction x y a) = 1)
    (hn : ratio x y a ≠ 1) :
    ∃ L, Fits (y - x) (chart x y a) (chart x y b) L := by
  have e : dot (twist (y - x)) (direction x y b) = -1 := by
    rw [reflected h ax ay bx by', angle]
  have hL := RectRay.fits (sub_ne_zero.mpr xy.symm) (ratio_pos ax ay) hn
    (unit xy ax ay) (unit xy bx by') (horizontal xy ay ha) angle (horizontal xy by' hb) e
  rw [← reciprocal h, direction, direction, smul_inv_smul₀ (ratio_pos ax ay).ne',
    smul_inv_smul₀ (ratio_pos bx by').ne'] at hL
  exact ⟨_, hL⟩

/-- A global certificate for every noncoincident pair of opposite corners of
a rectangle. The two marks are the endpoints of the other diagonal. -/
theorem separates (opp : Opposite a b x y) (h : a + b = x + y)
    (len : radius (b - a) = radius (y - x)) :
    ∃ L, Certificate x y a b L := by
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  by_cases hn : ratio x y a = 1
  · have e := (div_eq_one_iff_eq (radius_pos (sub_ne_zero.mpr ay)).ne').mp hn
    have e' : radius (b - x) = radius (b - y) := by
      rw [← swap_dist h, ← swap_dist (h.trans (add_comm x y)), e]
    exact ⟨_, Mirror.certificate xy ax ay bx by' e e'⟩
  obtain ⟨ha, hb⟩ := right_angle h len
  have v := Angular.unit (unit xy ax ay)
  rw [horizontal xy ay ha, zero_pow (by decide : 2 ≠ 0), zero_add, ← one_pow 2] at v
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp v with plus | minus
  · obtain ⟨L, fit⟩ := oriented xy ax ay bx by' h ha hb plus hn
    exact ⟨L, (certificate_iff opp).mpr fit⟩
  have e : dot (twist (y - x)) (direction x y b) = 1 := by
    rw [reflected h ax ay bx by', minus, neg_neg]
  have hn' : ratio x y b ≠ 1 := by
    rw [reciprocal h, one_div, Ne, inv_eq_one]
    exact hn
  obtain ⟨L, ne, pos, l, r⟩ := oriented xy bx by' ax ay ((add_comm b a).trans h) hb ha e hn'
  exact ⟨L, (certificate_iff opp).mpr ⟨ne, pos, r, l⟩⟩

/-- Signed planar source sums cannot be dominant at both remaining corners. -/
theorem no_dominant_pair {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ}
    (opp : Opposite a b x y) (h : a + b = x + y)
    (len : radius (b - a) = radius (y - x))
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, p j ≠ a → p j ≠ b → 0 ≤ q j)
    (hx : Dominant (load p x q)) (hy : Dominant (load p y q)) : False := by
  obtain ⟨L, c⟩ := separates opp h len
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  exact Exclusion.no_dominant c xy ax ay bx by' nx ny hq hx hy

/-- Physical S1 for the rectangle family, with no choice of the plane or frame. -/
theorem no_opposite_crest {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {v x y e : Space} {b : ℝ} {k l : Fin n}
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j) (perp : ⟪e, p l - p k⟫ = 0)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (up : 0 < ⟪e, x - p k⟫) (dn : ⟪e, y - p k⟫ < 0)
    (mid : p k + p l = x + y) (len : dist (p k) (p l) = dist x y)
    (ex : x ∈ equilibria q p) (ey : y ∈ equilibria q p)
    (dx : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0)
    (dy : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) y ![u, u] < 0) :
    False := by
  obtain ⟨B⟩ := axes hv
  refine no_dominant_pair (project_opposite B level hx hy perp up dn) ?_ ?_ ?_ ?_ ?_
    (dominant_of_max (max_of_crest B level hx ex dx))
    (dominant_of_max (max_of_crest B level hy ey dy))
  · rw [← map_add, ← map_add, mid]
  · rw [dist_coord B (level k) (level l), dist_coord B hx hy, len]
  · exact fun j => coord_ne B (level j) hx ((mem_iff.mp ex).1 j).symm
  · exact fun j => coord_ne B (level j) hy ((mem_iff.mp ey).1 j).symm
  exact fun j h₁ h₂ => pos j (fun e => h₁ (congrArg (coord B ∘ p) e))
    (fun e => h₂ (congrArg (coord B ∘ p) e))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rectangle
