import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralRay
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rectangle

/-! # Exclusion when the marks and observations have a common midpoint

For a parallelogram with the marked sites on one diagonal, inversion gives
reciprocal ratios and reflected angular coordinates. The central certificate
applies to every nonunit ratio. Mirror handles the unit case, including
coincident marks. No equality of diagonal lengths is required.

This proves a special case of S1. Different midpoints remain open in general.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Central

open Electrostatics Challenge Jet Inversion Angular Pencil Cone Exclusion Actual
open Rectangle (direction reciprocal reflected vertical)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x y p a b : V}

private theorem swap (h : a + b = x + y) : radius (a - x) = radius (b - y) := by
  have e : a - x = -(b - y) := by rw [eq_sub_iff_add_eq.mpr h]; abel
  rw [e]
  simp only [radius, Prod.fst_neg, Prod.snd_neg, neg_sq]

private theorem mul_dot (v z : V) (c : ℝ) : dot v (c • z) = c * dot v z := by
  simp [dot]
  ring

private theorem add_dot (v z w : V) : dot v (z + w) = dot v z + dot v w := by
  simp [dot]
  ring

/-- The first angular coordinate is the cosine of the angle at the mark. -/
theorem cosine (xy : x ≠ y) (px : p ≠ x) (py : p ≠ y) :
    dot (y - x) (direction x y p) =
      dot (p - x) (p - y) / (radius (p - x) * radius (p - y)) := by
  have hd := radius_pos (sub_ne_zero.mpr xy.symm)
  have hx := radius_pos (sub_ne_zero.mpr px)
  have hy := radius_pos (sub_ne_zero.mpr py)
  have e : dot (y - x) (p - y) = dot (p - x) (p - y) - radius (p - y) ^ 2 := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub, radius_sq]
    ring
  have f (d : V) : dot d d = radius d ^ 2 := by rw [radius_sq]; unfold dot; ring
  rw [direction, mul_dot, chart, add_dot, anchor, invert, invert, mul_dot, mul_dot, f, e, ratio]
  field_simp
  ring

theorem common (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (h : a + b = x + y) :
    dot (y - x) (direction x y b) = dot (y - x) (direction x y a) := by
  have e : dot (b - x) (b - y) = dot (a - x) (a - y) := by
    rw [eq_sub_iff_add_eq.mpr h]
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    ring
  rw [cosine xy bx by', cosine xy ax ay, swap h, swap (h.trans (add_comm x y)), e, mul_comm]

private theorem transverse {d g n : V} (nd : dot n d ≠ 0) (ng : dot n g = 0)
    (e : dot (twist d) g = 0) : g = 0 := by
  have h₁ : dot n d * g.1 = 0 := by
    simp only [dot, twist] at ng e ⊢
    linear_combination d.1 * ng - n.2 * e
  have h₂ : dot n d * g.2 = 0 := by
    simp only [dot, twist] at ng e ⊢
    linear_combination d.2 * ng + n.1 * e
  exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left nd) ((mul_eq_zero.mp h₂).resolve_left nd)

/-- A collinear degenerate parallelogram cannot straddle the marked line
unless both marks coincide, which puts them at unit ratio. -/
theorem off_axis (opp : Opposite a b x y) (h : a + b = x + y) (hn : ratio x y a ≠ 1) :
    dot (twist (y - x)) (direction x y a) ≠ 0 := by
  obtain ⟨_, ax, ay, _, _⟩ := distinct opp
  obtain ⟨n, ng, up, dn⟩ := opp
  have nd : dot n (y - x) ≠ 0 := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at up dn ⊢
    linarith
  have hx := radius_pos (sub_ne_zero.mpr ax)
  have hy := radius_pos (sub_ne_zero.mpr ay)
  rw [vertical ax ay]
  refine div_ne_zero (fun e => ?_) (mul_pos hx hy).ne'
  have eq : dot (twist (y - x)) (b - a) = 0 := by
    rw [eq_sub_iff_add_eq.mpr h] at e ⊢
    simp only [dot, twist, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at e ⊢
    linear_combination -2 * e
  have ab := sub_eq_zero.mp (transverse nd ng eq)
  subst b
  exact hn ((div_eq_one_iff_eq hy.ne').mpr (swap h))

/-- Universal source certificate for a common midpoint. -/
theorem separates (opp : Opposite a b x y) (h : a + b = x + y) :
    ∃ L, Certificate x y a b L := by
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  by_cases hn : ratio x y a = 1
  · have e := (div_eq_one_iff_eq (radius_pos (sub_ne_zero.mpr ay)).ne').mp hn
    have e' : radius (b - x) = radius (b - y) := by
      rw [← swap h, ← swap (h.trans (add_comm x y)), e]
    exact ⟨_, Mirror.certificate xy ax ay bx by' e e'⟩
  have fit := CentralRay.fits (sub_ne_zero.mpr xy.symm) (ratio_pos ax ay) hn
    (Rectangle.unit xy ax ay) (Rectangle.unit xy bx by') rfl rfl
    (common xy ax ay bx by' h) (reflected h ax ay bx by') (off_axis opp h hn)
  rw [← reciprocal h, direction, direction, smul_inv_smul₀ (ratio_pos ax ay).ne',
    smul_inv_smul₀ (ratio_pos bx by').ne'] at fit
  exact ⟨_, (certificate_iff opp).mpr fit⟩

/-- The two remaining corners cannot both carry dominant critical jets. -/
theorem no_dominant_pair {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ}
    (opp : Opposite a b x y) (h : a + b = x + y)
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, p j ≠ a → p j ≠ b → 0 ≤ q j)
    (hx : Dominant (load p x q)) (hy : Dominant (load p y q)) : False := by
  obtain ⟨L, c⟩ := separates opp h
  obtain ⟨xy, ax, ay, bx, by'⟩ := distinct opp
  exact Exclusion.no_dominant c xy ax ay bx by' nx ny hq hx hy

/-- Physical S1 for a parallelogram. The observation diagonal can have any length. -/
theorem no_opposite_crest {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {v x y e : Space} {b : ℝ} {k l : Fin n}
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j) (perp : ⟪e, p l - p k⟫ = 0)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (up : 0 < ⟪e, x - p k⟫) (dn : ⟪e, y - p k⟫ < 0)
    (mid : p k + p l = x + y)
    (ex : x ∈ equilibria q p) (ey : y ∈ equilibria q p)
    (dx : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0)
    (dy : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) y ![u, u] < 0) :
    False := by
  obtain ⟨B⟩ := axes hv
  refine no_dominant_pair (project_opposite B level hx hy perp up dn) ?_ ?_ ?_ ?_
    (dominant_of_max (max_of_crest B level hx ex dx))
    (dominant_of_max (max_of_crest B level hy ey dy))
  · rw [← map_add, ← map_add, mid]
  · exact fun j => coord_ne B (level j) hx ((mem_iff.mp ex).1 j).symm
  · exact fun j => coord_ne B (level j) hy ((mem_iff.mp ey).1 j).symm
  exact fun j h₁ h₂ => pos j (fun e => h₁ (congrArg (coord B ∘ p) e))
    (fun e => h₂ (congrArg (coord B ∘ p) e))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Central
