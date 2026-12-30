import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.MidpointSquares
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rectangle

/-! # A marked site at the observation midpoint

There is no pair of dominant critical jets symmetric about one marked site.
The second marked site is unrestricted, including coincidence and the
observation axis. No side assumption is necessary in the conclusion.
This treats a special case of S1. The general separation problem remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Midpoint

open Electrostatics Challenge Jet Inversion Angular Pencil Cone Exclusion Actual
open Rectangle (direction)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {d θ φ x y a b : V} {s : ℝ}

/-- For axial marks the normal quadratic form alone has the right signs. -/
def axial : Weights := ⟨0,0,0,0,1,0,0,0⟩

private theorem nonzero (hd : d ≠ 0) : test d axial ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h (((0 : V),outer (twist d)),0)
  have n : twist d ≠ 0 := by
    intro hz
    have a := congrArg Prod.fst hz
    have b := congrArg Prod.snd hz
    simp [twist] at a b
    exact hd (Prod.ext b a)
  have p : dot (twist d) (twist d) = radius (twist d) ^ 2 := by
    rw [radius_sq]
    unfold dot
    ring
  simp [test,axial,quad_outer,p,(radius_pos n).ne'] at e

/-- Interpolate any third ray, with a separate elementary axial test. -/
theorem rays (hd : d ≠ 0) (hs : 0 < s) (hθ : radius d * radius θ = 1)
    (hφ : radius d * radius φ = 1) (axis : dot (twist d) θ = 0) :
    ∃ L, Fits d ((1 : ℝ) • θ) (s • φ) L := by
  by_cases h : dot (twist d) φ = 0
  · have e (t : ℝ) (v : V) : radial d (test d axial) t v = dot (twist d) v ^ 2 := by
      rw [Angular.expand hd]
      simp [axial]
    refine ⟨_,nonzero hd,?_,?_,?_⟩
    · intro t _ v _
      rw [e]
      exact sq_nonneg _
    · rw [value_ray _ _ one_pos hθ,e,axis]
      norm_num
    rw [value_ray _ _ hs hφ,e,h]
    norm_num
  obtain ⟨D,c⟩ := MidpointSquares.exists_contact hs h (dot d φ)
  refine ⟨test d (MidpointSquares.weights D),Angular.nonzero hd one_pos,?_,?_,?_⟩
  · intro t ht v hv
    rw [MidpointSquares.evaluated D hd t hv]
    exact c.nonnegative ht (Angular.unit hv)
  · rw [value_ray _ _ one_pos hθ,MidpointSquares.evaluated D hd 1 hθ,axis]
    exact MidpointSquares.axis _ _
  rw [value_ray _ _ hs hφ,MidpointSquares.evaluated D hd s hφ]
  exact c.zero hs (Angular.unit hφ)

theorem coord (ax : a ≠ x) (ay : a ≠ y) (mid : a + a = x + y) :
    ratio x y a = 1 ∧ dot (twist (y - x)) (direction x y a) = 0 := by
  have e : a - x = -(a - y) := by rw [eq_sub_iff_add_eq.mpr mid.symm]; abel
  constructor
  · rw [ratio,e]
    simp only [radius, Prod.fst_neg, Prod.snd_neg, neg_sq]
    exact div_self (radius_pos (sub_ne_zero.mpr ay)).ne'
  rw [Rectangle.vertical ax ay]
  apply div_eq_zero_iff.mpr
  left
  rw [show x = a + a - y from eq_sub_iff_add_eq.mpr mid.symm]
  simp only [twist,dot,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  ring

/-- An actual source test with no restrictions on the second marked position
other than avoidance of the two observations. -/
theorem separates (xy : x ≠ y) (mid : a + a = x + y) (bx : b ≠ x) (by' : b ≠ y) :
    ∃ L, Certificate x y a b L := by
  have ax : a ≠ x := by
    intro e
    rw [e] at mid
    exact xy (add_left_cancel mid)
  have ay : a ≠ y := by
    intro e
    rw [e] at mid
    exact xy (add_right_cancel mid.symm)
  obtain ⟨eq,axis⟩ := coord ax ay mid
  obtain ⟨L,h⟩ := rays (sub_ne_zero.mpr xy.symm) (ratio_pos bx by')
    (Rectangle.unit xy ax ay) (Rectangle.unit xy bx by') axis
  rw [← eq,direction,direction,smul_inv_smul₀ (ratio_pos ax ay).ne',
    smul_inv_smul₀ (ratio_pos bx by').ne'] at h
  obtain ⟨ne,pos,ha,hb⟩ := h
  refine ⟨L,ne,((zero_iff xy ax ay).mp ha).le,((zero_iff xy bx by').mp hb).le,?_⟩
  exact fun p px py _ _ => (nonnegative_iff xy).mpr pos p px py

/-- Even the weaker dominance inequalities are incompatible with this midpoint. -/
theorem no_dominant_pair {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ} {k l : Fin n}
    (xy : x ≠ y) (mid : p k + p k = x + y)
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j)
    (hx : Dominant (load p x q)) (hy : Dominant (load p y q)) : False := by
  obtain ⟨_,c⟩ := separates xy mid (nx l) (ny l)
  exact no_dominant c xy (nx k) (ny k) (nx l) (ny l) nx ny
    (fun j a b => hq j (fun e => a (congrArg p e)) (fun e => b (congrArg p e))) hx hy

/-- No two distinct physical crests are symmetric about either marked site.
Coincidence of the marks and arbitrary strengths at both are allowed. -/
theorem no_opposite_crest {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {v x y : Space} {b : ℝ} {k l : Fin n}
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (xy : x ≠ y) (mid : p k + p k = x + y)
    (ex : x ∈ equilibria q p) (ey : y ∈ equilibria q p)
    (dx : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0)
    (dy : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) y ![u, u] < 0) :
    False := by
  obtain ⟨B⟩ := axes hv
  refine no_dominant_pair (coord_ne B hx hy xy) ?_ ?_ ?_ pos
    (dominant_of_max (max_of_crest B level hx ex dx))
    (dominant_of_max (max_of_crest B level hy ey dy))
  · simp only [Function.comp_apply]
    rw [← map_add, ← map_add, mid]
  · exact fun j => coord_ne B (level j) hx ((mem_iff.mp ex).1 j).symm
  exact fun j => coord_ne B (level j) hy ((mem_iff.mp ey).1 j).symm

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Midpoint
