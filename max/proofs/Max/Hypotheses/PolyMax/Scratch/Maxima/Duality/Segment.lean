import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentContact
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Central

/-! # A marked point in the central part of the observation segment

If one marked point lies strictly between fractions 23/64 and 41/64 of
the segment joining the observations, the paired dominant inequalities
are impossible. In particular the whole closed interval from 36% to 64%
is included. There is no restriction on the second mark apart from
avoiding the observations. No side assumption is required.

This extends the midpoint construction. The outer parts of the segment
and the full off-axis problem remain open in general.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Segment

open Electrostatics Challenge Jet Inversion Angular Pencil Cone Exclusion Actual
open Rectangle (direction)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Fractions along the segment for which the curvature check applies. -/
def Middle (f : ℝ) : Prop := 23 / 64 < f ∧ f < 41 / 64

variable {x y a b : V} {f : ℝ}

theorem contains (lo : 9 / 25 ≤ f) (hi : f ≤ 16 / 25) : Middle f :=
  ⟨by linarith,by linarith⟩

theorem Middle.pos (h : Middle f) : 0 < f := by linarith [h.1]

theorem Middle.rest (h : Middle f) : 0 < 1 - f := by linarith [h.2]

theorem Middle.band (h : Middle f) : SegmentPack.Band (f / (1 - f)) := by
  constructor
  · rw [← mul_div_assoc,lt_div_iff₀ h.rest]
    linarith [h.1]
  rw [← mul_div_assoc,div_lt_iff₀ h.rest]
  linarith [h.2]

private theorem displacements (mid : a = x + f • (y - x)) :
    a - x = f • (y - x) ∧ a - y = (1 - f) • (-(y - x)) := by
  rw [mid,add_sub_cancel_left,sub_smul,one_smul,smul_neg]
  exact ⟨rfl,by abel⟩

theorem away (xy : x ≠ y) (h : Middle f) (mid : a = x + f • (y - x)) : a ≠ x ∧ a ≠ y := by
  obtain ⟨u,v⟩ := displacements mid
  have ne := sub_ne_zero.mpr xy.symm
  rw [← sub_ne_zero,← sub_ne_zero (a := a) (b := y),u,v]
  exact ⟨smul_ne_zero h.pos.ne' ne,smul_ne_zero h.rest.ne' (neg_ne_zero.mpr ne)⟩

/-- A marked interior point maps to the angular point antipodal to the anchor. -/
theorem coordinates (xy : x ≠ y) (h : Middle f) (mid : a = x + f • (y - x)) :
    SegmentPack.Band (ratio x y a) ∧ dot (y - x) (direction x y a) = -1 ∧
      dot (twist (y - x)) (direction x y a) = 0 := by
  obtain ⟨ax,ay⟩ := away xy h mid
  obtain ⟨u,v⟩ := displacements mid
  have d := radius_pos (sub_ne_zero.mpr xy.symm)
  have neg : radius (-(y - x)) = radius (y - x) := by
    simp only [radius,Prod.fst_neg,Prod.snd_neg,neg_sq]
  rw [Central.cosine xy ax ay,Rectangle.vertical ax ay,ratio,u,v,
    radius_smul h.pos.le,radius_smul h.rest.le,neg,mul_div_mul_right _ _ d.ne']
  refine ⟨h.band,?_,?_⟩
  · have e (z : V) : dot (f • z) ((1 - f) • (-z)) = -(f * (1 - f) * radius z ^ 2) := by
      simp [dot,radius_sq]
      ring
    have p := h.pos
    have q := h.rest
    rw [e]
    field_simp
  have e (z : V) : dot (twist z) ((1 - f) • (-z)) = 0 := by simp [dot,twist]; ring
  rw [e,zero_div]

/-- A source certificate with a completely free second mark. -/
theorem separates (xy : x ≠ y) (h : Middle f) (mid : a = x + f • (y - x))
    (bx : b ≠ x) (by' : b ≠ y) : ∃ L, Certificate x y a b L := by
  obtain ⟨ax,ay⟩ := away xy h mid
  obtain ⟨band,cos,sin⟩ := coordinates xy h mid
  obtain ⟨L,c⟩ := SegmentContact.rays (sub_ne_zero.mpr xy.symm) band (ratio_pos bx by')
    (Rectangle.unit xy ax ay) (Rectangle.unit xy bx by') cos sin
  rw [direction,direction,smul_inv_smul₀ (ratio_pos ax ay).ne',
    smul_inv_smul₀ (ratio_pos bx by').ne'] at c
  obtain ⟨ne,pos,ha,hb⟩ := c
  refine ⟨L,ne,((zero_iff xy ax ay).mp ha).le,((zero_iff xy bx by').mp hb).le,?_⟩
  exact fun p px py _ _ => (nonnegative_iff xy).mpr pos p px py

/-- Even dominance cannot hold at both ends of the segment. -/
theorem no_dominant_pair {n : ℕ} {p : Fin n → V} {q : Fin n → ℝ} {k l : Fin n}
    (xy : x ≠ y) (h : Middle f) (mid : p k = x + f • (y - x))
    (nx : ∀ j, p j ≠ x) (ny : ∀ j, p j ≠ y)
    (hq : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j)
    (hx : Dominant (load p x q)) (hy : Dominant (load p y q)) : False := by
  obtain ⟨_,c⟩ := separates xy h mid (nx l) (ny l)
  exact no_dominant c xy (nx k) (ny k) (nx l) (ny l) nx ny
    (fun j a b => hq j (fun e => a (congrArg p e)) (fun e => b (congrArg p e))) hx hy

/-- Physical exclusion with arbitrary strengths on both marked labels and
nonnegative strengths at every other label. Coincident marks are allowed. -/
theorem no_opposite_crest {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {v x y : Space} {b : ℝ} {k l : Fin n}
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j)
    (hx : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (xy : x ≠ y) (h : Middle f) (mid : p k = x + f • (y - x))
    (ex : x ∈ equilibria q p) (ey : y ∈ equilibria q p)
    (dx : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0)
    (dy : ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) y ![u, u] < 0) :
    False := by
  obtain ⟨B⟩ := axes hv
  refine no_dominant_pair (coord_ne B hx hy xy) h ?_ ?_ ?_ pos
    (dominant_of_max (max_of_crest B level hx ex dx))
    (dominant_of_max (max_of_crest B level hy ey dy))
  · simp only [Function.comp_apply,mid,map_add,map_smul,map_sub]
  · exact fun j => coord_ne B (level j) hx ((mem_iff.mp ex).1 j).symm
  exact fun j => coord_ne B (level j) hy ((mem_iff.mp ey).1 j).symm

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Segment
