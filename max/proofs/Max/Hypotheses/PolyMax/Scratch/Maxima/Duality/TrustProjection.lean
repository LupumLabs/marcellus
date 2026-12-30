import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustGeneric
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeParams

/-! # Connecting the two angular coordinate systems

The bipolar rays and the compact rays retain the same signed angular pair.
Only the positive distance ratio is reparametrized. Compact ray coordinates
are invariant under every direct similarity, without an orientation choice.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustProjection

open Jet Inversion ModeTurn ModeNormalize ModeCanonical WindowChart
open Angular (twist)
open Rectangle (direction)
open ModeRay (Ray)

set_option autoImplicit false
noncomputable section

variable {u : Ray} {d x y p : V}

/-- Only the first coordinate changes. -/
def compact (u : Ray) : WindowBlock.Ray := (RectRay.bounded u.t, u.c, u.s)

theorem ratio_point (h : u.Valid) : ratio 0 e u.point = u.t := by
  have pos := h.finite
  rw [ratio, sub_zero, h.radii.1, h.radii.2]
  field_simp

theorem direction_point (h : u.Valid) : direction 0 e u.point = (u.c,u.s) := by
  have pos := h.finite
  have hp := h.pos
  have r : invert (u.point - e) = u.right := by
    rw [invert,h.radii.2,h.right_eq,smul_smul,div_pow,Real.sq_sqrt pos.le]
    convert! one_smul ℝ u.right using 2
    field_simp
  rw [direction,ratio_point h,chart,r,anchor,sub_zero]
  ext <;> simp [invert, e, radius_sq, ModeRay.Ray.right] <;> field_simp

theorem coord (h : u.Valid) : coordRay 0 e u.point = compact u := by
  rw [coordRay,ratio_point h,direction_point h,sub_zero]
  simp [WindowBlock.ray,compact,twist,dot,e]

/-- The converse to reconstructing the original physical position. -/
theorem inverse (h : u.Valid) : ModeParams.params u.point = u := by
  obtain ⟨v,ep⟩ := ModeParams.recover h.away.1 h.away.2
  have ht := ratio_point v
  have hc := direction_point v
  rw [ep,ratio_point h] at ht
  rw [ep,direction_point h] at hc
  exact congrArg₂ (fun t (z : V) => (⟨t,z.1,z.2⟩ : Ray)) ht.symm hc.symm

private theorem turn_invert (hd : d ≠ 0) (z : V) :
    radius d ^ 2 • invert (turn d z) = turn d (invert z) := by
  have hp := (radius_pos hd).ne'
  rw [invert,invert,length,mul_pow,smul_smul,map_smul,one_div,one_div,mul_inv,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hp),one_mul]

private theorem unchanged (o : V) (hd : d ≠ 0) (x y p : V) :
    ratio (move d o x) (move d o y) (move d o p) = ratio x y p := by
  rw [ratio,ratio,diff,diff,length,length,mul_div_mul_left _ _ (radius_pos hd).ne']

private theorem turn_direction (o : V) (hd : d ≠ 0) (x y p : V) :
    radius d ^ 2 • direction (move d o x) (move d o y) (move d o p) =
      turn d (direction x y p) := by
  rw [direction,direction,unchanged o hd,chart,chart,anchor,anchor,diff,diff,smul_comm,
    smul_add,turn_invert hd,turn_invert hd,map_smul,map_add]

private theorem invariant_dot (hd : d ≠ 0) {v w z : V} (h : radius d ^ 2 • w = turn d z) :
    dot (turn d v) w = dot v z ∧ dot (twist (turn d v)) w = dot (twist v) z := by
  have a : dot (turn d v) (turn d z) = radius d ^ 2 * dot v z := by
    rw [radius_sq]
    simp [turn,dot,DependRays.area]
    ring
  have b : dot (twist (turn d v)) (turn d z) = radius d ^ 2 * dot (twist v) z := by
    rw [radius_sq]
    simp [turn,twist,dot,DependRays.area]
    ring
  have s (u : V) : dot u (radius d ^ 2 • w) = radius d ^ 2 * dot u w := by
    simp [dot]
    ring
  rw [← h,s] at a b
  have nz := (pow_pos (radius_pos hd) 2).ne'
  exact ⟨mul_left_cancel₀ nz a,mul_left_cancel₀ nz b⟩

/-- No singular chart point is needed for this identity of total coordinate maps. -/
theorem invariant (o : V) (hd : d ≠ 0) (x y p : V) :
    coordRay (move d o x) (move d o y) (move d o p) = coordRay x y p := by
  obtain ⟨a,b⟩ := invariant_dot hd (v := y - x) (turn_direction o hd x y p)
  rw [coordRay,coordRay,diff,unchanged o hd,WindowBlock.ray,WindowBlock.ray,a,b]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustProjection
