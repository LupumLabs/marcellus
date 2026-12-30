import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Basic
import Max.Hypotheses.PolyMax.Packing.Charts.Geometry

/-! # Transferring a distance gap to an arbitrary fitted chart

The center witnessing a small gap need not be the chart center. The
clearance forces the chart to use the moving denominator precisely
on the inner group. This keeps the chart count linear in the site count.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Adaptive

open Electrostatics Packing.Charts Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x y : Space} {j i : Fin n} {c : Chart Space} {r : ℝ}

private theorem center_near [DecidableEq Space] (h : Fits (univ.image p) c x r)
    (small : theta p x j ≤ 1/16) {z : Space} (hz : z ∈ univ.image p)
    (close : dist x z ≤ 4*r/3) :
    dist (p j) z ≤ theta p x j * dist x (p j) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  have le := h.minimal _ (mem_image_of_mem p (mem_univ j))
  have pos := h.positive
  have off := dist_pos.mp (pos.trans_le le)
  rcases (theta_le_iff off (theta_nonneg p x j)).mp le_rfl i with a|a
  · exact a
  have b := a.trans (mul_le_mul_of_nonneg_right small dist_nonneg)
  linarith [dist_triangle_left (p j) (p i) x]

/-- The first estimate gains the gap factor, and the second recovers
the extra inverse distance in the far-field vector estimate. -/
private theorem discrepancy [DecidableEq Space] (h : Fits (univ.image p) c x r)
    (small : theta p x j ≤ 1/16) (hy : dist x y ≤ r/8) (i : Fin n) :
    |dist y (p i) - c.scaleAt (p i) y| ≤ 8 * theta p x j * c.scaleAt (p i) y ∧
    |dist y (p i) - c.scaleAt (p i) y| ≤ 2*r := by
  have in_sites (l) := mem_image_of_mem p (mem_univ l)
  have le := h.minimal _ (in_sites j)
  have hr := h.positive
  have off := dist_pos.mp (hr.trans_le le)
  have upper : dist x (p j) ≤ 2*r := by
    obtain ⟨z,hz,d⟩ := h.realized
    have bound := center_near h small hz (by linarith)
    linarith [dist_triangle_right x (p j) z,
      bound.trans (mul_le_mul_of_nonneg_right small dist_nonneg)]
  have near := center_near h small h.center h.close
  have tight := near.trans (mul_le_mul small upper dist_nonneg (by norm_num))
  have dl : 7*r/8 ≤ dist y c.center := by
    linarith [h.minimal _ h.center,dist_triangle x y c.center]
  have du : dist y c.center ≤ 2*r := by
    linarith [h.close,dist_triangle_left y c.center x]
  have nn := theta_nonneg p x j
  have split := (theta_le_iff off nn).mp le_rfl i
  unfold Chart.scaleAt
  split
  · rename_i inner
    have di : dist (p j) (p i) ≤ theta p x j * dist x (p j) := by
      rcases split with a|a
      · exact a
      linarith [a.trans (mul_le_mul_of_nonneg_right small dist_nonneg),
        h.upper,dist_triangle (p j) c.center (p i)]
    have diff : |dist y (p i) - dist y c.center| ≤ dist c.center (p i) := by
      rw [dist_comm y,dist_comm y,dist_comm c.center (p i)]
      exact abs_dist_sub_le _ _ _
    have tri := dist_triangle_left c.center (p i) (p j)
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (show 2*dist x (p j) ≤ 8*dist y c.center by
        linarith) nn],by linarith [h.upper]⟩
  · rename_i outer
    have lo := h.far _ (in_sites i) (not_le.mp outer)
    have diff := abs_dist_sub_le y c.center (p i)
    have bd : dist x (p j) ≤ theta p x j * (2 * dist c.center (p i)) := by
      rcases split with a|a
      · linarith [dist_triangle_left c.center (p i) (p j),
          a.trans (mul_le_mul small upper dist_nonneg (by norm_num))]
      exact a.trans (mul_le_mul_of_nonneg_left
        (by linarith [dist_triangle (p j) c.center (p i)]) nn)
    exact ⟨by linarith,diff.trans du⟩

/-- Uniform normalized distance bounds on a whole clearance ball. -/
theorem normalized [DecidableEq Space] (h : Fits (univ.image p) c x r)
    (deep : theta p x j ≤ cutoff) (hy : dist x y ≤ r/8) (i : Fin n) :
    let d := dist y (p i)
    let R := c.scaleAt (p i) y
    |1 - (d/R)^2| ≤ 64 * theta p x j ∧ |1 - (d/R)^2| * d ≤ 64*r := by
  intro d R
  have small := deep.trans (by norm_num [cutoff] : cutoff ≤ 1/16)
  obtain ⟨ga,gb⟩ := discrepancy h small hy i
  obtain ⟨pos,_,high⟩ := h.bounds hy (mem_image_of_mem p (mem_univ i))
  change 0 < R at pos
  change d/R ≤ 10/3 at high
  change |d-R| ≤ 8 * theta p x j * R at ga
  change |d-R| ≤ 2*r at gb
  have hd : 0 ≤ d := dist_nonneg
  have nn := theta_nonneg p x j
  have hr := h.positive
  have eq : |1-(d/R)^2| = (d/R+1) * (|d-R| / R) := by
    rw [abs_sub_comm,show (d/R)^2-1 = (d/R+1) * ((d-R)/R) by field_simp; ring,
      abs_mul,abs_div,abs_of_pos pos,abs_of_pos (by positivity : 0 < d/R+1)]
  rw [eq]
  have up : d/R + 1 ≤ 5 := by linarith
  constructor
  · exact (mul_le_mul up ((div_le_iff₀ pos).mpr ga) (by positivity) (by norm_num)).trans
      (by linarith)
  · rw [mul_assoc,div_mul_eq_mul_div,mul_div_assoc]
    exact (mul_le_mul up (mul_le_mul gb high (by positivity) (by positivity))
      (by positivity) (by norm_num)).trans (by linarith)

end
end Max.Hypotheses.PolyMax.Conditioned.Adaptive
