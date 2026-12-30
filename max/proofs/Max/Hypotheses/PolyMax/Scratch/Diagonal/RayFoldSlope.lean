import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldChord

/-! # Converting the central chord test into a physical patch

At each critical position the field increment normal to the critical
image has no linear term. At all distinct critical positions the full
field increment has a common linear lower bound. The constants pay
for the enlarged diameter used to prove injectivity of the projection.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSlope

open Electrostatics Conditioned Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayFoldChord RayNormal Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e a x y : Space} {C : ℝ}

def gain (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (L : ℕ) :=
  slope p q c / (4*2^L)

theorem double (off : ∀ i, c ≠ p i) (hx : x ∈ closedBall c (reach p c L)) :
    dist c x ≤ 2 * reach p c L := by
  rw [mem_closedBall,dist_comm] at hx
  linarith only [hx,reach_pos off L]

theorem length (hx : x ∈ closedBall c (reach p c L)) (hy : y ∈ closedBall c (reach p c L)) :
    dist x y ≤ 2 * reach p c L := by
  rw [mem_closedBall] at hx hy
  linarith only [dist_triangle x c y,dist_comm c y,hx,hy]

theorem stretch (h : Data p q c L C e)
    (hx : x ∈ closedBall c (reach p c L)) (hy : y ∈ closedBall c (reach p c L))
    (cx : Discriminant.critical p q x) (cy : Discriminant.critical p q y) :
    gain p q c L * dist x y ≤ ‖field p q x - field p q y‖ := by
  by_cases nz : y = x
  · simp [nz]
  have a := norm_le_norm_sub_add (J p q c (y-x)) (J p q x (y-x))
  rw [norm_sub_rev,← _root_.sub_apply] at a
  have u := (J p q x - J p q c).le_opNorm (y-x)
  rw [← dist_eq_norm y x,dist_comm y x] at u
  have near : dist c x ≤ reach p c L := by rwa [dist_comm]
  have d : 2^L * ‖J p q x - J p q c‖ ≤ slope p q c / 4 :=
    RayTaylor.slope_change h.active h.off near
  have b := norm_le_norm_sub_add (J p q x (y-x)) (field p q y - field p q x)
  rw [norm_sub_rev,norm_sub_rev (field p q y)] at b
  have v := error h.active h.off (double h.off hx) (double h.off hy)
  change 2^L * ‖field p q y - field p q x - J p q x (y-x)‖ ≤ _ at v
  have kp : (0:ℝ) < 2^L := by positivity
  rw [gain,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [central h hx hy cx cy nz,v,mul_le_mul_of_nonneg_left a kp.le,
    mul_le_mul_of_nonneg_left u kp.le,
    mul_le_mul_of_nonneg_right d (show 0 ≤ dist x y from dist_nonneg),
    mul_le_mul_of_nonneg_left b kp.le,
    mul_nonneg (slope_pos h.active h.off).le (dist_nonneg (x := x) (y := y))]

theorem remainder (active : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i)
    (hx : x ∈ closedBall c (reach p c L)) (hy : y ∈ closedBall c (reach p c L)) :
    16*reach p c L * ‖field p q y - field p q x - J p q x (y-x)‖ ≤
      gain p q c L * dist x y ^ 2 := by
  have dx := double off hx
  have xp := gap_pos (inside off hx)
  have rp := reach_pos off L
  have s := slope_pos active off
  have ratio := gap_ratio off (centre off L) dx
  have cost := slope_ratio (q := q) off dx (centre off L)
  have le : dist x y ≤ gap p x / 2 := by linarith only [length hx hy,ratio,tight off L,rp]
  have rem := field_remainder (q := q) xp (nearest p x) le
  apply (mul_le_mul_of_nonneg_left rem (by positivity : 0 ≤ 16 * reach p c L)).trans
  have gp := gap_pos off
  rw [gain,reach]
  field_simp
  have lin := mul_le_mul cost ratio gp.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left lin (sq_nonneg (dist x y)),
    mul_nonneg (sq_nonneg (dist x y)) (mul_pos s xp).le]

theorem normal (active : ∃ i, q i ≠ 0) (off : ∀ i, c ≠ p i)
    (hx : x ∈ closedBall c (reach p c L)) (hy : y ∈ closedBall c (reach p c L))
    (axis : Axis p q x a) :
    16*reach p c L * |⟪field p q x - field p q y,a⟫| ≤ gain p q c L * dist x y ^ 2 := by
  have u := abs_real_inner_le_norm a (field p q y - field p q x - J p q x (y-x))
  rw [axis.1,one_mul,inner_sub_right,RayExposeChord.left (inside off hx) axis.2,
    sub_zero,real_inner_comm] at u
  have eq : ⟪field p q y-field p q x,a⟫ = -⟪field p q x-field p q y,a⟫ := by
    rw [← inner_neg_left,neg_sub]
  rw [eq,abs_neg] at u
  exact (mul_le_mul_of_nonneg_left u (show 0 ≤ 16*reach p c L from
    mul_nonneg (by norm_num) (reach_pos off L).le)).trans (remainder active off hx hy)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSlope
