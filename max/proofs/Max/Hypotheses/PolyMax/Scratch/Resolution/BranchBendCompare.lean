import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendForce

/-! # Accounting for the physical correction on the inverse path

At every height in the chart the scalar discrepancy is the contraction
of the straight transverse derivative with the bend, up to a quadratic
error in that bend. This pointwise version keeps approximate moment
cancellations and nonzero transverse observations meaningful.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendCompare

open Electrostatics Conditioned SplitScale BranchBendForce BranchChartLine
open HeightAdaptiveAxial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e y z : Space} {t : ℝ}

def rate (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  3072*slope p q x/gap p x

theorem quadratic (off : ∀ i, x ≠ p i) (q : Fin n → ℝ)
    (hy : dist x y ≤ reach p x M) (hz : dist x z ≤ reach p x M) :
    ‖field p q z - field p q y - fderiv ℝ (field p q) y (z-y)‖ ≤
      rate p q x * ‖z-y‖^2 := by
  have h2 : dist x y ≤ 2*reach p x M := by linarith [reach_pos off M]
  have gp := gap_pos off
  have yp := gap_pos (off_near off h2)
  have g := gap_ratio off (centre off M) h2
  have s := slope_ratio (q := q) off h2 (centre off M)
  have close : dist y z ≤ gap p y / 2 := by
    linarith [dist_triangle y x z,dist_comm x y,tight off M]
  have le := field_remainder (q := q) yp (nearest p y) close
  have sp : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  rw [← dist_eq_norm z y,dist_comm z y]
  apply le.trans
  calc
    _ ≤ 3*slope p q x * dist y z * (512 * (dist y z / gap p y)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s dist_nonneg) (by positivity)
    _ ≤ rate p q x * dist y z ^ 2 := by
      unfold rate
      field_simp
      linarith only [mul_le_mul_of_nonneg_right g
        (mul_nonneg sp (sq_nonneg (dist y z)))]

variable (C : Param p q x e L M)

theorem error (near : |t| ≤ radius p x M) :
    |residual C t - curve p q x e t - ⟪deriv (transverse p q x e) t,offset C t⟫| ≤
      rate p q x * ‖offset C t‖^2 := by
  have hy := distance C near
  have qd := quadratic C.root.1 q hy (inside C (axis_mem C (abs_le.mp near))).le
  have off := off_near C.root.1 (show dist x (x+t • e) ≤ 2*reach p x M by
    linarith [reach_pos C.root.1 M])
  have b := abs_real_inner_le_norm e (field p q (path C t) - field p q (x+t • e)
    - fderiv ℝ (field p q) (x+t • e) (offset C t))
  rw [inner_sub_right,inner_sub_right,C.axis.1,one_mul,
    correction off q (orthogonal C near),← real_inner_comm e (field p q (x+t • e))] at b
  exact b.trans qd

theorem discrepancy (near : |t| ≤ radius p x M) :
    |residual C t - curve p q x e t| ≤
      ‖deriv (transverse p q x e) t‖ * ‖offset C t‖ + rate p q x * ‖offset C t‖^2 := by
  have tri := abs_add_le (residual C t - curve p q x e t -
    ⟪deriv (transverse p q x e) t,offset C t⟫) ⟪deriv (transverse p q x e) t,offset C t⟫
  rw [sub_add_cancel,add_comm |(_ : ℝ) - _|] at tri
  exact tri.trans (add_le_add (abs_real_inner_le_norm ..) (error C near))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendCompare
