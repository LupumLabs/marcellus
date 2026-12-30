import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Smooth

/-! # Stationary-site conditions for critical conormals -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x p y v a b : Space}

private theorem reflected {F : Space → Space} (df : DifferentiableAt ℝ F (x-p)) :
    HasFDerivAt (fun u => F (x-u)) (-fderiv ℝ F (x-p)) p := by
  have h : HasFDerivAt (fun u => x-u) (-(ContinuousLinearMap.id ℝ Space)) p :=
    (hasFDerivAt_id p).const_sub x
  exact (show fderiv ℝ F (x-p) ∘L (-ContinuousLinearMap.id ℝ Space) =
    -fderiv ℝ F (x-p) by ext; simp) ▸ df.hasFDerivAt.comp p h

theorem one_rank (hx : x ≠ p) (hv : v ≠ 0) (ne : a ≠ 0 ∨ b ≠ 0)
    (zero : one (x,v,a,b) p = 0) :
    ∃ c, Function.Surjective (rows c ∘ fderiv ℝ (one (x,v,a,b)) p) := by
  have nz := sub_ne_zero.mpr hx
  have l := tidal_source a
  have r := quad_source v b
  have der : fderiv ℝ (one (x,v,a,b)) p =
      -(fderiv ℝ (tidal a) (x-p) + fderiv ℝ (quad v b) (x-p)) :=
    by
      rw [neg_add]
      exact ((reflected (l.analytic nz).differentiableAt).add
        (reflected (r.analytic nz).differentiableAt)).fderiv
  rw [der]
  exact ((l.balanced nz).add (r.balanced nz)).neg.rows
    (neg_ne_zero.mpr (single_distinct nz hv ne zero))

theorem two_rank (hx : x ≠ p) (hy : y ≠ p) (ne : x ≠ y) (hv : v ≠ 0)
    (zero : two (x,v,y,b) p = 0) :
    ∃ c, Function.Surjective (rows c ∘ fderiv ℝ (two (x,v,y,b)) p) := by
  have nx := sub_ne_zero.mpr hx
  have ny := sub_ne_zero.mpr hy
  have l := tidal_source v
  have r := tidal_source b
  have der : fderiv ℝ (two (x,v,y,b)) p =
      -fderiv ℝ (tidal v) (x-p) - -fderiv ℝ (tidal b) (y-p) :=
    ((reflected (l.analytic nx).differentiableAt).sub
      (reflected (r.analytic ny).differentiableAt)).fderiv
  rw [der,sub_neg_eq_add]
  apply ((l.balanced nx).neg.add (r.balanced ny)).rows
  exact fun h => pair_distinct nx ny (fun e => ne (sub_left_inj.mp e)) hv
    (sub_eq_zero.mp zero) (neg_add_eq_zero.mp h)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
