import Max.Hypotheses.PolyMax.Offplane.Hessian

/-! # The triangle of three like charges: parameters

Three sites s of space. A pair x of real numbers gives the weights
(1 − x.1 − x.2, x.1, x.2), of sum 1 (`Triangle.weights`), and the point
of the plane of the sites with these barycentric weights
(`Triangle.point`). Write λᵢ for the weights and rᵢ for the distances of
the point from the sites.

`Triangle.power` is Σ λᵢ rᵢ². `Triangle.charge` is the charge vector
(λᵢ rᵢ³) divided by the power. For sites not on one line and positive
weights these charges are positive, the point is an equilibrium of them
and their potential there is 1 (`Triangle.equilibrium` and
`Triangle.unit`, in `Triangle/Cover.lean`).

`Triangle.region` is the set of parameters with positive weights at
which the fold (`Offplane.fold`) of these charges is positive. For
sites not on one line the second derivative of the potential of these
charges is positive on the plane there (`Triangle.hessian_pos`).

This file holds the definitions and two identities.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

/-- The weights 1 − x.1 − x.2, x.1 and x.2. -/
def weights (x : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1 - x.1 - x.2, x.1, x.2]

/-- The point of the plane of the sites with barycentric weights `weights x`. -/
def point (s : Fin 3 → Space) (x : ℝ × ℝ) : Space :=
  ∑ i, weights x i • s i

/-- The sum of the weights times the squared distances of the point from the sites. -/
def power (s : Fin 3 → Space) (x : ℝ × ℝ) : ℝ :=
  ∑ i, weights x i * dist (point s x) (s i) ^ 2

/-- The weights times the cubed distances of the point from the sites, divided by the
power. -/
def charge (s : Fin 3 → Space) (x : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => weights x i * dist (point s x) (s i) ^ 3 / power s x

/-- The parameters with positive weights at which the fold of the charges of the point is
positive. -/
def region (s : Fin 3 → Space) : Set (ℝ × ℝ) :=
  {x | (∀ i, 0 < weights x i) ∧ 0 < fold s (charge s x) (point s x)}

/-- The weights have sum 1. -/
theorem weights_sum (x : ℝ × ℝ) : ∑ i, weights x i = 1 := by
  simp only [weights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  ring

/-- The point is the barycentre of the sites for its weights. -/
theorem point_sub (s : Fin 3 → Space) (x : ℝ × ℝ) :
    ∑ i, weights x i • (point s x - s i) = 0 := by
  simp only [smul_sub,sum_sub_distrib,← sum_smul,weights_sum,one_smul]
  exact sub_self _

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
