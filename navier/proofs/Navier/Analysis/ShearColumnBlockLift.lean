import Navier.Analysis.ShearColumnCurvatureValidation

/-!
# Lifting column measurements to real directions

For quadratic fields the coefficient of each ordered pair is the
average of the two orders of the product. The sum of squares therefore
counts off-diagonal averages twice. No truncation of the image space
is needed, and the argument covers the zero direction.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block

open BranchWork
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {j : Jet H V X W} {c : Trial H V X W}
  {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ι → V} {w h : V} {C : ℝ}

/-- A finite vector sum with a bound on the total squared column norm. -/
theorem columns (x : ι → ℝ) (y : ι → E) {r : ℝ} (hr : 0 ≤ r) (pos : 0 ≤ C)
    (mass : r^2 = ∑ i, (x i)^2) (cap : ∑ i, ‖y i‖^2 ≤ C^2) :
    ‖∑ i, x i • y i‖ ≤ C*r := by
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (mul_nonneg pos hr)
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => |x i|) (fun i => ‖y i‖)).trans
  simp only [sq_abs,← mass,mul_pow]
  rw [mul_comm (C^2)]
  exact mul_le_mul_of_nonneg_left cap (sq_nonneg _)

theorem linear (L : V →ₗ[ℝ] E) (x : ι → ℝ)
    (assemble : w = ∑ i, x i • u i) (mass : ‖w‖^2 = ∑ i, (x i)^2)
    (pos : 0 ≤ C) (cap : ∑ i, ‖L (u i)‖^2 ≤ C^2) :
    ‖L w‖ ≤ C*‖w‖ := by
  have eq : L w = ∑ i, x i • L (u i) := by simp only [assemble,map_sum,map_smul]
  rw [eq]
  exact columns x (fun i => L (u i)) (norm_nonneg _) pos mass cap

/-- The squared Frobenius bound for the symmetrized product. -/
def products (N : V →ₗ[ℝ] V →ₗ[ℝ] E) (u : ι → V) :=
  ∑ i, ∑ k, ‖(2:ℝ)⁻¹ • (N (u i) (u k) + N (u k) (u i))‖^2

theorem quadratic (N : V →ₗ[ℝ] V →ₗ[ℝ] E) (x : ι → ℝ)
    (assemble : w = ∑ i, x i • u i) (mass : ‖w‖^2 = ∑ i, (x i)^2)
    (pos : 0 ≤ C) (cap : products N u ≤ C^2) :
    ‖N w w‖ ≤ C*‖w‖^2 := by
  let B := (2:ℝ)⁻¹ • (N + N.flip)
  have diag : B w w = N w w := by
    change (2:ℝ)⁻¹ • (N w w + N w w) = _
    rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have eq : N w w = ∑ ik : ι × ι, (x ik.1*x ik.2) • B (u ik.1) (u ik.2) := by
    rw [← diag,assemble,Fintype.sum_prod_type]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  rw [eq]
  refine columns (fun ik : ι × ι => x ik.1*x ik.2)
    (fun ik => B (u ik.1) (u ik.2)) (sq_nonneg _) pos ?_ ?_
  · rw [mass,sq,Fintype.sum_prod_type]
    simp only [mul_pow,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  · rw [Fintype.sum_prod_type]
    exact cap

/-- The launch norm identity follows from orthonormality on the axes. -/
theorem parseval (basis : Orthonormal ℝ u) (x : ι → ℝ)
    (assemble : w = ∑ i, x i • u i) : ‖w‖^2 = ∑ i, (x i)^2 := by
  rw [← real_inner_self_eq_norm_sq,assemble,sum_inner]
  simp only [real_inner_smul_left,basis.inner_right_fintype,sq]

/-- Lift both orthogonality tests required by the shifted comparison. -/
theorem orthogonal (x : ι → ℝ) (assemble : w = ∑ i, x i • u i)
    (split : ∀ i, ⟪u i,h⟫_ℝ = 0) (resolved : ∀ i, ⟪j.l₀ (u i),h⟫_ℝ = 0) :
    ⟪w,h⟫_ℝ = 0 ∧ ⟪j.l₀ w,h⟫_ℝ = 0 := by
  simp only [assemble,map_sum,map_smul,sum_inner,real_inner_smul_left,
    split,resolved,mul_zero,Finset.sum_const_zero,and_self]

/-- The exchange work combines with the same coefficients as the trials. -/
def dual (x : ι → ℝ) (assemble : w = ∑ i, x i • u i)
    (d : ∀ i, j.Duality c (u i)) : j.Duality c w where
  exchange := ∑ i, x i*(d i).exchange
  scalar := by
    simp only [assemble,map_sum,map_smul,inner_sum,real_inner_smul_right,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(d i).scalar]; ring
  velocity := by
    simp only [assemble,map_sum,map_smul,inner_sum,real_inner_smul_right,
      ← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(d i).velocity]; ring

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.columns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.columns

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.linear

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.quadratic

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.parseval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.parseval

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.orthogonal

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.dual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.dual
