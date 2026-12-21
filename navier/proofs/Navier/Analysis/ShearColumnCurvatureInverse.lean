import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# When a preconditioned critical point is stationary

On a real Hilbert space a full left inverse defect below one already
forces injectivity of the preconditioner for a C² scalar objective.
The argument uses the adjoint in the same metric as the gradient.
It gives no such conclusion from a projected defect or for an arbitrary
vector field. The validation ball below only locates a critical point.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse

open Metric Set InnerProductSpace
open scoped Gradient InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [complete : CompleteSpace V]
  {J : V → ℝ} {v : V} {A D : V →L[ℝ] V}

/-- The derivative of the Hilbert gradient is the Riesz representative
of the second Fréchet derivative. -/
theorem gradient_derivative (smooth : ContDiffAt ℝ 2 J v) :
    DifferentiableAt ℝ (∇ J) v ∧ IsSelfAdjoint (fderiv ℝ (∇ J) v) := by
  have diff := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  let e : StrongDual ℝ V ≃ₗᵢ[ℝ] V := (toDual ℝ V).symm
  have h := e.hasFDerivAt.comp v diff.hasFDerivAt
  refine ⟨h.differentiableAt,ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_⟩
  intro x y
  change ⟪fderiv ℝ (e ∘ fderiv ℝ J) v x,y⟫_ℝ = ⟪x,fderiv ℝ (e ∘ fderiv ℝ J) v y⟫_ℝ
  rw [h.fderiv,← real_inner_comm x]
  change ⟪(toDual ℝ V).symm (fderiv ℝ (fderiv ℝ J) v x),y⟫_ℝ =
    ⟪(toDual ℝ V).symm (fderiv ℝ (fderiv ℝ J) v y),x⟫_ℝ
  rw [toDual_symm_apply,toDual_symm_apply]
  exact (smooth.isSymmSndFDerivAt (by simp)).eq x y

/-- A left inverse of a self-adjoint operator supplies a right inverse
by taking adjoints. Thus a nearly perfect full left product cannot
hide a kernel of A, even in infinite dimension. -/
theorem injective (symm : IsSelfAdjoint D) (defect : ‖1 - A*D‖ < 1) :
    Function.Injective A := by
  have unit : IsUnit (A * D) := by
    simpa only [sub_sub_self] using isUnit_one_sub_of_norm_lt_one defect
  obtain ⟨U,hU⟩ := unit.exists_left_inv
  have left : (U*A)*D = 1 := by rw [mul_assoc,hU]
  have right : D * star (U*A) = 1 := by
    simpa only [star_mul, symm.star_eq,star_one] using congrArg star left
  have eq : U*A = star (U*A) := by
    calc
      U*A = (U*A)*(D*star (U*A)) := by rw [right,mul_one]
      _ = star (U*A) := by rw [← mul_assoc,left,one_mul]
  rw [← eq] at right
  have recover (x : V) : D (U (A x)) = x := by
    change (D * (U*A)) x = x
    rw [right]
    rfl
  intro x y hxy
  rw [← recover x,hxy,recover]

/-- Radii test on a closed Hilbert ball with full operator norms.
Injectivity follows from the center defect. Uniqueness is restricted
to this ball, and the curvature sign is unrestricted. -/
theorem stationary {ρ Y Z₀ Z₁ : ℝ} (radius : 0 ≤ ρ)
    (smooth : ∀ x ∈ closedBall v ρ, ContDiffAt ℝ 2 J x)
    (residual : ‖A (∇ J v)‖ ≤ Y)
    (defect : ‖1 - A * fderiv ℝ (∇ J) v‖ ≤ Z₀)
    (variation : ∀ x ∈ closedBall v ρ,
      ‖A * (fderiv ℝ (∇ J) x - fderiv ℝ (∇ J) v)‖ ≤ Z₁*ρ)
    (fit : Y + Z₀*ρ + Z₁*ρ^2 ≤ ρ) (strict : Z₀ + Z₁*ρ < 1) :
    ∃! x, x ∈ closedBall v ρ ∧ ∇ J x = 0 := by
  let S := closedBall v ρ
  let q := Z₀ + Z₁*ρ
  let K := fderiv ℝ (∇ J)
  let F := fun x => x - A (∇ J x)
  have center : v ∈ S := mem_closedBall_self radius
  have bound (x : V) (hx : x ∈ S) : ‖1 - A * K x‖ ≤ q := by
    rw [show 1 - A * K x = (1 - A * K v) - A * (K x - K v) by rw [mul_sub]; abel]
    exact (norm_sub_le _ _).trans (add_le_add defect (variation x hx))
  have pos : 0 ≤ q := (norm_nonneg _).trans (bound v center)
  have inj := injective (gradient_derivative (smooth v center)).2
    ((bound v center).trans_lt strict)
  have deriv (x : V) (hx : x ∈ S) : HasFDerivWithinAt F (1 - A * K x) S x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub (A.hasFDerivAt.comp x
      (gradient_derivative (smooth x hx)).1.hasFDerivAt)).hasFDerivWithinAt
  have lip {x y : V} (hx : x ∈ S) (hy : y ∈ S) : dist (F x) (F y) ≤ q*dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall v ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      deriv bound hy hx
  have maps : MapsTo F S S := by
    intro x hx
    have r : dist (F v) v ≤ Y := by
      simpa [F,dist_eq_norm] using residual
    have b := (lip hx center).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) pos)
    exact mem_closedBall.mpr ((dist_triangle _ (F v) _).trans
      ((add_le_add b r).trans (by unfold q; linarith only [fit])))
  have contraction : ContractingWith (⟨q,pos⟩ : ℝ≥0) (maps.restrict F S S) :=
    ⟨strict,LipschitzWith.of_dist_le_mul fun x y => lip x.property y.property⟩
  obtain ⟨x,hx,fix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    maps contraction center (edist_ne_top _ _)
  have zero : ∇ J x = 0 := by
    apply inj
    simpa [F] using fix.eq
  refine ⟨x,⟨hx,zero⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  have d := lip hy hx
  rw [fix.eq,show F y = y by simp [F,hy']] at d
  exact dist_le_zero.mp (le_of_not_gt fun h => (mul_lt_of_lt_one_left h strict).not_ge d)

/-- For *any* projection missing a unit vector, take the strictly
concave quadratic centered at that vector. With preconditioner -P the
center step and the defect restricted to the range vanish exactly.
The full defect is at least one and there is no stationary launch in
the proposed ball. This obstruction uses an actual scalar gradient. -/
theorem projected_escape (P : V →L[ℝ] V) (proj : P*P = P)
    (e : V) (miss : P e = 0) (unit : ‖e‖ = 1) :
    ∃ f : V → ℝ, (∀ x, HasGradientAt f (e-x) x) ∧
      (∀ x, fderiv ℝ (∇ f) x = -1) ∧
      (-P) (∇ f 0) = 0 ∧ (1 - (-P)*fderiv ℝ (∇ f) 0)*P = 0 ∧
      1 ≤ ‖1 - (-P)*fderiv ℝ (∇ f) 0‖ ∧
      ∀ x ∈ closedBall (0:V) 0.1, ∇ f x ≠ 0 := by
  let f := fun x => (-0.5:ℝ)*‖x-e‖^2
  have grad (x : V) : HasGradientAt f (e-x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert! (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const e).norm_sq.const_mul (-0.5)) using 1
    ext y
    simp [two_smul]
    ring
  have eq : ∇ f = fun x => e-x := funext fun x => (grad x).gradient
  have hess (x : V) : fderiv ℝ (∇ f) x = -1 := by
    rw [eq]
    exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub e).fderiv
  refine ⟨f,grad,hess,by simp [eq,miss],by simp [hess,sub_mul,proj],?_,?_⟩
  · simpa [hess,miss,unit] using ((1 : V →L[ℝ] V)-P).le_opNorm e
  · intro x hx he
    have h : e = x := sub_eq_zero.mp ((grad x).gradient.symm.trans he)
    rw [← h,mem_closedBall,dist_zero_right,unit] at hx
    norm_num at hx

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.gradient_derivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.gradient_derivative

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.injective

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.projected_escape' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.projected_escape
