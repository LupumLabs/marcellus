import Navier.Analysis.ShearColumnCurvatureMatrix
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Exact gradient and an interior stationary point criterion

The derivative uses a fresh exact reference at the launch where it is
evaluated. No closeness of the trial gradient to this derivative is
assumed. For existence we transfer the Hilbert ball to the weak dual.
Weak upper semicontinuity of the full price remains an analytic input.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

open BranchWork Filter Metric
open scoped InnerProductSpace Topology

set_option autoImplicit false
noncomputable section

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {c : Trial H V X W} {F : V → Response H} {K : ℝ}

/-- Local tests for an *exact* reference. A velocity path Lipschitz
bound and bounded scalar multipliers and adjoint strain suffice for
the last three inequalities. They concern the work terms individually. -/
structure Actual (c : Trial H V X W) (F : V → Response H) (K : ℝ) : Prop where
  pos : 0 ≤ K
  launch : c.launch = 0
  start : c.v = c.B₀
  terminal : c.g = c.pT
  zero : c.adjT = 0
  velocity : c.RB = 0
  detector : c.Rp = 0
  scalar : c.RU = 0
  adjoint : c.Radj = 0
  tests : ∀ᶠ w in 𝓝 (0 : V), ∃ e : Tests c (F (c.v+w)) w 0,
    |e.stress| ≤ K*‖w‖^2 ∧ ‖e.Z‖ ≤ K*‖w‖ ∧ ‖e.P‖ ≤ K*‖w‖

namespace Actual

theorem error (a : Actual c F K) :
    ∀ᶠ w in 𝓝 (0 : V), |price (F (c.v+w)) - c.corrected - ⟪c.gradient,w⟫_ℝ| ≤
      (1+K+4*K^2)*‖w‖^2 := by
  filter_upwards [a.tests] with w hw
  obtain ⟨e,s,z,p⟩ := hw
  have lo := e.lower
  have hi := e.signed (by norm_num : (2:ℝ)/0.768 < 5)
  simp only [Tests.first,inner_zero_right,a.launch,a.terminal,a.zero,a.detector,
    a.scalar,a.adjoint,sub_self,norm_zero,smul_zero,add_zero,zero_mul] at lo hi
  have cross := mul_le_mul z p (norm_nonneg _) ((norm_nonneg _).trans z)
  have center : ‖e.Z - (5:ℝ) • e.P‖ ≤ 6*K*‖w‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 5)]
    linarith only [z,p]
  rw [abs_le]
  constructor <;> linarith only [lo,hi,cross,(abs_le.mp s).1,(abs_le.mp s).2,
    pow_le_pow_left₀ (norm_nonneg _) center 2,sq_nonneg (K*‖w‖),sq_nonneg ‖w‖]

theorem derivative (a : Actual c F K) :
    HasFDerivAt (fun v => price (F v)) (innerSL ℝ c.gradient) c.v := by
  have zero := a.error.self_of_nhds
  simp only [add_zero,inner_zero_right,sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,abs_nonpos_iff,sub_eq_zero] at zero
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε pos
  have k := a.pos
  have large : 0 < 1+K+4*K^2 := by positivity
  filter_upwards [a.error,ball_mem_nhds (0 : V) (div_pos pos large)] with w hw small
  rw [mem_ball,dist_zero_right,lt_div_iff₀ large] at small
  rw [Real.norm_eq_abs,innerSL_apply_apply,zero]
  exact hw.trans (by linarith only [mul_le_mul_of_nonneg_right small.le (norm_nonneg w)])

theorem stationary (a : Actual c F K) (localMax : IsLocalMax (fun v => price (F v)) c.v) :
    c.gradient = 0 := by
  have d := localMax.hasFDerivAt_eq_zero a.derivative
  apply (innerSL_inj (𝕜 := ℝ)).mp
  rwa [map_zero]

end Actual

section Weak

variable [CompleteSpace V]

/-- Pull back the full price by the inverse Riesz isometry. -/
def weakPrice (F : V → Response H) (p : WeakDual ℝ V) :=
  price (F ((InnerProductSpace.toDual ℝ V).symm p.toStrongDual))

def weakBall (v : V) (R : ℝ) :=
  WeakDual.toStrongDual ⁻¹' closedBall (InnerProductSpace.toDual ℝ V v) R

omit [InnerProductSpace ℝ H] in
/-- A strict price loss on the sphere locates the maximum in the
open ball. This works in infinite dimension and for nonzero means. -/
theorem interior {v : V} {R : ℝ} (pos : 0 < R)
    (usc : UpperSemicontinuousOn (weakPrice F) (weakBall v R))
    (loss : ∀ w, ‖w‖ = R → price (F (v+w)) < price (F v)) :
    ∃ u ∈ ball v R, IsMaxOn (fun x => price (F x)) (closedBall v R) u ∧
      IsLocalMax (fun x => price (F x)) u := by
  let d := InnerProductSpace.toDual ℝ V
  let embed := fun x => StrongDual.toWeakDual (d x)
  have mem (x : V) (hx : x ∈ closedBall v R) : embed x ∈ weakBall v R := by
    change dist (d x) (d v) ≤ R
    rwa [d.isometry.dist_eq]
  obtain ⟨p,hp,best⟩ := usc.exists_isMaxOn
    ⟨_,mem v (mem_closedBall_self pos.le)⟩ (WeakDual.isCompact_closedBall _ _)
  let u := d.symm p.toStrongDual
  have hu : dist u v ≤ R := by
    unfold u
    rw [← d.isometry.dist_eq,d.apply_symm_apply]
    exact hp
  have maxOn : IsMaxOn (fun x => price (F x)) (closedBall v R) u := by
    intro x hx
    have h := best (mem x hx)
    change price (F (d.symm (d x))) ≤ price (F u) at h
    rwa [d.symm_apply_apply] at h
  have inside : dist u v < R := by
    refine lt_of_le_of_ne hu fun eq => ?_
    have bad := loss (u-v) (by rwa [← dist_eq_norm])
    rw [add_sub_cancel] at bad
    exact (not_lt_of_ge (maxOn (mem_closedBall_self pos.le))) bad
  exact ⟨u,inside,maxOn,maxOn.isLocalMax
    (Filter.mem_of_superset (isOpen_ball.mem_nhds inside) ball_subset_closedBall)⟩

end Weak

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Actual.error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Actual.error

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Actual.derivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Actual.derivative

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Actual.stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Actual.stationary

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.interior' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.interior
