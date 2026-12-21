import Navier.Analysis.ShearColumnNonvertical

/-!
# Signed curvature from four affine trial paths

Translate the velocity launch by w. Add linear trials t, a, r, l for
the velocity, total scalar, reverse detector and velocity adjoint.
Their linearized residuals need not vanish. The nonlinear residuals
have degree two. Hence the corrected price is exactly cubic, including
all endpoint mismatches. Only the corrected price is polynomial.

The endpoint and path spaces use the conventions of BranchWork.
The trial maps can include both means and both real phases at each
resolved frequency. There is no parity restriction on the directions.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

open BranchWork
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Derivatives of the four trials. The N fields are ordered products,
e.g. NB x y is projected advection of t y by t x. The reverse and
adjoint residuals use their reverse signs. Both terminal variations
rT and lT are fixed to zero. -/
structure Jet (H V X W : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  t₀ : V →ₗ[ℝ] V
  t : V →ₗ[ℝ] W
  a₀ : V →ₗ[ℝ] H
  aT : V →ₗ[ℝ] H
  a : V →ₗ[ℝ] X
  r₀ : V →ₗ[ℝ] H
  r : V →ₗ[ℝ] X
  gradR : V →ₗ[ℝ] W
  l₀ : V →ₗ[ℝ] V
  l : V →ₗ[ℝ] W
  RB : V →ₗ[ℝ] W
  RU : V →ₗ[ℝ] X
  Rp : V →ₗ[ℝ] X
  Radj : V →ₗ[ℝ] W
  NB : V →ₗ[ℝ] V →ₗ[ℝ] W
  NU : V →ₗ[ℝ] V →ₗ[ℝ] X
  Np : V →ₗ[ℝ] V →ₗ[ℝ] X
  Nadj : V →ₗ[ℝ] V →ₗ[ℝ] W

namespace Jet

variable (j : Jet H V X W) (c : Trial H V X W) (w h : V)

def shift : Trial H V X W :=
  { c with
    v := c.v + w
    B₀ := c.B₀ + j.t₀ w
    adj₀ := c.adj₀ + j.l₀ w
    adjoint := c.adjoint + j.l w
    RB := c.RB + j.RB w + j.NB w w
    Radj := c.Radj + j.Radj w + j.Nadj w w
    U₀ := c.U₀ + j.a₀ w
    UT := c.UT + j.aT w
    p₀ := c.p₀ + j.r₀ w
    p := c.p + j.r w
    RU := c.RU + j.RU w + j.NU w w
    Rp := c.Rp + j.Rp w + j.Np w w
    gradP := c.gradP + j.gradR w }

def mismatch := j.a₀ w - (0.384:ℝ)⁻¹ • j.r₀ w

theorem shift_launch : (j.shift c w).launch = c.launch + j.mismatch w := by
  simp only [Trial.launch,shift,mismatch,smul_add]
  abel

/-- Integration by parts with the two *base* adjoints. The common
term is the integral of U t · ∇p. The base has pT = g and λT = 0.
The linearized tests need no equations for the tangent adjoints. -/
structure Duality (j : Jet H V X W) (c : Trial H V X W) (w : V) where
  exchange : ℝ
  scalar : ⟪c.p,j.RU w⟫_ℝ = ⟪c.g,j.aT w⟫_ℝ - ⟪c.p₀,j.a₀ w⟫_ℝ +
    ⟪c.Rp,j.a w⟫_ℝ - exchange
  velocity : ⟪c.adjoint,j.RB w⟫_ℝ = -⟪c.adj₀,j.t₀ w⟫_ℝ +
    ⟪c.Radj,j.t w⟫_ℝ + exchange

/-- Even the slope of the corrected trial price has residual terms
in addition to the launch pairing with the trial gradient. -/
def linear :=
  ⟪c.gradient,w⟫_ℝ + ⟪j.l₀ w,c.v-c.B₀⟫_ℝ - ⟪j.l w,c.RB⟫_ℝ -
    ⟪j.r₀ w,c.launch⟫_ℝ - ⟪j.r w,c.RU⟫_ℝ - ⟪c.Rp,j.a w⟫_ℝ - ⟪c.Radj,j.t w⟫_ℝ

/-- Ordered polarization. For a matrix use the symmetric part.
The diagonal includes the velocity price and the scalar launch cost. -/
def form :=
  -0.192 * ⟪w,h⟫_ℝ - ⟪j.r₀ w,j.r₀ h⟫_ℝ / 0.768 +
    ⟪j.l₀ w,h-j.t₀ h⟫_ℝ - ⟪c.adjoint,j.NB w h⟫_ℝ - ⟪j.l w,j.RB h⟫_ℝ -
    ⟪j.r₀ w,j.mismatch h⟫_ℝ - ⟪c.p,j.NU w h⟫_ℝ - ⟪j.r w,j.RU h⟫_ℝ

def cubic := -⟪j.l w,j.NB w w⟫_ℝ - ⟪j.r w,j.NU w w⟫_ℝ

/-- No discarded orders in the corrected trial price. In particular
the stress of t against the adjoint keeps its sign. -/
theorem expansion (d : j.Duality c w) :
    (j.shift c w).corrected = c.corrected + j.linear c w + j.form c w w + j.cubic w := by
  rw [Trial.corrected,j.shift_launch]
  simp only [Trial.corrected,Trial.cost,shift,linear,form,cubic,Trial.gradient,mismatch,
    norm_add_sq_real,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  norm_num only [div_eq_mul_inv]
  linear_combination -d.velocity - d.scalar

theorem gradient_tail (split : ⟪w,h⟫_ℝ = 0) :
    ⟪(j.shift c w).gradient,h⟫_ℝ = ⟪c.gradient,h⟫_ℝ + ⟪j.l₀ w,h⟫_ℝ := by
  simp only [Trial.gradient,shift,inner_sub_left,inner_add_left,real_inner_smul_left,split]
  ring

/-- The form is genuinely bilinear, even with nonzero residuals. -/
def bilinear : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (j.form c)
    (by intros; simp only [form,map_add,LinearMap.add_apply,inner_add_left,inner_add_right]; ring)
    (by intros; simp only [form,map_smul,LinearMap.smul_apply,real_inner_smul_left,
          real_inner_smul_right,smul_eq_mul]; ring)
    (by intros; simp only [form,mismatch,map_add,smul_add,add_sub_add_comm,
          inner_add_right]; ring)
    (by intros; simp only [form,mismatch,map_smul,inner_sub_right,
          real_inner_smul_right,smul_eq_mul]; ring)

end Jet

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.shift_launch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.shift_launch

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.expansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.expansion

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.gradient_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.gradient_tail

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.bilinear
