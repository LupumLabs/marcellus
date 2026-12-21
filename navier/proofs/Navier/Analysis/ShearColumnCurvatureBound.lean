import Navier.Analysis.ShearColumnCurvature

/-!
# A nonlinear remainder and a mixed tail charge

Use BranchWork with the shifted trial as reference. The path test is
also at this **shifted** trial. The old multiplier checks at the center
alone do not supply its rows. Only the unresolved launch h is left.
All products and residuals use the full spatial lattice.

The residual budget below is diagonal and independent of any choice
of basis for the tangent maps. The tangent adjoint trace can leak
past the launch cutoff. This produces a mixed term, even when the
base trial gradient is supported on the resolved disk.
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

/-- Squared residual costs at a reference. The centered scalar
residual is formed before taking a norm. -/
def errors (v : V) (B : W) (U : X) (adj : W) (s : H) :=
  68*‖v‖^2 + 48300*‖B‖^2 + 1.05*‖U‖^2 + 0.25*‖adj‖^2 + 0.21*‖s‖^2

def budget (c : Trial H V X W) :=
  errors (c.v-c.B₀) c.RB (c.RU+(5:ℝ) • c.Rp) c.Radj c.launch

variable {c : Trial H V X W} {w h : V} {full : Response H} {e : Tests c full 0 h}
  {T : ℝ} {A D J : ℝ → ℝ}

/-- The path starts with the resolved velocity mismatch and the
orthogonal tail. At cutoff 18 the latter has spectral gap 325.
No frequency cutoff is imposed on the evolved difference. -/
structure Tail (e : Tests c full 0 h) (T : ℝ) (A D J : ℝ → ℝ) : Prop where
  terminal : c.g = c.pT
  zero : c.adjT = 0
  center : ‖e.Z - (5:ℝ) • e.P‖ ≤ 20*‖e.δ‖
  stress : e.stress ≤ 3*‖e.δ‖^2
  path : BranchPath.Tests .narrow T A D J
  initial : A 0 ≤ 2.79*‖c.v-c.B₀‖^2 + (0.001+1/325)*‖h‖^2
  residual : J 0 = ‖c.RB‖^2
  integral : D T = ‖e.δ‖^2
  small : 2.79*‖c.v-c.B₀‖^2 + (0.001+1/325)*‖h‖^2 + 2000*‖c.RB‖^2 < 0.01^2

theorem Tail.path_cost (b : Tail e T A D J) :
    25*‖e.δ‖^2 ≤ 68*‖c.v-c.B₀‖^2 + 48300*‖c.RB‖^2 + 0.099*‖h‖^2 := by
  have small : A 0 + 2000*J 0 < BranchPath.Regime.narrow.radius^2 := by
    rw [b.residual]
    norm_num [BranchPath.Regime.narrow]
    linarith only [b.initial,b.small]
  have cost := BranchPath.path b.path small
  rw [b.residual,b.integral] at cost
  norm_num [BranchPath.Regime.narrow] at cost
  linarith only [cost,b.initial,sq_nonneg ‖c.v-c.B₀‖,sq_nonneg ‖c.RB‖,sq_nonneg ‖h‖]

/-- Subtract the corrected trial before squaring the residuals. -/
theorem signed_upper {y : V} (f : Tests c full y h) (terminal : c.g = c.pT)
    (zero : c.adjT = 0) (center : ‖f.Z - (5:ℝ) • f.P‖ ≤ 20*‖f.δ‖)
    (stress : f.stress ≤ 3*‖f.δ‖^2) :
    price full ≤ c.corrected + Tests.first c y h + 25*‖f.δ‖^2 +
      1.05*‖c.RU + (5:ℝ) • c.Rp‖^2 + 0.25*‖c.Radj‖^2 + 0.21*‖c.launch‖^2 := by
  have base := f.signed (by norm_num : (2:ℝ)/0.768 < 5)
  rw [terminal,zero,sub_self,norm_zero,norm_zero] at base
  let R := ‖c.RU + (5:ℝ) • c.Rp‖
  have cap := pow_le_pow_left₀ (by unfold R; positivity) (add_le_add_left center R) 2
  norm_num only [div_eq_mul_inv] at base
  linarith only [base,cap,stress,sq_nonneg (R-‖f.δ‖),
    sq_nonneg (‖c.Radj‖-2*‖f.δ‖),sq_nonneg ‖c.launch‖]

/-- Signed upper estimate. Every base or tangent residual is squared
after subtracting the corrected price. -/
theorem Tail.upper (b : Tail e T A D J) :
    price full ≤ c.corrected + ⟪c.gradient,h⟫_ℝ - 0.093*‖h‖^2 + budget c := by
  have base := signed_upper e b.terminal b.zero b.center b.stress
  rw [Tests.first,inner_zero_right,norm_zero] at base
  unfold budget errors
  linarith only [base,b.path_cost]

namespace Jet

variable (j : Jet H V X W) (c : Trial H V X W) (w : V)

def tangentCost :=
  errors (w-j.t₀ w) (j.RB w) (j.RU w + (5:ℝ) • j.Rp w) (j.Radj w) (j.mismatch w)

def productCost :=
  errors (0 : V) (j.NB w w) (j.NU w w + (5:ℝ) • j.Np w w) (j.Nadj w w) (0 : H)

private theorem three {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x+y+z‖^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have cap := (norm_add_le (x+y) z).trans (add_le_add_left (norm_add_le x y) ‖z‖)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) cap 2,
    sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖y‖-‖z‖)]

/-- Splitting the residual makes all orders explicit. When the trial
and tangent are exact the remaining charge is quartic. -/
theorem budget_shift :
    budget (j.shift c w) ≤ 3*(budget c + j.tangentCost w + j.productCost w) := by
  have v := three (c.v-c.B₀) (w-j.t₀ w) 0
  have p := three c.launch (j.mismatch w) 0
  rw [add_zero] at v p
  rw [budget,j.shift_launch]
  simp only [shift,budget,tangentCost,productCost,errors,add_sub_add_comm]
  rw [show c.RU + j.RU w + j.NU w w + (5:ℝ) • (c.Rp + j.Rp w + j.Np w w) =
      c.RU + (5:ℝ) • c.Rp + (j.RU w + (5:ℝ) • j.Rp w) +
        (j.NU w w + (5:ℝ) • j.Np w w) by simp only [smul_add]; abel]
  linarith only [v,p,three c.RB (j.RB w) (j.NB w w),
    three c.Radj (j.Radj w) (j.Nadj w w),
    three (c.RU + (5:ℝ) • c.Rp) (j.RU w + (5:ℝ) • j.Rp w)
      (j.NU w w + (5:ℝ) • j.Np w w)]

variable {j c w} {f : Tests (j.shift c w) full 0 h}

/-- The signed mixed term is the actual pairing of the trial
tangent adjoint with h. Orthogonality of w and h alone does not
remove it. -/
theorem signed (d : j.Duality c w) (b : Tail f T A D J)
    (split : ⟪w,h⟫_ℝ = 0) (outside : ⟪c.gradient,h⟫_ℝ = 0) :
    price full ≤ c.corrected + j.linear c w + j.form c w w + j.cubic w +
      ⟪j.l₀ w,h⟫_ℝ - 0.093*‖h‖^2 + budget (j.shift c w) := by
  have bound := b.upper
  rwa [j.expansion c w d,j.gradient_tail c w h split,outside,zero_add] at bound

/-- An arbitrary resolved approximation y to the adjoint trace can
be removed. The remaining leakage costs μ²/0.2 in the resolved
quadratic coefficient, retaining 0.043 of the tail penalty. -/
theorem upper {μ : ℝ} {y : V} (d : j.Duality c w) (b : Tail f T A D J)
    (split : ⟪w,h⟫_ℝ = 0) (outside : ⟪c.gradient,h⟫_ℝ = 0)
    (resolved : ⟪y,h⟫_ℝ = 0) (leakage : ‖j.l₀ w-y‖ ≤ μ*‖w‖) :
    price full ≤ c.corrected + j.linear c w + j.form c w w + 5*μ^2*‖w‖^2 +
      j.cubic w + 3*(budget c + j.tangentCost w + j.productCost w) - 0.043*‖h‖^2 := by
  have cross := (real_inner_le_norm (j.l₀ w-y) h).trans
    (mul_le_mul_of_nonneg_right leakage (norm_nonneg h))
  rw [inner_sub_left,resolved,sub_zero] at cross
  linarith only [signed d b split outside,cross,j.budget_shift c w,
    sq_nonneg (10*μ*‖w‖-‖h‖)]

end Jet

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Tail.path_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Tail.path_cost

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Tail.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Tail.upper

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.budget_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.budget_shift

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.signed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.signed

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.upper

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.signed_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.signed_upper
