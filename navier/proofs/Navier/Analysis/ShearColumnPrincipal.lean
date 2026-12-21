import Navier.Analysis.ShearColumnCurvatureValidation

/-!
# Signed price on the principal stream axis with an unresolved tail

The unit data concern a single real phase of the (1,0) pair. The
residuals and signed work use the full products of the trial fields.
Only the launch is split. The weak balances and narrow multiplier
tests are for the actual difference from the shifted trial.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

open BranchWork Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {j : Jet H V X W} {c : Trial H V X W} {u h : V} {s : ℝ} {F : V → Response H}

/-- Unit tangent data at the challenger. The work interval is the
contribution of the base adjoints only. The remaining terms in the
diagonal form are charged separately. -/
structure Principal (j : Jet H V X W) (c : Trial H V X W) (u : V) : Prop where
  unit : ‖u‖ = 1
  start : j.t₀ u = u
  slope : Slope j u
  mass : ‖j.r₀ u‖^2 ∈ Icc 0.03364 0.03365
  launch : ‖j.mismatch u‖ ≤ 0.000000000001
  velocity : ‖j.RB u‖ ≤ 0.000000005
  reverse : ‖j.Rp u‖ ≤ 0.000000004
  scalar : ‖j.RU u‖ ≤ 0.00000006
  defect : ‖j.Radj u‖ ≤ 0.00000008
  NB : ‖j.NB u u‖ ≤ 0.085
  Np : ‖j.Np u u‖ ≤ 0.153
  NU : ‖j.NU u u‖ ≤ 1.4
  Nadj : ‖j.Nadj u u‖ ≤ 0.195
  work : -⟪c.adjoint,j.NB u u⟫_ℝ - ⟪c.p,j.NU u u⟫_ℝ ∈ Icc (-0.43869) (-0.43868)
  cubic : |j.cubic u| ≤ 0.036

namespace Principal

private theorem lowerPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    -(a*b) ≤ ⟪x,y⟫_ℝ :=
  (abs_le.mp ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)))).1

private theorem centered {x y : X} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x + (5:ℝ) • y‖ ≤ a + 5*b := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 5)]
  exact add_le_add hx (mul_le_mul_of_nonneg_left hy (by norm_num))

variable (p : Principal j c u)

include p in
theorem form : j.form c u u ≤ -0.674 := by
  have adj := lowerPair p.slope.adjoint p.velocity
  have rev := lowerPair p.slope.reverse p.scalar
  have det := lowerPair p.slope.detector p.launch
  rw [p.unit] at adj rev det
  rw [Jet.form,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,p.unit,
    p.start,sub_self,inner_zero_right]
  norm_num only [div_eq_mul_inv]
  linarith only [adj,rev,det,p.mass.1,p.work.2]

include p in
theorem tangent : j.tangentCost u ≤ 0.00000000000122 := by
  rw [Jet.tangentCost,errors,p.start,sub_self,norm_zero]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) p.velocity 2,
    pow_le_pow_left₀ (norm_nonneg _) (centered p.scalar p.reverse) 2,
    pow_le_pow_left₀ (norm_nonneg _) p.defect 2,pow_le_pow_left₀ (norm_nonneg _) p.launch 2]

include p in
theorem product : j.productCost u ≤ 354 := by
  simp only [Jet.productCost,errors,norm_zero]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) p.NB 2,
    pow_le_pow_left₀ (norm_nonneg _) (centered p.NU p.Np) 2,
    pow_le_pow_left₀ (norm_nonneg _) p.Nadj 2]

private def dual (d : j.Duality c u) (s : ℝ) : j.Duality c (s • u) where
  exchange := s*d.exchange
  scalar := by
    simp only [map_smul,real_inner_smul_right,d.scalar]
    ring
  velocity := by
    simp only [map_smul,real_inner_smul_right,d.velocity]
    ring

private theorem scaleSlope (b : Slope j u) (s : ℝ) : Slope j (s • u) := by
  constructor <;> simp only [map_smul,norm_smul] <;> rw [mul_left_comm] <;>
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  · exact b.trace
  · exact b.adjoint
  · exact b.detector
  · exact b.reverse
  · exact b.forward
  · exact b.velocity

private theorem scaleForm : j.form c (s • u) (s • u) = |s|^2*j.form c u u := by
  change j.bilinear c (s • u) (s • u) = |s|^2*j.bilinear c u u
  rw [sq_abs]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,sq,mul_assoc]

private theorem scaleCubic : |j.cubic (s • u)| = |s|^3*|j.cubic u| := by
  rw [show j.cubic (s • u) = s^3*j.cubic u by
    simp only [Jet.cubic,map_smul,LinearMap.smul_apply,real_inner_smul_left,
      real_inner_smul_right]
    ring,abs_mul,abs_pow]

private theorem scaleTangent : j.tangentCost (s • u) = |s|^2*j.tangentCost u := by
  simp only [Jet.tangentCost,Jet.mismatch,errors,map_smul]
  rw [smul_comm (5:ℝ) s,smul_comm (0.384:ℝ)⁻¹ s,← smul_add,← smul_sub,← smul_sub]
  simp only [norm_smul,Real.norm_eq_abs]
  ring

private theorem scaleProduct : j.productCost (s • u) = |s|^4*j.productCost u := by
  simp only [Jet.productCost,errors,map_smul,LinearMap.smul_apply,norm_zero]
  rw [smul_comm (5:ℝ) s,smul_comm (5:ℝ) s,← smul_add,← smul_add]
  simp only [norm_smul,Real.norm_eq_abs]
  ring

/-- At cutoff 18 the tail annihilates the principal mode, the
center gradient and the tangent adjoint trace supported through 16.
Both affine estimates use the same shifted difference e.δ in their
base and variation terms. The narrow path rows must also be shifted. -/
structure Shift (j : Jet H V X W) (c : Trial H V X W) (u : V) (s : ℝ) (h : V)
    (F : V → Response H) where
  split : ⟪u,h⟫_ℝ = 0
  outside : ⟪c.gradient,h⟫_ℝ = 0
  resolved : ⟪j.l₀ u,h⟫_ℝ = 0
  e : Tests (j.shift c (s • u)) (F (c.v + (s • u + h))) 0 h
  center : ∃ x y : W, e.Z - (5:ℝ) • e.P = x + s • y ∧
    ‖x‖ ≤ 19.34*‖e.δ‖ ∧ ‖y‖ ≤ 13*‖e.δ‖
  stress : ∃ x y : ℝ, e.stress = x + s*y ∧
    x ≤ 2.9*‖e.δ‖^2 ∧ |y| ≤ 2.2*‖e.δ‖^2
  path : ∃ T A D J, BranchPath.Tests .narrow T A D J ∧
    A 0 ≤ 2.79*‖c.v-c.B₀‖^2 + (0.001+1/325)*‖h‖^2 ∧
    J 0 = ‖(j.shift c (s • u)).RB‖^2 ∧ D T = ‖e.δ‖^2

include p in
theorem tail (a : Center c (F c.v)) (b : Shift j c u s h F)
    (low : |s| ≤ 0.01) (high : ‖h‖ ≤ 0.10) : ∃ T A D J, Tail b.e T A D J := by
  obtain ⟨T,A,D,J,path,initial,residual,integral⟩ := b.path
  have start : (j.shift c (s • u)).v - (j.shift c (s • u)).B₀ = c.v-c.B₀ := by
    simp only [Jet.shift,map_smul,p.start,add_sub_add_right_eq_sub]
  refine ⟨T,A,D,J,a.bounds.terminal,a.bounds.zero,?_,?_,path,by rwa [start],
    residual,integral,?_⟩
  · obtain ⟨x,y,eq,hx,hy⟩ := b.center
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    linarith only [hx,mul_le_mul low hy (norm_nonneg _) (by norm_num),norm_nonneg b.e.δ]
  · obtain ⟨x,y,eq,hx,hy⟩ := b.stress
    have cap := mul_le_mul low hy (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at cap
    linarith only [eq,hx,(abs_le.mp cap).2,sq_nonneg ‖b.e.δ‖]
  rw [start]
  have vel : ‖(j.shift c (s • u)).RB‖ ≤ 0.00000852 := by
    change ‖c.RB + j.RB (s • u) + j.NB (s • u) (s • u)‖ ≤ _
    apply ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
    simp only [map_smul,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
    rw [← mul_assoc]
    linarith only [a.bounds.velocity,mul_le_mul low p.velocity (norm_nonneg _) (by norm_num),
      mul_le_mul (mul_le_mul low low (abs_nonneg _) (by norm_num)) p.NB
        (norm_nonneg _) (by norm_num)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) a.bounds.start 2,
    pow_le_pow_left₀ (norm_nonneg _) high 2,pow_le_pow_left₀ (norm_nonneg _) vel 2]

include p in
/-- The threefold residual split charges the linear and quadratic
fields at orders two and four respectively. -/
theorem margin (low : |s| ≤ 0.01) :
    j.form c (s • u) (s • u) + j.cubic (s • u) +
      3*(j.tangentCost (s • u) + j.productCost (s • u)) ≤ -0.56*|s|^2 := by
  have cubic := le_abs_self (j.cubic (s • u))
  rw [scaleCubic] at cubic
  rw [scaleForm,scaleTangent,scaleProduct]
  linarith only [cubic,mul_le_mul_of_nonneg_left p.form (sq_nonneg |s|),
    mul_le_mul_of_nonneg_left p.tangent (sq_nonneg |s|),
    mul_le_mul_of_nonneg_left p.cubic (by positivity : 0 ≤ |s|^3),
    mul_le_mul_of_nonneg_left p.product (by positivity : 0 ≤ |s|^4),
    mul_le_mul_of_nonneg_right low (sq_nonneg |s|),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) low 2) (sq_nonneg |s|),
    sq_nonneg |s|]

include p in
/-- The trace pairing vanishes exactly, so the full tail penalty
survives. Both signs and the pure tail case s = 0 are included. -/
theorem bound (a : Center c (F c.v)) (d : j.Duality c u) (b : Shift j c u s h F)
    (low : |s| ≤ 0.01) (high : ‖h‖ ≤ 0.10) :
    price (F (c.v + (s • u + h))) ≤ price (F c.v) + 0.000000000055 + 0.000005*|s| -
      0.56*|s|^2 - 0.093*‖h‖^2 := by
  obtain ⟨T,A,D,J,path⟩ := p.tail a b low high
  have split : ⟪s • u,h⟫_ℝ = 0 := by rw [real_inner_smul_left,b.split,mul_zero]
  have cap := Jet.signed (dual d s) path split b.outside
  rw [map_smul,real_inner_smul_left,b.resolved,mul_zero] at cap
  have slope := (scaleSlope p.slope s).bound a
  rw [norm_smul,Real.norm_eq_abs,p.unit,mul_one] at slope
  linarith only [cap,slope,j.budget_shift c (s • u),p.margin low,a.remainder.1,a.remainder.2]

include p in
theorem benchmark (a : Center c (F c.v)) (d : j.Duality c u) (b : Shift j c u s h F)
    (low : |s| ≤ 0.01) (high : ‖h‖ ≤ 0.10) :
    price (F (c.v + (s • u + h))) ≤ 1.677026566267 - 0.093*‖h‖^2 := by
  linarith only [p.bound a d b low high,a.interval.2,sq_nonneg (1.12*|s|-0.000005)]

end Principal

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.form

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.tangent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.tangent

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.product' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.product

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.tail

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.margin

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.benchmark' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.benchmark
