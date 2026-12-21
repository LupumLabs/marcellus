import Navier.Analysis.ShearColumnBranchPath
import Navier.Analysis.ShearColumnBranchPrice
import Navier.Analysis.ShearColumnBranchWork

/-!
# A nonvertical competitor and a local price bound

The 61-pair challenge is a separate launch. Its price comparison uses
the same residual budget as the eight-pair trial. Each neighborhood
has its own adjoint and velocity weights.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical

open Real Set BranchPrice BranchWork
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- At m = k+l use the polarization Rm = (m₂,−m₁).
The pressure term vanishes. Pairing the two ordered velocity products
gives the vorticity multiplier, while the transpose has a different
sign and weight. The scalar forcing uses Rm·l = Rk·l. -/
theorem projection (a b c d pressure : ℝ) :
    let y := a+c
    let z := b+d
    let cross := b*c-a*d
    z*(y*pressure)-y*(z*pressure) = 0 ∧
    cross*(y*c+z*d) + (d*a-c*b)*(y*a+z*b) =
      cross*((c^2+d^2)-(a^2+b^2)) ∧
    -cross*(y*c+z*d) + (z*a-y*b)*(a*c+b*d) =
      cross*((a^2+b^2)-(y^2+z^2)) ∧
    z*c-y*d = cross := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- The strain of one stream coefficient costs half its vorticity.
This is sharp even on the unit shell. -/
theorem strain (a b y z : ℝ) :
    |(a*y+b*z)*(b*y-a*z)| ≤ (a^2+b^2)*(y^2+z^2)/2 := by
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (a*y+b*z+(b*y-a*z)),
    sq_nonneg (a*y+b*z-(b*y-a*z))]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {full : Response H} {q : H} {y : ℝ}

theorem refined (h : Endpoints full q y 0.0000001 0.0000005)
    (spend : full.spend = 3.3997531320670501) (mass : ‖q‖^2 ∈ Icc 0.08733 0.08734)
    (trial : trialPrice full q y ∈ Icc 1.677026497 1.677026498) :
    price full ∈ Icc 1.677025997 1.677026999 ∧
    fixedFour full ∈ Icc 2.4450208 2.445022 := by
  have qlo : 0.295516 ≤ ‖q‖ := by nlinarith only [mass.1,norm_nonneg q]
  have qhi : ‖q‖ ≤ 0.295534 := by nlinarith only [mass.2]
  have lo : 0.297506 ≤ 0.384*√(4-full.spend) := by
    rw [spend,← div_le_iff₀' (by norm_num),le_sqrt' (by norm_num)]
    norm_num
  have hi : 0.384*√(4-full.spend) ≤ 0.297507 := by
    rw [spend,← le_div_iff₀' (by norm_num),sqrt_le_left (by norm_num)]
    norm_num
  have gap : |0.384*√(4-full.spend) - ‖q‖| ∈ Icc 0.001971 0.001991 := by
    rw [abs_of_nonneg (by linarith only [lo,qhi] : 0 ≤ 0.384*√(4-full.spend) - ‖q‖)]
    exact ⟨by linarith only [lo,qhi],by linarith only [hi,qlo]⟩
  have k := h.fixed_bounds (by linarith only [spend]) gap
  rw [max_eq_right (by norm_num)] at k
  have p := h.price_bounds
  have j : price full ∈ Icc 1.677025997 1.677026999 :=
    ⟨by linarith only [p.1,trial.1],by linarith only [p.2,trial.2]⟩
  exact ⟨j,by linarith only [j.1,k.2],by linarith only [j.2,k.1]⟩

omit [InnerProductSpace ℝ H] in
/-- Both improvements survive the endpoint uncertainties. In
particular 1.675 cannot be used as a universal resolved price. -/
theorem separation {a b : Response H}
    (original : price a ∈ Icc 1.676929401 1.676930403)
    (first : fixedFour a ≤ 2.444929663)
    (challenger : 1.677025997 ≤ price b)
    (second : 2.4450208 ≤ fixedFour b) :
    1.675 < price a ∧ price a + 0.000095 < price b ∧
    fixedFour a + 0.000091 < fixedFour b := by
  refine ⟨?_,?_,?_⟩ <;> linarith only [original.1,original.2,first,challenger,second]

variable {V X W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {c : Trial H V X W} {w h : V} {e : Tests c full w h}

/-- At cutoff 18 the trial price gradient is entirely resolved.
The adjoint defect still sees all of δ, including its high modes. -/
structure Bounds (e : Tests c full w h) (intercept slope : ℝ) : Prop where
  terminal : c.g = c.pT
  zero : c.adjT = 0
  trace : ‖full.passive‖ ≤ 1
  detector : ‖e.q‖ ≤ 1
  cost : c.cost ≤ intercept
  start : ‖c.v-c.B₀‖ ≤ 0.000000000001
  launch : ‖c.launch‖ ≤ 0.000000000001
  adjoint : ‖c.adjoint‖ ≤ 0.81
  initial : ‖c.adj₀‖ ≤ 0.81
  velocity : ‖c.RB‖ ≤ 0.00000001
  reverse : ‖c.Rp‖ ≤ 0.000000004
  scalar : ‖c.RU‖ ≤ 0.00000006
  defect : ‖c.Radj‖ ≤ 0.000000031
  gradient : ‖c.gradient‖ ≤ slope
  outside : ⟪c.gradient,h⟫_ℝ = 0
  center : ‖e.Z - (5:ℝ) • e.P‖ ≤ 19.34*‖e.δ‖
  stress : e.stress ≤ 2.90*‖e.δ‖^2

variable {intercept slope : ℝ}

theorem Bounds.work (a : Bounds e intercept slope) :
    price full ≤ intercept + 0.000000098 + slope*‖w‖ - 0.192*(‖w‖^2+‖h‖^2) + 21.61*‖e.δ‖^2 := by
  have b := e.upper (by norm_num : (2:ℝ)/0.768 ≤ 5) a.trace a.detector
  rw [Tests.first,a.outside,a.zero,a.terminal,sub_self,norm_zero,norm_zero] at b
  have g := (real_inner_le_norm c.gradient w).trans
    (mul_le_mul_of_nonneg_right a.gradient (norm_nonneg w))
  have x := mul_le_mul a.initial a.start (norm_nonneg _) (by norm_num)
  have v := mul_le_mul a.adjoint a.velocity (norm_nonneg _) (by norm_num)
  have d := mul_le_mul_of_nonneg_right a.defect (norm_nonneg e.δ)
  have sq := pow_le_pow_left₀ (by positivity)
    (add_le_add a.center (mul_le_mul_of_nonneg_left a.reverse (by norm_num : (0:ℝ) ≤ 5))) 2
  linarith only [b,g,x,v,d,sq,a.cost,a.launch,a.scalar,a.stress,sq_nonneg ‖e.δ‖,sq_nonneg (‖e.δ‖-0.00001)]


variable {T : ℝ} {A D J : ℝ → ℝ} {z : BranchPath.Regime}

/-- Launch projection at radius 18. The center mismatch is entirely
resolved. J is the remaining squared velocity residual integral. -/
structure Comparison (e : Tests c full w h) (z : BranchPath.Regime)
    (T : ℝ) (A D J : ℝ → ℝ) : Prop where
  path : BranchPath.Tests z T A D J
  initial : A 0 ≤ 2.79*(‖w‖+0.000000000001)^2 + (z.ε+1/325)*‖h‖^2
  residual : J 0 = ‖c.RB‖^2
  integral : D T = ‖e.δ‖^2

theorem Bounds.control (a : Bounds e intercept slope) (b : Comparison e z T A D J)
    (small : BranchPath.initial z 18 ‖w‖ 0.000000000001 ‖h‖ < z.radius^2) :
    z.q*‖e.δ‖^2 ≤ BranchPath.initial z 18 ‖w‖ 0.000000000001 ‖h‖ := by
  rw [← b.integral]
  apply BranchPath.projection b.path _ _ small
  · convert b.initial using 1
    norm_num
  rw [b.residual]
  exact (pow_le_pow_left₀ (norm_nonneg _) a.velocity 2).trans (by norm_num)

/-- Both means, all phases and every omitted frequency are allowed.
There is no enstrophy hypothesis on the initial perturbation. -/
theorem Bounds.wide (a : Bounds e 1.676929902 0.0088) (b : Comparison e .wide T A D J)
    (low : ‖w‖ ≤ 0.00723) (high : ‖h‖ ≤ 0.115) :
    price full ≤ 1.6799996 - 0.0456*‖h‖^2 := by
  have x := pow_le_pow_left₀ (norm_nonneg _) low 2
  have y := pow_le_pow_left₀ (norm_nonneg _) high 2
  have small : BranchPath.initial .wide 18 ‖w‖ 0.000000000001 ‖h‖ <
      BranchPath.Regime.wide.radius^2 := by
    norm_num [BranchPath.initial,BranchPath.Regime.wide]
    linarith only [low,x,y]
  have d := a.control b small
  norm_num [BranchPath.initial,BranchPath.Regime.wide] at d
  linarith only [a.work,d,low,x,sq_nonneg ‖h‖]

/-- A fresh adjoint and a separate velocity multiplier at the
challenger. Its smaller trial gradient offsets part of the price rise. -/
theorem Bounds.challenger (a : Bounds e 1.677026498 0.0000046) (b : Comparison e .wide T A D J)
    (low : ‖w‖ ≤ 0.00719) (high : ‖h‖ ≤ 0.116) :
    price full ≤ 1.6799996 - 0.0456*‖h‖^2 := by
  have x := pow_le_pow_left₀ (norm_nonneg _) low 2
  have y := pow_le_pow_left₀ (norm_nonneg _) high 2
  have small : BranchPath.initial .wide 18 ‖w‖ 0.000000000001 ‖h‖ <
      BranchPath.Regime.wide.radius^2 := by
    norm_num [BranchPath.initial,BranchPath.Regime.wide]
    linarith only [low,x,y]
  have d := a.control b small
  norm_num [BranchPath.initial,BranchPath.Regime.wide] at d
  linarith only [a.work,d,low,x,sq_nonneg ‖h‖]

/-- Inside the smaller region the tail pays for more than half its
price. The bound still uses the full nonlinear velocity difference. -/
theorem Bounds.narrow (a : Bounds e 1.676929902 0.0088) (b : Comparison e .narrow T A D J)
    (low : ‖w‖ ≤ 0.0046) (high : ‖h‖ ≤ 0.10) :
    price full ≤ 1.678198 - 0.1069*‖h‖^2 := by
  have x := pow_le_pow_left₀ (norm_nonneg _) low 2
  have y := pow_le_pow_left₀ (norm_nonneg _) high 2
  have small : BranchPath.initial .narrow 18 ‖w‖ 0.000000000001 ‖h‖ <
      BranchPath.Regime.narrow.radius^2 := by
    norm_num [BranchPath.initial,BranchPath.Regime.narrow]
    linarith only [low,x,y]
  have d := a.control b small
  norm_num [BranchPath.initial,BranchPath.Regime.narrow] at d
  linarith only [a.work,d,low,x,sq_nonneg ‖h‖]

/-- A failure of this sufficient test at the proposed larger low
radius. This does not exhibit a violating launch. -/
theorem radius_limit :
    BranchPath.Regime.wide.radius^2 < BranchPath.initial .wide 18 0.01 0 0 := by
  norm_num [BranchPath.initial,BranchPath.Regime.wide]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.projection

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.strain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.strain

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.refined' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.refined

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.separation

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.work

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.control

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.wide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.wide

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.challenger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.challenger

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.narrow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.narrow

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.radius_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.radius_limit
