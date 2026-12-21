import Navier.Analysis.ShearColumnCurvatureChallenger

/-!
# A stationary point test around the challenger

A single successful signed curvature matrix and estimates for the
tangent paths suffice on a sphere. The bounds below are targets for
a new calculation. The base residual replay does not certify them.
The split and shifted tests must cover every point of the sphere,
including both means, both phases and all unresolved frequencies.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

open BranchWork Navier.Shear.Joint.Schur Metric
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {j : Jet H V X W} {c : Trial H V X W} {F : V → Response H}

/-- One matrix for the entire resolved disk. The scale, order and
signed margin are free. Only successful integer pivots are used. -/
structure MatrixTest (j : Jet H V X W) (c : Trial H V X W) where
  n : ℕ
  u : Fin n → V
  ids : List (Fin n)
  entry : Fin n → Fin n → ℤ
  scale : ℝ
  γ : ℝ
  pos : 0 < scale
  nd : ids.Nodup
  symmetric : ∀ i ∈ ids.toFinset, ∀ k ∈ ids.toFinset, entry i k = entry k i
  ok : check integerStep ids entry = true
  row : ∀ i ∈ ids.toFinset, ∑ k ∈ ids.toFinset,
    charge (fun a b => (entry a b : ℝ) + scale * j.sym c u a b) i k ≤ -scale*γ

/-- Sufficient response norm caps for the linear terms. -/
structure Slope (j : Jet H V X W) (w : V) : Prop where
  trace : ‖j.l₀ w‖ ≤ 3*‖w‖
  adjoint : ‖j.l w‖ ≤ 3*‖w‖
  detector : ‖j.r₀ w‖ ≤ 2*‖w‖
  reverse : ‖j.r w‖ ≤ 2*‖w‖
  forward : ‖j.a w‖ ≤ 20*‖w‖
  velocity : ‖j.t w‖ ≤ 2*‖w‖

private theorem pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    |⟪x,y⟫_ℝ| ≤ a*b :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem Slope.bound {w : V} {full : Response H} (s : Slope j w) (a : Center c full) :
    j.linear c w ≤ 0.000005*‖w‖ := by
  have b := a.bounds
  unfold Jet.linear
  linarith only [(abs_le.mp (pair b.gradient (le_refl ‖w‖))).2,
    (abs_le.mp (pair s.trace b.start)).2,(abs_le.mp (pair s.adjoint b.velocity)).1,
    (abs_le.mp (pair s.detector b.launch)).1,(abs_le.mp (pair s.reverse b.scalar)).1,
    (abs_le.mp (pair b.reverse s.forward)).1,(abs_le.mp (pair b.defect s.velocity)).1,
    norm_nonneg w]

/-- The sphere can use direction-dependent estimates for the leakage
and remainders. Products are quadratic fields and their cost is a sum
of squares. The margin comparison is homogeneous in the resolved
norm and needs no division when that norm is zero. -/
structure Direction (m : MatrixTest j c) (F : V → Response H) (x : V) (loss : ℝ) where
  w : V
  h : V
  coords : Fin m.n → ℝ
  assemble : w = ∑ i ∈ m.ids.toFinset, coords i • m.u i
  mass : ‖w‖^2 = ∑ i ∈ m.ids.toFinset, (coords i)^2
  sum : x = w+h
  split : ⟪w,h⟫_ℝ = 0
  outside : ⟪c.gradient,h⟫_ℝ = 0
  dual : j.Duality c w
  slope : Slope j w
  e : Tests (j.shift c w) (F (c.v+x)) 0 h
  tail : ∃ T A D J, Tail e T A D J
  y : V
  resolved : ⟪y,h⟫_ℝ = 0
  μ : ℝ
  leakage : ‖j.l₀ w-y‖ ≤ μ*‖w‖
  tangent : ℝ
  cubic : ℝ
  quartic : ℝ
  tangentBound : j.tangentCost w ≤ tangent*‖w‖^2
  cubicBound : j.cubic w ≤ cubic*‖w‖^3
  productBound : j.productCost w ≤ quartic*‖w‖^4
  margin : loss + 5*μ^2 + 3*tangent + cubic*‖w‖ + 3*quartic*‖w‖^2 ≤ m.γ

variable {m : MatrixTest j c}

/-- This comparison remains valid for a pure unresolved perturbation.
The residual reserve includes the cost of using an approximate center. -/
theorem Direction.split_bound {x : V} {loss : ℝ}
    (b : Direction m F x loss) (a : Center c (F c.v)) :
    price (F (c.v+x)) ≤ price (F c.v) + 0.000000000055 + 0.000005*‖b.w‖ -
      loss*‖b.w‖^2 - 0.043*‖b.h‖^2 := by
  obtain ⟨T,A,D,J,path⟩ := b.tail
  have priceCap := Jet.upper b.dual path b.split b.outside b.resolved b.leakage
  have form := j.curvature c m.u m.ids m.entry m.pos m.nd m.symmetric m.ok m.row
    b.coords b.assemble b.mass
  linarith only [priceCap,form,b.slope.bound a,a.remainder.1,a.remainder.2,
    b.tangentBound,b.cubicBound,b.productBound,
    mul_le_mul_of_nonneg_right b.margin (sq_nonneg ‖b.w‖)]

/-- First price target. The resolved quadratic term may still be
positive. The shifted path test must hold at the actual tail size. -/
theorem Direction.benchmark {x : V} (b : Direction m F x (-29.7))
    (a : Center c (F c.v)) (low : ‖b.w‖ ≤ 0.01) :
    price (F (c.v+x)) ≤ 1.679996617 - 0.043*‖b.h‖^2 := by
  linarith only [b.split_bound a,a.interval.2,low,pow_le_pow_left₀ (norm_nonneg _) low 2]

theorem Direction.bound {x : V} (b : Direction m F x 0.024) (a : Center c (F c.v)) :
    price (F (c.v+x)) ≤ price (F c.v) + 0.000000000055 + 0.000005*‖x‖ - 0.024*‖x‖^2 := by
  have mass : ‖x‖^2 = ‖b.w‖^2 + ‖b.h‖^2 := by
    rw [congrArg (fun z => ‖z‖^2) b.sum,norm_add_sq_real,b.split]
    ring
  have low : ‖b.w‖ ≤ ‖x‖ :=
    le_of_sq_le_sq (by linarith only [mass,sq_nonneg ‖b.h‖]) (norm_nonneg _)
  linarith only [b.split_bound a,low,mass,sq_nonneg ‖b.h‖]

/-- A concrete sufficient radius. The numerical reserve after the
slope, base errors and curvature loss is at least 1.95 times 10⁻¹⁰. -/
theorem Direction.loss {x : V} (b : Direction m F x 0.024) (a : Center c (F c.v))
    (sphere : ‖x‖ = 0.00025) :
    price (F (c.v+x)) + 0.000000000195 ≤ price (F c.v) := by
  have cap := b.bound a
  rw [sphere] at cap
  linarith only [cap]

/-- A conditional validation on the full launch space. The critical
point uses the adjoint at the maximizing launch. Its trace equality
contains every frequency, including the two mean components. -/
theorem validate [complete : CompleteSpace V] (a : Center c (F c.v))
    (usc : UpperSemicontinuousOn (weakPrice F) (weakBall c.v 0.00025))
    (cover : ∀ x, ‖x‖ = 0.00025 → Nonempty (Direction m F x 0.024))
    (exactTrials : ∀ u ∈ ball c.v 0.00025, ∃ (p : Trial H V X W) (K : ℝ), p.v = u ∧ Actual p F K) :
    ∃ (p : Trial H V X W) (K : ℝ), p.v ∈ ball c.v 0.00025 ∧ Actual p F K ∧
      IsLocalMax (fun v => price (F v)) p.v ∧ p.adj₀ = (0.384:ℝ) • p.v ∧
      1.6770264288 ≤ price (F p.v) := by
  have loss (x : V) (hx : ‖x‖ = 0.00025) : price (F (c.v+x)) < price (F c.v) := by
    obtain ⟨b⟩ := cover x hx
    linarith only [b.loss a hx]
  obtain ⟨u,inside,best,localMax⟩ := interior (by norm_num) usc loss
  obtain ⟨p,K,rfl,actual⟩ := exactTrials u inside
  exact ⟨p,K,inside,actual,localMax,sub_eq_zero.mp (actual.stationary localMax),
    a.interval.1.trans (best (mem_closedBall_self (by norm_num)))⟩

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Slope.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Slope.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.split_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.split_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.benchmark' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.benchmark

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.loss

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.validate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.validate
