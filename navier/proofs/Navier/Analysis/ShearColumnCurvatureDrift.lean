import Navier.Analysis.ShearColumnChallengerPairs
import Navier.Analysis.ShearColumnCurvatureChallenger
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A signed curvature bound on the horizontal translation and drift orbit

Translate the 61-pair launch horizontally by θ and add horizontal
mean d. At time T the detector phase is θ + T d. The maintained
source is independent of the horizontal coordinate. In the translated
frame the forced field and the primary detector are odd under inversion,
whereas the quadrature detector is even. Orthogonality eliminates their
mixed products, without requiring equal passive norms.

The orbit identities require Galilean covariance, linearity of scalar
transport, parity and the mean-free heat contraction. The price and
norm comparisons below are for the full response to the changed launch.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift

open Real BranchWork
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- The horizontal comparison forgets vertical frequencies and signs. -/
def shell := Challenger.shell

theorem moments :
    (∑ j ∈ Finset.range 9, shell j) = 33997531320670501 ∧
    (∑ j ∈ Finset.range 9, shell j*j^2) = 45014898918658875 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  decide +kernel

/-- Squared distance to the original launch, using Parseval.
The two coordinates do not interact in this norm. -/
def distanceSq (θ d : ℝ) :=
  (∑ j ∈ Finset.range 9, (shell j : ℝ) * (2-2*cos (j*θ))) / 10^16 + d^2/2

theorem distance (θ d : ℝ) : distanceSq θ d ≤ 4.502*θ^2 + d^2/2 := by
  have cap (j : ℕ) (_ : j ∈ Finset.range 9) :
      (shell j : ℝ) * (2-2*cos (j*θ)) ≤ (shell j : ℝ)*j^2*θ^2 := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [one_sub_sq_div_two_le_cos (x := j*θ)]
  have sum := Finset.sum_le_sum cap
  rw [← Finset.sum_mul] at sum
  have e : (∑ j ∈ Finset.range 9, (shell j : ℝ)*j^2) = 45014898918658875 := by
    exact_mod_cast moments.2
  rw [e] at sum
  unfold distanceSq
  linarith only [sum,sq_nonneg θ]

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {c : Trial H V X W} {core moved : Response H} {θ d T : ℝ}

/-- The reverse traces are compared after undoing the translation
at launch. No phase symmetry of the passive energy is assumed. -/
structure Orbit (core moved : Response H) (θ d T : ℝ) where
  quadrature : H
  orth : ⟪core.passive,quadrature⟫_ℝ = 0
  contract : ‖quadrature‖ ≤ exp (-T)
  reverse : ‖moved.passive‖ =
    ‖cos (θ+T*d) • core.passive + sin (θ+T*d) • quadrature‖
  forced : moved.forced = cos (θ+T*d)*core.forced
  spend : moved.spend = core.spend + d^2/2

theorem Orbit.identity (p : Orbit core moved θ d T) :
    let z := cos (θ+T*d)
    price core - price moved = (1-z)*(price core + 0.192*core.spend +
      (z*‖core.passive‖^2 - (1+z)*‖p.quadrature‖^2)/0.768) + 0.096*d^2 := by
  dsimp
  unfold price value
  rw [p.reverse,p.forced,p.spend,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    p.orth,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs,show sin (θ+T*d)^2 = 1 - cos (θ+T*d)^2 by
      linarith only [sin_sq_add_cos_sq (θ+T*d)]]
  ring

private theorem cos_gap {z : ℝ} (small : |z| ≤ 1) :
    0 ≤ cos z ∧ 0.447* z^2 ≤ 1-cos z := by
  have x := pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs,one_pow] at x
  have b := (abs_le.mp (cos_bound small)).2
  rw [show |z|^4 = z^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]] at b
  exact ⟨by linarith only [x,one_sub_sq_div_two_le_cos (x := z)],
    by linarith only [b,mul_le_mul_of_nonneg_right x (sq_nonneg z),sq_nonneg z]⟩

/-- Signed mixed curvature with the exact trigonometric remainder.
In particular the drift still costs energy when it cancels the
terminal detector phase completely. -/
theorem Orbit.loss (p : Orbit core moved θ d T) (peak : LinearPeak T)
    (a : Center c core) (spend : core.spend = 3.3997531320670501)
    (small : |θ+T*d| ≤ 1) :
    price moved + 0.722*(θ+T*d)^2 + 0.096*d^2 ≤ price core := by
  have q : ‖p.quadrature‖ ≤ 0.523 := p.contract.trans (by linarith only [peak.coordinate.2])
  have gap := cos_gap small
  let z := cos (θ+T*d)
  have upper : z ≤ 1 := cos_le_one _
  have coefficient : 1.616 ≤ price core + 0.192*core.spend +
      (z*‖core.passive‖^2 - (1+z)*‖p.quadrature‖^2)/0.768 := by
    norm_num only [div_eq_mul_inv]
    linarith only [a.interval.1,spend,mul_nonneg gap.1 (sq_nonneg ‖core.passive‖),
      mul_le_mul_of_nonneg_right upper (sq_nonneg ‖p.quadrature‖),
      pow_le_pow_left₀ (norm_nonneg _) q 2]
  have cost := mul_le_mul_of_nonneg_left coefficient (sub_nonneg.mpr upper)
  have id := p.identity
  dsimp only at id
  linarith only [cost,id,gap.2,sq_nonneg (θ+T*d)]

/-- Bound in launch norm, including the mean normalization 1/2.
This covers a two-parameter orbit and leaves all other resolved
directions to the full matrix test. -/
theorem Orbit.curvature (p : Orbit core moved θ d T) (peak : LinearPeak T)
    (a : Center c core) (spend : core.spend = 3.3997531320670501)
    (small : |θ+T*d| ≤ 1) :
    price moved + 0.032*distanceSq θ d ≤ price core := by
  have square := sq_nonneg (4*(θ+T*d)+T*d)
  have time : T ≤ 0.649 := by linarith only [peak.time.2]
  have td := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ peak.mem.1 time 2) (sq_nonneg d)
  linarith only [p.loss peak a spend small,distance θ d,square,td,sq_nonneg (θ+T*d),sq_nonneg d]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.moments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.moments

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.distance

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.identity

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.loss

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.curvature
