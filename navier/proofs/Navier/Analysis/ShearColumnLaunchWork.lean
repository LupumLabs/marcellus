import Navier.Analysis.ShearColumnLaunchTail

/-!
# Joint scalar work and localization of a possible price violation

The reverse energy identity and the frozen transport work use the same
gradient in space-time. Center the two forcing fields before estimating
their norms. Only refine the work estimate on the surviving radii.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- U and P multiply the velocity difference by the core total scalar
and detector. Y is the gradient of the detector difference. -/
theorem joint_work {U P Y : W} {z a : ℝ}
    (energy : z^2 + 2*‖Y‖^2 ≤ -2*⟪P,Y⟫_ℝ) (weight : 2/0.768 ≤ a) :
    ⟪U,Y⟫_ℝ + z^2/0.768 ≤ ‖U - a • P‖^2 / (4*a) := by
  have ha : 0 < a := by linarith only [weight]
  have gap := sq_nonneg ‖(U - a • P) - (2*a) • Y‖
  rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at gap
  apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
  norm_num only [div_eq_mul_inv] at weight ⊢
  linarith only [gap, mul_le_mul_of_nonneg_left energy (sq_nonneg a),
    mul_le_mul_of_nonneg_right weight (mul_nonneg ha.le (sq_nonneg z))]

/-- Opposite signs attain the separate-norm bound at weight 12.5. -/
theorem sharpness :
    let U : ℝ := 25
    let P : ℝ := -2
    let Y : ℝ := 2
    2*Y^2 = -2*P*Y ∧ U*Y = 50 ∧ (U-12.5*P)^2/(4*12.5) = 50 := by
  norm_num

/-- Every smaller positive weight can miss a trace prize, even with
equality in reverse energy and zero centered forcing. -/
theorem weight_obstruction {a : ℝ} (ha : 0 < a) (small : a < 2/0.768) :
    ∃ U P Y z : ℝ, z^2 + 2*Y^2 = -2*P*Y ∧ U = a*P ∧
      (U-a*P)^2/(4*a) < U*Y + z^2/0.768 := by
  let z := Real.sqrt ((a+1)/(1/0.768-a/2))
  have pos : 0 < 1/0.768-a/2 := by linarith only [small]
  have gain : z^2 * (1/0.768-a/2) = a+1 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ (a+1)/(1/0.768-a/2)), div_mul_cancel₀ _ pos.ne']
  let P := -(1 + z^2/2)
  refine ⟨a*P,P,1,z,by unfold P; ring,rfl,?_⟩
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div]
  unfold P
  norm_num only [div_eq_mul_inv] at gain ⊢
  linarith only [gain]

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The velocity stress is signed. The scalar work is transposed onto
the reverse difference, with both equations using the full drift. -/
structure Coupled (full core : Response H) (q h : V) (W : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  total : W
  detector : W
  gradient : W
  stress : ℝ
  split : full.spend = core.spend + ‖h‖^2
  frozen_work : frozen full core.passive - core.forced =
    ⟪q,h⟫_ℝ + stress + ⟪total,gradient⟫_ℝ
  reverse : ‖full.passive-core.passive‖^2 + 2*‖gradient‖^2 ≤ -2*⟪detector,gradient⟫_ℝ

variable {full core : Response H} {q h : V} {a η : ℝ}

namespace Coupled

variable (e : Coupled full core q h W)

def charge (a : ℝ) := e.stress + ‖e.total - a • e.detector‖^2 / (4*a)

theorem bound (weight : 2/0.768 ≤ a) (grad : ‖q‖ ≤ η) :
    price full ≤ price core + η*‖h‖ - 0.192*‖h‖^2 + e.charge a := by
  have linear := (real_inner_le_norm q h).trans (mul_le_mul_of_nonneg_right grad (norm_nonneg h))
  have scalar := joint_work (U := e.total) e.reverse weight
  rw [price, price, e.split, charge]
  unfold value
  have fix := reoptimize full core.passive
  unfold value at fix
  linarith only [linear,scalar,fix,e.frozen_work]

/-- Fallback when only separate maximum principles and path energy
are available. D is the integrated squared velocity difference. -/
theorem coarse {D : ℝ} (total : ‖e.total‖^2 ≤ 625*D)
    (detector : ‖e.detector‖^2 ≤ 4*D) :
    e.charge 12.5 ≤ e.stress + 50*D := by
  have triangle := norm_sub_le e.total ((12.5 : ℝ) • e.detector)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 12.5)] at triangle
  unfold charge
  linarith only [total,detector,pow_le_pow_left₀ (norm_nonneg _) triangle 2,
    sq_nonneg (‖e.total‖-12.5*‖e.detector‖)]

end Coupled

/-- A tangent with the right slope sign controls a whole half-line.
The pivot need not be the maximizer or an exact root. -/
theorem endpoint {c x t budget : ℝ} (hc : 0 ≤ c)
    (side : (η-2*c*x)*(t-x) ≤ 0) (fit : η*x-c*x^2 ≤ budget) :
    η*t-c*t^2 ≤ budget := by
  linarith only [side,fit,mul_nonneg hc (sq_nonneg (t-x))]

/-- The first comparison covers the original launch. Only the second
comparison may assume membership in the surviving open interval. -/
theorem localize {c l u t slack : ℝ}
    (base : price core ≤ 1.68 - slack)
    (outer : price full ≤ price core + η*t - c*t^2)
    (hc : 0 ≤ c)
    (left : 2*c*l ≤ η ∧ η*l-c*l^2 ≤ slack)
    (right : η ≤ 2*c*u ∧ η*u-c*u^2 ≤ slack)
    (inside : t ∈ Set.Ioo l u → price full ≤ 1.68) :
    full.Supports 1.68 0.192 := by
  apply price_iff_supports.mp
  rcases lt_or_ge l t with lo|lo
  · rcases lt_or_ge t u with hi|hi
    · exact inside ⟨lo, hi⟩
    have cost := endpoint hc (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr right.1) (sub_nonneg.mpr hi)) right.2
    linarith only [base,outer,cost]
  have cost := endpoint hc (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr left.1) (sub_nonpos.mpr lo)) left.2
  linarith only [base,outer,cost]

end
end Navier.Shear.Nonlinear.Column.LaunchTail

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.joint_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.joint_work

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.sharpness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.sharpness

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.weight_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.weight_obstruction

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Coupled.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Coupled.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Coupled.coarse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Coupled.coarse

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.endpoint

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.localize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.localize
