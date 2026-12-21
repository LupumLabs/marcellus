import Navier.Analysis.ShearColumnCurvatureStationary

/-!
# Center estimates for the 61-pair trial

At the center the wide path estimate makes the velocity error small.
The scalar product cap uses the same trial supremum 21 used for the
frozen forward estimate. The lower stress estimate uses the opposite
side of the same absolute strain bound. These estimates require no
tangent solve. They separate the error to the corrected trial from
the larger error to the uncorrected endpoint cost.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

open BranchWork BranchPrice Nonvertical Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {c : Trial H V X W} {full : Response H}

structure Center (c : Trial H V X W) (full : Response H) where
  e : Tests c full 0 0
  bounds : Bounds e 1.677026498 0.0000046
  comparison : ∃ T A D J, Nonvertical.Comparison e .wide T A D J
  cost : 1.677026497 ≤ c.cost
  product : ‖e.Z‖ ≤ 21*‖e.δ‖
  stress : -2.90*‖e.δ‖^2 ≤ e.stress

namespace Center

variable (a : Center c full)

theorem velocity : ‖a.e.δ‖ ≤ 0.00000044 := by
  obtain ⟨T,A,D,J,b⟩ := a.comparison
  have d := a.bounds.control b (by norm_num [BranchPath.initial,BranchPath.Regime.wide])
  norm_num [BranchPath.initial,BranchPath.Regime.wide] at d
  nlinarith only [d]

theorem detector : ‖a.e.P‖ ≤ 0.00000355 := by
  have cap := norm_sub_le_norm_sub_add_norm_sub ((5:ℝ) • a.e.P) a.e.Z 0
  rw [sub_zero,sub_zero,norm_sub_rev,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 5)] at cap
  linarith only [cap,a.bounds.center,a.product,a.velocity]

include a in
theorem remainder : budget c ≤ 0.00000000000485 ∧
    c.corrected - 0.00000000004 ≤ price full := by
  have b := a.bounds
  have sum : ‖c.RU+(5:ℝ) • c.Rp‖ ≤ 0.00000008 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 5)]
    linarith only [b.scalar,b.reverse]
  constructor
  · unfold budget errors
    linarith only [pow_le_pow_left₀ (norm_nonneg _) b.velocity 2,
      pow_le_pow_left₀ (norm_nonneg _) b.start 2,pow_le_pow_left₀ (norm_nonneg _) sum 2,
      pow_le_pow_left₀ (norm_nonneg _) b.defect 2,pow_le_pow_left₀ (norm_nonneg _) b.launch 2]
  have low := a.e.lower
  simp only [Tests.first,inner_zero_right,norm_zero,b.zero,b.terminal,sub_self] at low
  have prod : ‖a.e.Z‖ + ‖c.RU‖ ≤ 0.0000093 := by
    linarith only [a.product,a.velocity,b.scalar]
  have det : ‖a.e.P‖ + ‖c.Rp‖ + 0 ≤ 0.000003554 := by
    linarith only [a.detector,b.reverse]
  linarith only [low,mul_le_mul prod det (by positivity) (by norm_num),
    mul_le_mul b.defect a.velocity (norm_nonneg _) (by norm_num),a.stress,
    pow_le_pow_left₀ (norm_nonneg _) a.velocity 2,pow_le_pow_left₀ (norm_nonneg _) b.launch 2]

private theorem neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    -(‖x‖*‖y‖) ≤ ⟪x,y⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm x y)).1

include a in
theorem interval : price full ∈ Icc 1.6770264288 1.6770265662 := by
  have b := a.bounds
  have start := mul_le_mul b.initial b.start (norm_nonneg _) (by norm_num)
  have vel := mul_le_mul b.adjoint b.velocity (norm_nonneg _) (by norm_num)
  have adj := mul_le_mul b.defect a.velocity (norm_nonneg _) (by norm_num)
  have d := pow_le_pow_left₀ (norm_nonneg _) a.velocity 2
  constructor
  · have rev := a.e.reverse_norm
    rw [b.terminal,sub_self,norm_zero] at rev
    have det : ‖a.e.gradQ-c.gradP‖ ≤ 0.000003554 := by
      linarith only [rev,a.detector,b.reverse]
    have prod : ‖a.e.Z‖ ≤ 0.00000924 := by linarith only [a.product,a.velocity]
    have low := a.e.balance
    simp only [Tests.first,inner_zero_right,norm_zero,b.zero,inner_zero_left] at low
    norm_num only [div_eq_mul_inv] at low
    linarith only [low,d,a.cost,a.stress,neg a.e.Z (a.e.gradQ-c.gradP),
      mul_le_mul prod det (norm_nonneg _) (by norm_num),neg c.adj₀ (c.v-c.B₀),start,
      real_inner_le_norm c.adjoint c.RB,vel,real_inner_le_norm c.Radj a.e.δ,adj,
      real_inner_le_norm full.passive c.launch,real_inner_le_norm a.e.q c.RU,
      mul_le_mul b.trace b.launch (norm_nonneg _) zero_le_one,
      mul_le_mul b.detector b.scalar (norm_nonneg _) zero_le_one,sq_nonneg ‖full.passive-c.p₀‖]
  have high := a.e.upper (by norm_num : (2:ℝ)/0.768 ≤ 5) b.trace b.detector
  simp only [Tests.first,inner_zero_right,norm_zero,b.zero,b.terminal,sub_self] at high
  have sum : ‖a.e.Z - (5:ℝ) • a.e.P‖ + 5*‖c.Rp‖ ≤ 0.00000853 := by
    linarith only [b.center,b.reverse,a.velocity]
  linarith only [high,b.cost,b.stress,d,pow_le_pow_left₀ (by positivity) sum 2,
    start,vel,adj,b.launch,b.scalar]

include a in
/-- The fixed-spend reading also needs the trial trace mass and
the original detector endpoint enclosure. -/
theorem four (trace : ‖full.passive-c.p₀‖ ≤ 0.0000001)
    (mass : ‖c.p₀‖^2 ∈ Icc 0.08733 0.08734)
    (spend : full.spend = 3.3997531320670501) :
    fixedFour full ∈ Icc 2.44502126 2.44502151 := by
  have qlo : 0.295516 ≤ ‖c.p₀‖ := by nlinarith only [mass.1,norm_nonneg c.p₀]
  have qhi : ‖c.p₀‖ ≤ 0.295534 := by nlinarith only [mass.2]
  have lo : 0.297506 ≤ 0.384*√(4-full.spend) := by
    rw [spend,← div_le_iff₀' (by norm_num),Real.le_sqrt' (by norm_num)]
    norm_num
  have hi : 0.384*√(4-full.spend) ≤ 0.297507 := by
    rw [spend,← le_div_iff₀' (by norm_num),Real.sqrt_le_left (by norm_num)]
    norm_num
  have shift := abs_le.mp ((abs_norm_sub_norm_le full.passive c.p₀).trans trace)
  have gap : 0.384*√(4-full.spend)-‖full.passive‖ ∈ Icc 0.0019709 0.0019911 :=
    ⟨by linarith only [qhi,lo,shift.2],by linarith only [qlo,hi,shift.1]⟩
  have id := fixedFour_identity (c := full) (by linarith only [spend])
  norm_num only [div_eq_mul_inv] at id
  constructor <;> linarith only [id,a.interval.1,a.interval.2,
    pow_le_pow_left₀ (by norm_num) gap.1 2,
    pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.0019709).trans gap.1) gap.2 2]

end Center

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.velocity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.velocity

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.detector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.detector

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.remainder

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.interval

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.four
