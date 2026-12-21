import Navier.Analysis.ShearColumnCompetitivePath
import Navier.Analysis.ShearColumnNonvertical

/-!
# Both centers on a full launch rectangle

The finite correction ends at radius ten. No solution is projected.
The backward row checks are external. The integrated work uses the
original price comparison and no directional curvature hypothesis.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Competitive

open CompetitivePath Nonvertical

set_option autoImplicit false

/-- Integer upper bounds including the ordinary part in the maximum.
The squared budget sums the upward-rounded contributions of both signs. -/
def scale : ℕ := 1000000000
def floorTicks : ℕ := 6000000
def maximum : ℕ := 1039092889
def squared : ℕ := 204494497502

noncomputable section

def weights : Regime where
  ε := (floorTicks : ℝ) / scale
  cap := (maximum : ℝ) / scale
  budget := Real.sqrt ((squared : ℝ) / scale)
  rate := 1
  radius := 0.013
  q := 0.813
  penalty := 2000
  penalty_pos := by norm_num
  positive := by norm_num [scale,floorTicks]
  budget_pos := Real.sqrt_nonneg _
  radius_pos := by norm_num
  q_pos := by norm_num
  absorb := by
    have h : Real.sqrt ((squared : ℝ) / scale) ≤ 14.31 := by
      rw [Real.sqrt_le_iff]
      norm_num [squared,scale]
    norm_num [scale,maximum,squared] at *
    linarith only [h]

section

variable {H V X W : Type*} [NormedAddCommGroup V]
  {c : BranchWork.Trial H V X W} {w h : V}

/-- Only the resolved mass pays the maximum weight. The trial launch
defect is resolved, and the high launch is disjoint from the correction. -/
structure LaunchData (z : Regime) (radius : ℕ) (c : BranchWork.Trial H V X W) (w h : V) (value : ℝ) where
  low : CompetitivePath.Mode → ℝ
  high : CompetitivePath.Mode → ℝ
  correction : CompetitivePath.Mode → ℝ
  pos : ∀ k, 0 ≤ low k
  cap : ∀ k, z.ε + correction k ≤ z.cap
  support : ∀ k, (radius:ℝ)^2 < freq k → correction k = 0
  tail : ∀ k, freq k ≤ 18^2 → high k = 0
  resolved : HasSum low (‖w+(c.v-c.B₀)‖^2)
  omitted : HasSum high (‖h‖^2)
  storage : HasSum (fun k => (z.ε+correction k)*(low k+high k)) value

theorem LaunchData.bound {z : Regime} {radius : ℕ} {value error : ℝ}
    (a : LaunchData z radius c w h value) (pos : 0 ≤ z.cap) (disk : (radius:ℝ)^2 ≤ 18^2)
    (start : ‖c.v-c.B₀‖ ≤ error) :
    value ≤ z.cap * (‖w‖+error)^2 + z.ε*‖h‖^2 := by
  refine launch a.pos a.cap pos ?_ a.resolved ?_ a.omitted a.storage
  · intro k
    rcases le_or_gt (freq k) (18^2) with lo|hi
    · rw [a.tail k lo,mul_zero]
    rw [a.support k (disk.trans_lt hi),zero_mul]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le _ _).trans (add_le_add le_rfl start)) 2

abbrev Launch (c : BranchWork.Trial H V X W) (w h : V) (value : ℝ) :=
  LaunchData weights 10 c w h value

theorem Launch.bound {value : ℝ} (a : Launch c w h value)
    (start : ‖c.v-c.B₀‖ ≤ 0.000000000001) :
    value ≤ weights.cap * (‖w‖+0.000000000001)^2 + weights.ε*‖h‖^2 := by
  exact LaunchData.bound a (by norm_num [weights,maximum,scale]) (by norm_num) start

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {full : Response H}
  {V X W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {c : BranchWork.Trial H V X W} {w h : V} {e : BranchWork.Tests c full w h}
  {T : ℝ} {A D J : ℝ → ℝ}

structure Comparison (e : BranchWork.Tests c full w h) (T : ℝ) (A D J : ℝ → ℝ) : Prop where
  path : Tests weights T A D J
  initial : Nonempty (Launch c w h (A 0))
  residual : J 0 = ‖c.RB‖^2
  integral : D T = ‖e.δ‖^2

theorem control {intercept slope : ℝ} (a : Bounds e intercept slope) (b : Comparison e T A D J)
    (low : ‖w‖ ≤ 0.01) (high : ‖h‖ ≤ 0.10) :
    0.813*‖e.δ‖^2 ≤ 1.04*(‖w‖+0.000000000001)^2 + 0.006*‖h‖^2 + 0.0000000000002 := by
  obtain ⟨start⟩ := b.initial
  have residual : J 0 ≤ 0.0000000000000001 := by
    rw [b.residual]
    exact (pow_le_pow_left₀ (norm_nonneg _) a.velocity 2).trans (by norm_num)
  have small : initial weights ‖w‖ 0.000000000001 ‖h‖ < weights.radius^2 := by
    norm_num [initial,weights,floorTicks,maximum,scale]
    linarith only [low,pow_le_pow_left₀ (norm_nonneg _) low 2,
      pow_le_pow_left₀ (norm_nonneg _) high 2]
  have cap := CompetitivePath.projection b.path (Launch.bound start a.start) residual small
  rw [b.integral] at cap
  norm_num [initial,weights,floorTicks,maximum,scale] at cap
  linarith only [cap,sq_nonneg (‖w‖+0.000000000001)]

/-- Both phases and both drifts are allowed. The high part is charged
by energy alone even if its initial enstrophy is infinite. -/
theorem eight (a : Bounds e 1.676929902 0.0088) (b : Comparison e T A D J)
    (low : ‖w‖ ≤ 0.01) (high : ‖h‖ ≤ 0.10) :
    price full ≤ 1.679764 - 0.0325*‖h‖^2 := by
  linarith only [a.work,control a b low high,low,pow_le_pow_left₀ (norm_nonneg _) low 2,
    sq_nonneg ‖h‖]

theorem challenger (a : Bounds e 1.677026498 0.0000046) (b : Comparison e T A D J)
    (low : ‖w‖ ≤ 0.01) (high : ‖h‖ ≤ 0.10) :
    price full ≤ 1.679772 - 0.0325*‖h‖^2 := by
  linarith only [a.work,control a b low high,low,pow_le_pow_left₀ (norm_nonneg _) low 2,
    sq_nonneg ‖h‖]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Competitive

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.Launch.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.Launch.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.control

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.challenger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.challenger

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.LaunchData.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.LaunchData.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.eight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.eight
