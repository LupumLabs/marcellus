import Navier.Analysis.ShearColumnBlock
import Navier.Analysis.ShearColumnCompetitive

/-!
# A four-dimensional shift with an arbitrary resolved complement

w moves the trial along the measured axes. The evolved error starts
from the trial mismatch, the remaining resolved part y and the tail h.
The path weights must cover the entire shifted velocity envelope.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled

open BranchWork
open scoped InnerProductSpace

set_option autoImplicit false

def scale : ℕ := 1000000000
def floorTicks : ℕ := 4000000
def maximum : ℕ := 1050000000
def squared : ℕ := 262440000000

noncomputable section

def weights : CompetitivePath.Regime where
  ε := (floorTicks : ℝ) / scale
  cap := (maximum : ℝ) / scale
  budget := Real.sqrt ((squared : ℝ) / scale)
  rate := 1
  radius := 0.011
  q := 0.71
  penalty := 10
  penalty_pos := by norm_num
  positive := by norm_num [scale,floorTicks]
  budget_pos := Real.sqrt_nonneg _
  radius_pos := by norm_num
  q_pos := by norm_num
  absorb := by
    have h : Real.sqrt ((squared : ℝ) / scale) ≤ 16.2 := by
      rw [Real.sqrt_le_iff]
      norm_num [squared,scale]
    norm_num [scale,maximum,squared] at *
    linarith only [h]

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {j : Jet H V X W} {c : Trial H V X W} {F : V → Response H}
  {u : Fin 4 → V} {w y h : V}

/-- The terminal data stay fixed. Both gradients must be resolved,
including the adjoint traces of all four tangent columns. -/
structure Shift (j : Jet H V X W) (c : Trial H V X W) (F : V → Response H)
    (u : Fin 4 → V) (w y h : V) where
  e : Tests (j.shift c w) (F (c.v+w+y+h)) y h
  split : ∀ i, ⟪u i,h⟫_ℝ = 0
  complement : ∀ i, ⟪u i,y⟫_ℝ = 0
  outside : ⟪c.gradient,h⟫_ℝ = 0
  resolved : ∀ i, ⟪j.l₀ (u i),h⟫_ℝ = 0
  center : ‖e.Z - (5:ℝ) • e.P‖ ≤ (19.34+13.4*‖w‖)*‖e.δ‖
  stress : e.stress ≤ (2.90+2.63*‖w‖)*‖e.δ‖^2
  path : ∃ T A D J, CompetitivePath.Tests weights T A D J ∧
    Nonempty (Competitive.LaunchData weights 12 (j.shift c w) y h (A 0)) ∧
    J 0 = ‖(j.shift c w).RB‖^2 ∧ D T = ‖e.δ‖^2

private theorem three {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x+y+z‖ ≤ ‖x‖+‖y‖+‖z‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_add_le x y) _)

private theorem defects (a : Center c (F c.v)) (b : Block.Bounds j c w)
    (low : ‖w‖ ≤ 0.02) :
    ‖(j.shift c w).RB‖ ≤ 0.000000011 + 0.73*‖w‖^2 ∧
    ‖(j.shift c w).RU + (5:ℝ) • (j.shift c w).Rp‖ ≤ 0.0000001 + 2.66*‖w‖^2 ∧
    ‖(j.shift c w).Radj‖ ≤ 0.00000004 + 0.445*‖w‖^2 ∧
    ‖(j.shift c w).launch‖ ≤ 0.000000000002 := by
  rw [j.shift_launch]
  simp only [Jet.shift]
  refine ⟨(three _ _ _).trans ?_,(norm_add_le _ _).trans ?_,
    (three _ _ _).trans ?_,(norm_add_le _ _).trans ?_⟩
  · linarith only [a.bounds.velocity,b.velocity,b.NB,low]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 5)]
    linarith only [three c.RU (j.RU w) (j.NU w w),three c.Rp (j.Rp w) (j.Np w w),
      a.bounds.scalar,a.bounds.reverse,b.scalar,b.reverse,b.NU,b.Np,low]
  · linarith only [a.bounds.defect,b.defect,b.Nadj,low]
  · linarith only [a.bounds.launch,b.launch,low]

private theorem control (a : Center c (F c.v)) (b : Block.Bounds j c w)
    (d : Shift j c F u w y h) (low : ‖w‖ ≤ 0.02) (rest : ‖y‖ ≤ 0.0085)
    (high : ‖h‖ ≤ 0.10) :
    0.71*‖d.e.δ‖^2 ≤ 1.05*(‖y‖+0.000000000002)^2 + 0.004*‖h‖^2 +
      10*‖(j.shift c w).RB‖^2 := by
  obtain ⟨T,A,D,J,path,⟨data⟩,residual,integral⟩ := d.path
  have start : ‖(j.shift c w).v-(j.shift c w).B₀‖ ≤ 0.000000000002 := by
    simp only [Jet.shift,add_sub_add_comm]
    exact (norm_add_le _ _).trans (by linarith only [a.bounds.start,b.start,low])
  have launch := data.bound (by norm_num [weights,maximum,scale]) (by norm_num) start
  norm_num [weights,floorTicks,maximum,scale] at launch
  have rb : ‖(j.shift c w).RB‖ ≤ 0.000293 := by
    linarith only [(defects a b low).1,pow_le_pow_left₀ (norm_nonneg _) low 2]
  have small : A 0 + weights.penalty*J 0 < weights.radius^2 := by
    rw [residual]
    norm_num [weights]
    linarith only [launch,rest,pow_le_pow_left₀ (norm_nonneg _) rest 2,
      pow_le_pow_left₀ (norm_nonneg _) high 2,pow_le_pow_left₀ (norm_nonneg _) rb 2]
  have cap := CompetitivePath.path path small
  rw [residual,integral] at cap
  norm_num [weights] at cap
  linarith only [launch,cap]

private theorem square {x a b : ℝ} (hx : 0 ≤ x) (h : x ≤ a+b) :
    x^2 ≤ 5*a^2 + 1.25*b^2 := by
  linarith only [pow_le_pow_left₀ hx h 2,sq_nonneg (2*a-b/2)]

private theorem charge (a : Center c (F c.v)) (b : Block.Bounds j c w)
    (d : Shift j c F u w y h) (low : ‖w‖ ≤ 0.02) (rest : ‖y‖ ≤ 0.0085)
    (high : ‖h‖ ≤ 0.10) :
    25*‖d.e.δ‖^2 + 1.05*‖(j.shift c w).RU+(5:ℝ) • (j.shift c w).Rp‖^2 +
      0.25*‖(j.shift c w).Radj‖^2 + 0.21*‖(j.shift c w).launch‖^2 ≤
      37*‖y‖^2 + 0.141*‖h‖^2 + 245*‖w‖^4 + 0.00000000001 := by
  obtain ⟨rb,ru,ra,rl⟩ := defects a b low
  linarith only [control a b d low rest high,square (norm_nonneg _) rb,
    square (norm_nonneg _) ru,square (norm_nonneg _) ra,pow_le_pow_left₀ (norm_nonneg _) rl 2,
    sq_nonneg (‖y‖-0.00000001),sq_nonneg ‖y‖,sq_nonneg ‖h‖,sq_nonneg (‖w‖^2)]

/-- Signed curvature is retained on the four axes. The trace pairing
against the remaining resolved launch has no fixed sign. -/
theorem upper (a : Center c (F c.v)) (m : Block.Measurements j c u)
    (dual : ∀ i, j.Duality c (u i)) (x : Fin 4 → ℝ) (assemble : w = ∑ i, x i • u i)
    (d : Shift j c F u w y h) (low : ‖w‖ ≤ 0.02) (rest : ‖y‖ ≤ 0.0085)
    (high : ‖h‖ ≤ 0.10) :
    price (F (c.v+w+y+h)) ≤ price (F c.v) + 0.00000000005 +
      0.000005*‖w‖ - 0.04*‖w‖^2 + (0.0000046+1.01*‖w‖)*‖y‖ +
      36.81*‖y‖^2 - 0.051*‖h‖^2 := by
  have b := m.bounds x assemble (Block.parseval m.basis x assemble)
  have center := d.center.trans (mul_le_mul_of_nonneg_right
    (show 19.34+13.4*‖w‖ ≤ 20 by linarith only [low]) (norm_nonneg _))
  have stress := d.stress.trans (mul_le_mul_of_nonneg_right
    (show 2.90+2.63*‖w‖ ≤ 3 by linarith only [low]) (sq_nonneg _))
  have base := signed_upper d.e a.bounds.terminal a.bounds.zero center stress
  obtain ⟨split,trace⟩ := Block.orthogonal x assemble d.split d.resolved
  have comp : ⟪w,y⟫_ℝ = 0 := by
    simp only [assemble,sum_inner,real_inner_smul_left,d.complement,mul_zero,Finset.sum_const_zero]
  rw [j.expansion c w (Block.dual x assemble dual),Tests.first,j.gradient_tail c w h split,
    d.outside,trace,j.gradient_tail c w y comp] at base
  have third := mul_le_mul_of_nonneg_right low (sq_nonneg ‖w‖)
  have fourth := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) low 2)
    (sq_nonneg ‖w‖)
  linarith only [base,charge a b d low rest high,third,fourth,a.remainder.2,b.slope.bound a,
    b.form,(abs_le.mp b.cubic).2,sq_nonneg ‖y‖,
    (abs_le.mp (Block.pair a.bounds.gradient (le_refl ‖y‖))).2,
    (abs_le.mp (Block.pair b.trace (le_refl ‖y‖))).2]

theorem benchmark (a : Center c (F c.v)) (m : Block.Measurements j c u)
    (dual : ∀ i, j.Duality c (u i)) (x : Fin 4 → ℝ) (assemble : w = ∑ i, x i • u i)
    (d : Shift j c F u w y h) (low : ‖w‖ ≤ 0.02) (rest : ‖y‖ ≤ 0.0085)
    (high : ‖h‖ ≤ 0.10) :
    price (F (c.v+w+y+h)) ≤ 1.679858 - 0.051*‖h‖^2 := by
  have cross := mul_le_mul low rest (norm_nonneg _) (by norm_num)
  linarith only [upper a m dual x assemble d low rest high,a.interval.2,low,rest,cross,
    sq_nonneg ‖w‖,pow_le_pow_left₀ (norm_nonneg _) rest 2]

/-- Complete the square when the resolved complement vanishes. -/
theorem pure (a : Center c (F c.v)) (m : Block.Measurements j c u)
    (dual : ∀ i, j.Duality c (u i)) (x : Fin 4 → ℝ) (assemble : w = ∑ i, x i • u i)
    (d : Shift j c F u w 0 h) (low : ‖w‖ ≤ 0.02) (high : ‖h‖ ≤ 0.10) :
    price (F (c.v+w+h)) ≤ 1.67702656641 - 0.051*‖h‖^2 := by
  have bound := upper a m dual x assemble d low (by norm_num) high
  rw [add_zero,norm_zero] at bound
  linarith only [bound,a.interval.2,sq_nonneg (0.08*‖w‖-0.000005)]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.upper

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.benchmark' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.benchmark

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.pure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.pure
