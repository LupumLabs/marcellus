import Navier.Analysis.ShearColumnPhaseBoundBox

/-!
# Domination on the velocity budget

The budget replaces the fourth power of drift by a quadratic times
the remaining spend. For positive centered sine amplitude, reserve
part of its square to pay for the mixed drift term.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Set

set_option autoImplicit false
noncomputable section

variable {f : Term → ℝ} {x y c d : ℝ}

private def mixed (f : Term → ℝ) (x y d : ℝ) :=
  f .cd + f .acd*x + f .bcd*y + f .cddd*d^2

private def drift (f : Term → ℝ) (x y c d : ℝ) :=
  f .dd + f .add*x + f .bdd*y + f .aadd*x^2 + f .bbdd*y^2 + f .abdd*x*y +
    f .dddd*d^2 + f .ccdd*c^2

private def reserve (y : ℝ) := if 0 ≤ y then 0.1*y^2 else 0

private theorem first (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hx : x ∈ Icc (-0.12:ℝ) 0.28) :
    f .a*x + f .aa*x^2 ≤ 0.01052 := by
  have ha := h .a
  have haa := (h .aa).2
  simp only [mem_Icc, lower, upper] at ha haa
  rcases le_total 0 x with hp|hn
  · linarith only [hp, hx.2, mul_le_mul_of_nonneg_right ha.2 hp,
      mul_le_mul_of_nonneg_right haa (sq_nonneg x),
      mul_nonneg hp (sub_nonneg.mpr hx.2)]
  · linarith only [hn, hx.1, mul_le_mul_of_nonpos_right ha.1 hn,
      mul_le_mul_of_nonneg_right haa (sq_nonneg x),
      mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hx.1)]

private theorem second (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hx : x ∈ Icc (-0.12:ℝ) 0.28) (y : ℝ) :
    f .b*y + f .bb*y^2 + f .ab*x*y + reserve y ≤ 0.0032 := by
  have hb := h .b
  have hab := h .ab
  have hbb := (h .bb).2
  simp only [mem_Icc, lower, upper] at hb hab hbb
  have hn : f .ab ≤ 0 := by linarith only [hab.2]
  have sq := mul_le_mul_of_nonneg_right hbb (sq_nonneg y)
  unfold reserve
  split
  next hy =>
    have lin : f .b + f .ab*x ≤ 0.01152 := by
      linarith only [hb.2, hab.1, mul_le_mul_of_nonpos_left hx.1 hn]
    linarith only [sq, hy, mul_le_mul_of_nonneg_right lin hy, sq_nonneg (y-0.328)]
  next hy =>
    have lin : -0.03834 ≤ f .b + f .ab*x := by
      linarith only [hb.1, hab.1, mul_le_mul_of_nonpos_left hx.2 hn]
    linarith only [sq, hy, mul_le_mul_of_nonpos_right lin (le_of_not_ge hy), sq_nonneg (y+0.164)]

private theorem mixed_bound (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hx : x ∈ Icc (-0.12:ℝ) 0.28) (hy : y ∈ Icc (-0.67:ℝ) 1.73)
    (hd : d^2 ≤ 2.88) (c : ℝ) :
    f .cc*c^2 + mixed f x y d*c*d ≤ 0.06*d^2 := by
  have hcd := h .cd
  have hacd := h .acd
  have hbcd := h .bcd
  have hcddd := h .cddd
  have hcc := (h .cc).2
  simp only [mem_Icc, lower, upper] at hcd hacd hbcd hcddd hcc
  have hn : f .acd ≤ 0 := by linarith only [hacd.2]
  have hp : 0 ≤ f .cddd := by linarith only [hcddd.1]
  have t : |f .bcd*y| ≤ 0.0095 := by
    rw [abs_mul]
    have l : |f .bcd| ≤ 0.00545 := abs_le.mpr ⟨hbcd.1, by linarith only [hbcd.2]⟩
    have r : |y| ≤ 1.73 := abs_le.mpr ⟨by linarith only [hy.1], hy.2⟩
    exact (mul_le_mul l r (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have small : mixed f x y d ∈ Icc (-0.16:ℝ) 0 := by
    unfold mixed
    constructor
    · linarith only [hcd.1, hacd.1, mul_le_mul_of_nonpos_left hx.2 hn, (abs_le.mp t).1,
        mul_nonneg hp (sq_nonneg d)]
    · linarith only [hcd.2, hacd.1, mul_le_mul_of_nonpos_left hx.1 hn, (abs_le.mp t).2,
        mul_le_mul_of_nonneg_left hd hp, hcddd.2]
  have sq := mul_le_mul_of_nonneg_right hcc (sq_nonneg c)
  rcases le_total 0 (c*d) with pos|neg
  · linarith only [sq, sq_nonneg c, sq_nonneg d, mul_nonpos_of_nonpos_of_nonneg small.2 pos]
  · linarith only [sq, neg, sq_nonneg d, sq_nonneg (c+0.74*d),
      mul_le_mul_of_nonpos_right small.1 neg]

private theorem drift_bound (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hx : x ∈ Icc (-0.12:ℝ) 0.28)
    (budget : (x+1.72)^2 + (y-0.53)^2 + c^2 + d^2/2 ≤ 4) :
    (drift f x y c d + 0.06)*d^2 ≤ reserve y := by
  have hadd := h .add
  have hbdd := h .bdd
  have habdd := h .abdd
  have hdd := (h .dd).2
  have haadd := (h .aadd).2
  have hbbdd := (h .bbdd).2
  have hccdd := (h .ccdd).2
  have hdddd := (h .dddd).2
  simp only [mem_Icc, lower, upper] at hadd hbdd habdd hdd haadd hbbdd hccdd hdddd
  have hn : f .add ≤ 0 := by linarith only [hadd.2]
  have hp : 0 ≤ f .abdd := by linarith only [habdd.1]
  let m := 0.066568 + f .bdd + f .abdd*x
  have hm : m ∈ Icc (0:ℝ) 0.122 := by
    unfold m
    constructor
    · linarith only [hbdd.1, habdd.2, mul_le_mul_of_nonneg_left hx.1 hp]
    · linarith only [hbdd.2, habdd.2, mul_le_mul_of_nonneg_left hx.2 hp]
  have cap : drift f x y c d ≤ -0.11 + m*y - 0.041*y^2 := by
    unfold drift m
    linarith only [budget, hx.1, hdd, hadd.1, mul_le_mul_of_nonpos_left hx.1 hn,
      mul_le_mul_of_nonneg_right haadd (sq_nonneg x),
      mul_le_mul_of_nonneg_right hbbdd (sq_nonneg y),
      mul_le_mul_of_nonneg_right hccdd (sq_nonneg c),
      mul_le_mul_of_nonneg_right hdddd (sq_nonneg d), sq_nonneg x, sq_nonneg y, sq_nonneg c]
  unfold reserve
  split
  next hy =>
    have hd : d^2 ≤ 2.88 := by
      linarith only [budget, sq_nonneg (y-0.53), sq_nonneg c, hx.1, sq_nonneg (x+0.12)]
    have cap' : drift f x y c d + 0.06 ≤ 0.034*y^2 := by
      linarith only [cap, hy, mul_le_mul_of_nonneg_right hm.2 hy, sq_nonneg (y-0.815)]
    linarith only [mul_le_mul_of_nonneg_right cap' (sq_nonneg d),
      mul_le_mul_of_nonneg_left hd (sq_nonneg y), sq_nonneg y]
  next hy =>
    have neg : drift f x y c d + 0.06 ≤ 0 := by
      linarith only [cap, sq_nonneg y, mul_nonpos_of_nonneg_of_nonpos hm.1 (le_of_not_ge hy)]
    exact mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg d)

private theorem centered (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hx : x ∈ Icc (-0.12:ℝ) 0.28)
    (budget : (x+1.72)^2 + (y-0.53)^2 + c^2 + d^2/2 ≤ 4) :
    eval f x y c d ≤ 1.6611 := by
  have cost : (y-0.53)^2 + d^2/2 ≤ 1.44 := by
    linarith only [budget, sq_nonneg c, hx.1, sq_nonneg (x+0.12)]
  have hy : y ∈ Icc (-0.67:ℝ) 1.73 := by
    constructor
    · linarith only [cost, sq_nonneg d, sq_nonneg (y+0.67)]
    · linarith only [cost, sq_nonneg d, sq_nonneg (y-1.73)]
  have hd : d^2 ≤ 2.88 := by linarith only [cost, sq_nonneg (y-0.53)]
  have const := (h .unit).2
  simp only [upper] at const
  have mix := mixed_bound h hx hy hd c
  have quartic := drift_bound h hx budget
  unfold mixed at mix
  unfold drift at quartic
  rw [eval_eq]
  linarith only [const, first h hx, second h hx y, mix, quartic]

theorem dominate {f : Term → ℝ} {a b c d : ℝ}
    (h : ∀ k, f k ∈ Icc (lower k) (upper k)) (ha : a ∈ Icc (1.6:ℝ) 2)
    (budget : a^2 + b^2 + c^2 + d^2/2 ≤ 4) :
    eval f (a-1.72) (b+0.53) c d ≤ 1.6611 := by
  apply centered h
  · constructor <;> linarith only [ha.1, ha.2]
  · rwa [sub_add_cancel, add_sub_cancel_right]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate
