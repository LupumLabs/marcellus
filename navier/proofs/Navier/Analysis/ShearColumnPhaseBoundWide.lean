import Navier.Analysis.ShearColumnPhaseBound
import Navier.Analysis.ShearColumnPhaseBoundSquares

/-!
# Extension to first amplitude 1.4224

Write x and y for the centered first and second sine amplitudes.
Below first amplitude 1.6, the linear charge in x pays the change
of the mixed coefficient from its value at the left endpoint.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Set

set_option autoImplicit false
noncomputable section

variable {f : Term → ℝ} {x y c d p : ℝ}

private theorem base_bound (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hp : p ∈ Icc (0.17:ℝ) 0.2976) (hx : x ∈ Icc (-p) (-0.12)) (y : ℝ) :
    f .unit + f .a*x + f .b*y + f .aa*x^2 + f .bb*y^2 + f .ab*x*y ≤
      1.64738 + 0.04493*p + 0.14610*p^2 + (0.00141+0.08423*p)*|y|
         - 0.11757*y^2 - 0.04493*(x+p) := by
  have h0 := (h .unit).2
  have ha := (h .a).1
  have hb := h .b
  have haa := (h .aa).2
  have hbb := (h .bb).2
  have hab := h .ab
  simp only [mem_Icc, lower, upper] at h0 ha hb haa hbb hab
  have hn : x ≤ 0 := by linarith only [hx.2]
  have lin : |f .b + f .ab*x| ≤ 0.00141+0.08423*p := by
    rw [abs_le]
    constructor
    · linarith only [hb.1, hp.1, hn, mul_le_mul_of_nonpos_right hab.2 hn]
    · linarith only [hb.2, hx.1, mul_le_mul_of_nonpos_right hab.1 hn]
  have sq : x^2 ≤ p^2 := by
    have top : x ≤ p := by linarith only [hp.1, hn]
    linarith only [mul_nonneg (sub_nonneg.mpr top) (sub_nonneg.mpr hx.1)]
  have t := (le_abs_self ((f .b + f .ab*x)*y)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right lin (abs_nonneg _)))
  linarith only [h0, mul_le_mul_of_nonpos_right ha hn, t, sq,
    mul_le_mul_of_nonneg_right haa (sq_nonneg x), mul_le_mul_of_nonneg_right hbb (sq_nonneg y)]

private theorem small_cross (y c d : ℝ) :
    0.00545*|y| * |c| * |d| ≤ 0.0033*y^2 + 0.00226*c^2*d^2 := by
  have sq := sq_nonneg (|y| - 0.826*|c| * |d|)
  rw [sub_sq, sq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at sq
  linarith only [sq, mul_nonneg (mul_nonneg (abs_nonneg y) (abs_nonneg c)) (abs_nonneg d),
    mul_nonneg (sq_nonneg c) (sq_nonneg d)]

private theorem cross_bound (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hp : p ∈ Icc (0.17:ℝ) 0.2976) (hx : x ∈ Icc (-p) (-0.12)) (hc : c^2 ≤ 2) (hd : d^2 ≤ 4) (y : ℝ) :
    f .cd*c*d + f .cc*c^2 + f .acd*x*c*d + f .bcd*y*c*d + f .cddd*c*d^3 ≤
      (0.14166 - 0.01186*p - 0.00128*d^2)*|c| * |d| - 0.10914*c^2 +
      0.04493*(x+p) + 0.0033*y^2 + 0.00226*c^2*d^2 := by
  have hcd := h .cd
  have hcc := (h .cc).2
  have hacd := h .acd
  have hbcd := h .bcd
  have hcddd := h .cddd
  simp only [mem_Icc, lower, upper] at hcd hcc hacd hbcd hcddd
  have hn : x ≤ 0 := by linarith only [hx.2]
  let z := f .cd + f .acd*x + f .cddd*d^2
  have hz : |z| ≤ 0.14166 - 0.01186*p - 0.00128*d^2 + 0.01186*(x+p) := by
    unfold z
    rw [abs_le]
    constructor
    · linarith only [hcd.1, mul_le_mul_of_nonpos_right hacd.2 hn,
        mul_le_mul_of_nonneg_right hcddd.1 (sq_nonneg d)]
    · linarith only [hcd.2, hx.1, hp.2, hd, mul_le_mul_of_nonpos_right hacd.1 hn,
        mul_le_mul_of_nonneg_right hcddd.2 (sq_nonneg d)]
  have b : |f .bcd| ≤ 0.00545 := abs_le.mpr ⟨hbcd.1, by linarith only [hbcd.2]⟩
  have one := le_abs_self (z * (c*d))
  have two := le_abs_self (f .bcd * (y*(c*d)))
  rw [abs_mul, abs_mul] at one
  rw [abs_mul, abs_mul, abs_mul] at two
  have cd : |c| * |d| ≤ 3 := by
    have sq := sq_nonneg (|c| - |d|)
    rw [sub_sq, sq_abs, sq_abs] at sq
    linarith only [hc, hd, sq]
  have shift : 0 ≤ x + p := by linarith only [hx.1]
  unfold z at one hz
  linarith only [one, two, shift, mul_le_mul_of_nonneg_right hcc (sq_nonneg c),
    mul_le_mul_of_nonneg_right hz (mul_nonneg (abs_nonneg c) (abs_nonneg d)),
    mul_le_mul_of_nonneg_right b (mul_nonneg (abs_nonneg y)
      (mul_nonneg (abs_nonneg c) (abs_nonneg d))),
    mul_le_mul_of_nonneg_left cd shift, small_cross y c d]

private theorem drift_cap (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hp : p ∈ Icc (0.17:ℝ) 0.2976) (hx : x ∈ Icc (-p) (-0.12)) (hy : |y| ≤ 2)
    (budget : (x+1.72)^2 + (y-0.53)^2 + c^2 + d^2/2 ≤ 4) :
    f .dd + f .add*x + f .bdd*y + f .aadd*x^2 + f .bbdd*y^2 +
      f .abdd*x*y + f .dddd*d^2 + f .ccdd*c^2 ≤
      -0.19299 + 0.07064*p + 0.04549*p^2 + 0.0628*(4-(1.72-p)^2-0.53^2) +
        (0.114498 - 0.02246*p)*|y| - 0.04102*y^2 - 0.04092*c^2 := by
  have hadd := (h .add).1
  have hbdd := h .bdd
  have habdd := h .abdd
  have hdd := (h .dd).2
  have haadd := (h .aadd).2
  have hbbdd := (h .bbdd).2
  have hccdd := (h .ccdd).2
  have hdddd := (h .dddd).2
  simp only [mem_Icc, lower, upper] at hadd hbdd habdd hdd haadd hbbdd hccdd hdddd
  have hn : x ≤ 0 := by linarith only [hx.2]
  let m := 0.066568 + f .bdd + f .abdd*x
  have hm : 0 ≤ m := by
    unfold m
    linarith only [hbdd.1, hx.1, hp.2, mul_le_mul_of_nonpos_right habdd.2 hn]
  have top : m ≤ 0.114498 - 0.02246*p + 0.02246*(x+p) := by
    unfold m
    linarith only [hbdd.2, mul_le_mul_of_nonpos_right habdd.1 hn]
  have lin : m*y ≤ (0.114498 - 0.02246*p)*|y| + 0.04492*(x+p) := by
    have shift : 0 ≤ x + p := by linarith only [hx.1]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self y) hm,
      mul_le_mul_of_nonneg_right top (abs_nonneg y), mul_le_mul_of_nonneg_left hy shift]
  unfold m at lin
  have shift : 0 ≤ x + p := by linarith only [hx.1]
  linarith only [budget, hx.1, hdd, lin, sq_nonneg (x+p), mul_le_mul_of_nonneg_right hp.2 shift,
    mul_le_mul_of_nonpos_right hadd hn,
    mul_le_mul_of_nonneg_right haadd (sq_nonneg x),
    mul_le_mul_of_nonneg_right hbbdd (sq_nonneg y),
    mul_le_mul_of_nonneg_right hccdd (sq_nonneg c),
    mul_le_mul_of_nonneg_right hdddd (sq_nonneg d)]

/-- p is the distance from the center 1.72 to the left endpoint. -/
theorem envelope (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hp : p ∈ Icc (0.17:ℝ) 0.2976) (hx : x ∈ Icc (-p) (-0.12))
    (budget : (x+1.72)^2 + (y-0.53)^2 + c^2 + d^2/2 ≤ 4) :
    eval f x y c d ≤
      1.64738 + 0.04493*p + 0.14610*p^2 + (0.00141+0.08423*p)*|y| - 0.11427*y^2 +
      (0.14166 - 0.01186*p - 0.00128*d^2)*|c| * |d| - 0.10914*c^2 +
      (-0.19299 + 0.07064*p + 0.04549*p^2 + 0.0628*(4-(1.72-p)^2-0.53^2) +
        (0.114498 - 0.02246*p)*|y| - 0.04102*y^2 - 0.03866*c^2)*d^2 := by
  have cost : 1.4224^2 + (y-0.53)^2 + c^2 + d^2/2 ≤ 4 := by
    linarith only [budget, hp.2, hx.1, sq_nonneg (x+0.2976)]
  have hc : c^2 ≤ 2 := by linarith only [cost, sq_nonneg (y-0.53), sq_nonneg d]
  have hd : d^2 ≤ 4 := by linarith only [cost, sq_nonneg (y-0.53), sq_nonneg c]
  have hy : |y| ≤ 2 := by
    rw [abs_le]
    constructor <;>
      linarith only [cost, sq_nonneg (y-2), sq_nonneg (y+2), sq_nonneg c, sq_nonneg d]
  rw [eval_eq]
  linarith only [base_bound h hp hx y, cross_bound h hp hx hc hd y,
    mul_le_mul_of_nonneg_right (drift_cap h hp hx hy budget) (sq_nonneg d)]

private theorem left (h : ∀ k, f k ∈ Icc (lower k) (upper k))
    (hx : x ∈ Icc (-0.2976:ℝ) (-0.12))
    (budget : (x+1.72)^2 + (y-0.53)^2 + c^2 + d^2/2 ≤ 4) :
    eval f x y c d ≤ 1.67999 := by
  have cost : 1.4224^2 + (y-0.53)^2 + c^2 + d^2/2 ≤ 4 := by
    linarith only [budget, hx.1, sq_nonneg (x+0.2976)]
  have hd : d^2 ≤ 4 := by linarith only [cost, sq_nonneg (y-0.53), sq_nonneg c]
  have realBudget : 1.4224^2 + (|y|-0.53)^2 + |c|^2 + |d|^2/2 ≤ 4 := by
    rw [sub_sq, sq_abs, sq_abs, sq_abs]
    linarith only [cost, le_abs_self y]
  have sq := two_squares (by rwa [sq_abs] : |d|^2 ≤ 4) realBudget
  simp only [sq_abs] at sq
  linarith only [sq, envelope h (p := 0.2976) (by norm_num) hx budget]

theorem dominate_wide {f : Term → ℝ} {a b c d : ℝ}
    (h : ∀ k, f k ∈ Icc (lower k) (upper k)) (ha : a ∈ Icc (1.4224:ℝ) 2)
    (budget : a^2 + b^2 + c^2 + d^2/2 ≤ 4) :
    eval f (a-1.72) (b+0.53) c d ≤ 1.67999 := by
  rcases le_total a 1.6 with lo|hi
  · apply left h
    · constructor <;> linarith only [ha.1, lo]
    · rwa [sub_add_cancel, add_sub_cancel_right]
  exact (dominate h ⟨hi,ha.2⟩ budget).trans (by norm_num)

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_wide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.dominate_wide
