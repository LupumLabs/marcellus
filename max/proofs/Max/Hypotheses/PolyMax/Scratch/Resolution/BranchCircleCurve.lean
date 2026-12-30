import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSites

/-! # Exact distance-ratio curves for arbitrary concyclic sites

Keep the tangential projection of the observation proportional to
its old projection. The new squared height then solves a quadratic
identity independent of the site. This gives a continuous arc of
equilibria wherever the height equation has positive discriminant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCurve

open Electrostatics BranchCircleField BranchCircleSites Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x c e : Space} {R a : ℝ}

def disc (c e : Space) (R : ℝ) (x : Space) (a : ℝ) :=
  (a*⟪e,x-c⟫)^2 + (1-a)*(a*‖x-c‖^2-R^2)

def shift (c e : Space) (R : ℝ) (x : Space) (a : ℝ) :=
  (if 0 ≤ ⟪e,x-c⟫ then Real.sqrt (disc c e R x a) else -Real.sqrt (disc c e R x a)) -
    a*⟪e,x-c⟫

def curve (c e : Space) (R : ℝ) (x : Space) (a : ℝ) :=
  c + (a • (x-c) + shift c e R x a • e)

theorem base (c e : Space) (R : ℝ) (x : Space) : curve c e R x 1 = x := by
  have zero : shift c e R x 1 = 0 := by
    simp only [shift,disc,sub_self,zero_mul,one_mul,add_zero,Real.sqrt_sq_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg h,sub_self]
    rw [abs_of_neg (lt_of_not_ge h),neg_neg,sub_self]
  rw [curve,zero,zero_smul,one_smul,add_zero,add_sub_cancel]

theorem continuous (c e : Space) (R : ℝ) (x : Space) : Continuous (curve c e R x) := by
  unfold curve shift disc
  split_ifs <;> fun_prop

theorem solve (ok : 0 ≤ disc c e R x a) :
    (shift c e R x a + a*⟪e,x-c⟫)^2 = disc c e R x a := by
  rw [shift,sub_add_cancel]
  split_ifs <;> simp [Real.sq_sqrt ok]

theorem ratio (h : BranchCircleSites.Ring p c e R) (pos : 0 < a)
    (ok : 0 ≤ disc c e R x a) (i) :
    dist (curve c e R x a) (p i) = Real.sqrt a * dist x (p i) := by
  have rel := solve ok
  rw [disc] at rel
  have src : x-p i = (x-c)-(p i-c) := by abel
  have dst : curve c e R x a-p i =
      (a • (x-c)-(p i-c)) + shift c e R x a • e := by unfold curve; abel
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_eq_norm,dst,norm_add_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,h.unit,mul_pow,mul_pow,sq_abs,sq_abs,h.radius,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm e _,
    inner_sub_right e,
    real_inner_smul_right,h.plane,mul_pow,Real.sq_sqrt pos.le,dist_eq_norm,src,
    norm_sub_sq_real (x-c) (p i-c),h.radius]
  linear_combination rel

theorem root (h : BranchCircleSites.Ring p c e R) (crit : Equilibrium p q x)
    (zero : value p q x = 0) (pos : 0 < a) (ok : 0 ≤ disc c e R x a) :
    Equilibrium p q (curve c e R x a) :=
  preserve crit zero (Real.sqrt_pos.mpr pos) (ratio h pos ok)

theorem separate [NeZero n] (h : BranchCircleSites.Ring p c e R) (away : ∀ i, x ≠ p i)
    (pos : 0 < a) (ok : 0 ≤ disc c e R x a) (ne : a ≠ 1) :
    curve c e R x a ≠ x := by
  intro eq
  have f := ratio h pos ok 0
  rw [eq] at f
  have one := (mul_right_cancel₀ (dist_ne_zero.mpr (away 0)) (f.symm.trans (one_mul _).symm))
  exact ne (by rw [← Real.sq_sqrt pos.le,one,one_pow])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCurve
