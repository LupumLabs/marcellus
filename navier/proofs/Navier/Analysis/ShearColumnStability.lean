import Navier.Analysis.ShearColumnLadderSupport
import Navier.Analysis.ShearColumnDiagonalPrice

/-! # A transverse neighborhood of the real roll

Compare with a pure roll of the same drift. V is the squared velocity
difference in forward time. D is the squared difference of the unscaled
passive adjoints in reverse time. The velocity test uses Poincaré on
the difference and the pure roll strain. The adjoint test integrates
by parts onto the difference and uses the maximum principle bound two
on the reference scalar. J prices the changed source pairing.
-/

namespace Navier.Shear.Nonlinear.Column

open Real Set LadderPath

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H]

structure RollComparison (c r : Response H) (T : ℝ) where
  V : ℝ → ℝ
  D : ℝ → ℝ
  J : ℝ → ℝ
  budget : r.spend ≤ c.spend
  start : D 0 = 0 ∧ J 0 = 0
  flow : ∀ s ∈ Icc 0 T, 0 ≤ V s ∧ ∃ v, HasDerivAt V v s ∧
    v ≤ 2*(r.roll * exp (-s) - 1)*V s
  adjoint : ∀ t ∈ Icc 0 T, ∃ d g : ℝ, HasDerivAt D d t ∧
    d ≤ -2*g^2 + 4*√(V (T-t))*g
  source : ∀ t ∈ Icc 0 T, ∃ j, HasDerivAt J j t ∧ j ≤ 6 * √(D t)
  forced : c.forced ≤ r.forced + J T + 6 * √(D T)
  passive : ‖c.passive‖ ≤ ‖r.passive‖ + √(D T)

namespace RollComparison

variable {c r : Response H} {T t k : ℝ}

private def growth (s : ℝ) := 2*(3.81*(1-exp (-s)) - s)

private theorem growth_rate (s : ℝ) :
    HasDerivAt growth (2*(3.81*exp (-s)-1)) s := by
  refine (((((decay s).const_sub 1).const_mul 3.81).sub
    (hasDerivAt_id' s)).const_mul 2).congr_deriv ?_
  ring

private theorem clock (peak : LinearPeak T) (ht : t ∈ Icc 0 T) :
    exp (growth t) ≤ 10.65 * exp (-1.98*(T-t)) := by
  have early : growth t - 1.98*t ≤ growth T - 1.98*T := by
    have h : -(growth T - 1.98*T) ≤ -(growth t - 1.98*t) := by
      apply dec (f := fun s => -(growth s - 1.98*s)) ht.2
      intro s hs
      refine ⟨_, ((growth_rate s).sub ((hasDerivAt_id' s).const_mul 1.98)).neg, ?_⟩
      linarith only [peak.coordinate.1, exp_le_exp.mpr (neg_le_neg hs.2)]
    linarith
  have top : growth T ≤ 2.34 := by
    unfold growth
    linarith only [peak.coordinate.1, peak.time.1]
  have cap : exp 2.34 ≤ 10.65 := by
    have h := (abs_le.mp (exp_bound (x := 0.78) (n := 5) (by norm_num) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    rw [show (2.34 : ℝ) = (3:ℕ)*0.78 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (show exp 0.78 ≤ 2.2 by linarith) 3).trans
      (by norm_num)
  refine (exp_le_exp.mpr (show growth t ≤ 2.34 + -1.98*(T-t) by linarith)).trans ?_
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right cap (exp_pos _).le

private theorem velocity (h : RollComparison c r T) (peak : LinearPeak T)
    (budget : c.spend ≤ 14.45) (ht : t ∈ Icc 0 T) :
    h.V t ≤ 10.65 * exp (-1.98*(T-t)) * h.V 0 := by
  have b : r.roll ≤ 3.81 := by nlinarith only [r.budget, h.budget, budget]
  have H : exp (-growth t) * h.V t ≤ exp (-growth 0) * h.V 0 := by
    apply dec (f := fun s => exp (-growth s) * h.V s) ht.1
    intro s hs
    obtain ⟨pos, v, dv, rate⟩ := h.flow s ⟨hs.1, hs.2.trans ht.2⟩
    refine ⟨_, (growth_rate s).neg.exp.mul dv, ?_⟩
    simp only [Pi.neg_apply]
    have b' := mul_le_mul_of_nonneg_right b (mul_nonneg (exp_pos (-s)).le pos)
    linarith only [mul_le_mul_of_nonneg_left rate (exp_pos (-growth s)).le,
      mul_le_mul_of_nonneg_left b' (exp_pos (-growth s)).le]
  rw [show growth 0 = 0 by norm_num [growth], neg_zero, exp_zero, one_mul, exp_neg,
    inv_mul_le_iff₀ (exp_pos _)] at H
  exact H.trans (mul_le_mul_of_nonneg_right (clock peak ht)
    (h.flow 0 (left_mem_Icc.mpr peak.mem.1)).1)

private theorem adjoint_error (h : RollComparison c r T) (peak : LinearPeak T)
    (budget : c.spend ≤ 14.45) (ht : t ∈ Icc 0 T) : √(h.D t) ≤ 2.8 * √(h.V 0) := by
  have pos := (h.flow 0 (left_mem_Icc.mpr peak.mem.1)).1
  have cap : h.D t ≤ (1 - exp (-1.98*t)) * (21.3/1.98*h.V 0) := by
    apply compare (g := fun s => (1 - exp (-1.98*s)) * (21.3/1.98*h.V 0))
      ht (by simp [h.start.1])
    intro s hs
    have sub : T-s ∈ Icc (0:ℝ) T := by constructor <;> linarith [ht.2, hs.1, hs.2]
    have flow := h.velocity peak budget sub
    rw [sub_sub_cancel] at flow
    obtain ⟨d,g,hd,test⟩ := h.adjoint s hs
    refine ⟨d,_,hd,((((hasDerivAt_id' s).const_mul (-1.98)).exp.const_sub 1).mul_const _),?_⟩
    have sq := sq_sqrt (h.flow _ sub).1
    linarith only [flow, test, sq, sq_nonneg (g - √(h.V (T-s)))]
  have small := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5229)
    (show 0.5229 ≤ exp (-T) by linarith [peak.coordinate.1]) 2).trans
    (show exp (-T)^2 ≤ exp (-1.98*t) by
      rw [← exp_nat_mul]; apply exp_le_exp.mpr; norm_num; linarith [ht.2, ht.1])
  apply (sqrt_le_left (by positivity)).mpr
  rw [mul_pow, sq_sqrt pos]
  linarith only [cap, mul_le_mul_of_nonneg_right small pos, pos]

/-- Only differences in the two adjoint observations enter. The
reference and competitor may optimize their scalar launches separately. -/
theorem reduced (h : RollComparison c r T) (peak : LinearPeak T)
    (column : PassivePath c T) (reference : LadderPath r T k)
    (budget : c.spend ≤ 14.45) :
    c.Reduced (1.665 + 31.52 * √(h.V 0)) 0.192 := by
  have root := sqrt_nonneg (h.V 0)
  have endpoint := h.adjoint_error peak budget (right_mem_Icc.mpr peak.mem.1)
  have source : h.J T ≤ 6 * (2.8 * √(h.V 0)) * T := by
    apply compare (g := fun t => 6 * (2.8 * √(h.V 0)) * t)
      (right_mem_Icc.mpr peak.mem.1) (by simp [h.start.2])
    intro t ht
    obtain ⟨j,hj,cap⟩ := h.source t ht
    exact ⟨_,_,hj,(hasDerivAt_id' t).const_mul _,
      by linarith only [cap, h.adjoint_error peak budget ht]⟩
  have cap : ‖c.passive‖ ≤ 0.523 := by
    have e := column.energy_le le_rfl peak.mem.1 le_rfl
    rw [column.initial.1] at e
    apply le_of_sq_le_sq _ (by norm_num)
    rw [column.passive]
    exact (mul_le_of_le_one_right (sq_nonneg _) e).trans
      (pow_le_pow_left₀ (exp_pos _).le (by linarith [peak.coordinate.2]) 2)
  have change : ‖c.passive‖^2 - ‖r.passive‖^2 ≤ 1.046 * (2.8 * √(h.V 0)) := by
    by_cases hr : ‖c.passive‖ ≤ ‖r.passive‖
    · exact (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hr 2)).trans (by positivity)
    rw [sq_sub_sq]
    exact mul_le_mul (by linarith) (by linarith [h.passive]) (by linarith) (by norm_num)
  have base := reference.reduced peak
  unfold Response.Reduced at *
  linarith only [base, h.budget, change, source, h.forced, endpoint, root,
    mul_le_mul_of_nonneg_right peak.time.2.le root]

/-- At large spend the diagonal price already suffices, so no global
upper bound on local roll amplitude enters this neighborhood test. -/
theorem supports [InnerProductSpace ℝ H] (h : RollComparison c r T) (peak : LinearPeak T)
    (column : DiagonalPath c T) (reference : LadderPath r T k)
    (close : √(h.V 0) ≤ 0.000475) : c.Supports 1.68 0.192 := by
  apply (column.core_iff peak).mpr
  intro _ budget
  have price := h.reduced peak column.toPassivePath reference budget.le
  unfold Response.Reduced at *
  linarith only [price, close]

end RollComparison

open Finset in
/-- Pure rolls cost zero excess. A general diagonal path can use 1.093.
Small errors may instead use the comparison price at the same slope. -/
theorem mixture_of_excess [InnerProductSpace ℝ H]
    {ι : Type*} {s : Finset ι} {w excess : ι → ℝ}
    (C : ι → Response H) (launch : ι → H) (hw : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i = 1) (budget : ∑ i ∈ s, w i * (C i).energy (launch i) ≤ 4)
    (cost : ∑ i ∈ s, w i * excess i ≤ 0.015)
    (line : ∀ i ∈ s, (C i).Supports (1.665 + excess i) 0.192) :
    ∑ i ∈ s, w i * (C i).amplitude (launch i) ≤ 2.448 := by
  refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (line i hi (launch i)) (hw i hi)).trans ?_
  simp only [mul_add, mul_left_comm (w _) (0.192:ℝ), sum_add_distrib, ← sum_mul, ← mul_sum, mass]
  linarith only [cost, budget]

end
end Navier.Shear.Nonlinear.Column

/-- info: 'Navier.Shear.Nonlinear.Column.RollComparison.reduced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollComparison.reduced

/-- info: 'Navier.Shear.Nonlinear.Column.RollComparison.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollComparison.supports

/-- info: 'Navier.Shear.Nonlinear.Column.mixture_of_excess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.mixture_of_excess
