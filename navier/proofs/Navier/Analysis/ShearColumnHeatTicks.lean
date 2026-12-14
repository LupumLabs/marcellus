import Navier.Analysis.ShearColumnTicks
import Navier.Analysis.ShearColumnInterpolant
import Navier.Analysis.ShearNonlinearTime

/-!
# Heat and terminal mass in integer ticks

At each knot the power accumulates at most one tick per step. Rounding
the rational power down to its integer center costs one further tick.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

open Real

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

private theorem step_ticks (peak : LinearPeak T) :
    999367099806 ≤ (scale : ℝ) * exp (-(T / cells)) ∧
    (scale : ℝ) * exp (-(T / cells)) ≤ 999367099807 := by
  have lo := (abs_le.mp (exp_bound (x := -(0.64829497291 / 1024)) (n := 4)
    (by norm_num) (by decide))).1
  have hi := (abs_le.mp (exp_bound (x := -(0.64829497290 / 1024)) (n := 4)
    (by norm_num) (by decide))).2
  have left : exp (-(0.64829497291 / 1024)) ≤ exp (-(T / 1024)) :=
    exp_le_exp.mpr (by linarith only [peak.time.2])
  have right : exp (-(T / 1024)) ≤ exp (-(0.64829497290 / 1024)) :=
    exp_le_exp.mpr (by linarith only [peak.time.1])
  norm_num [Finset.sum_range_succ, Nat.factorial, scale, cells, -exp_le_exp] at lo hi left right ⊢
  constructor
  · linarith only [lo, left]
  · linarith only [hi, right]

private theorem power_ticks {s x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (h : |s*x - s*y| ≤ 1) (i : ℕ) :
    |s*x^i - s*y^i| ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    refine (abs_sub_le _ (s * (y^i*x)) _).trans (add_le_add ?_ ?_)
    · rw [← mul_assoc, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg hx]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx').trans ih
    · rw [mul_comm (y^i) x, mul_comm (y^i) y, ← mul_assoc, ← mul_assoc, ← sub_mul,
        abs_mul, abs_of_nonneg (pow_nonneg hy i)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy hy')).trans h

private theorem quotient_ticks (a b : ℕ) (hb : 0 < b) :
    |(a : ℝ) / b - ((a / b : ℕ) : ℝ)| ≤ 1 := by
  have pos : (0 : ℝ) < b := by exact_mod_cast hb
  have lo : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ pos]
    exact_mod_cast Nat.div_mul_le_self a b
  rw [abs_of_nonneg (sub_nonneg.mpr lo), sub_le_iff_le_add, div_le_iff₀ pos, add_comm, mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem decay_ticks (peak : LinearPeak T) (i : ℕ) :
    |(scale : ℝ) * exp (-knotAt T cells i) - ((decay i).pos : ℝ)| ≤ ((decay i).rad : ℝ) := by
  have hs : 0 < scale := by decide
  have hx : exp (-(T / cells)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg peak.mem.1 (by positivity)))
  let y := (999367099806 : ℝ) / scale
  have he : (scale : ℝ) * y = 999367099806 :=
    mul_div_cancel₀ _ (by exact_mod_cast hs.ne')
  have hy : y ≤ 1 := by norm_num [y, scale]
  have step : |(scale : ℝ) * exp (-(T / cells)) - (scale : ℝ) * y| ≤ 1 := by
    rw [he, abs_le]
    constructor <;> linarith only [(step_ticks peak).1, (step_ticks peak).2]
  have power := power_ticks (exp_pos _).le hx (by unfold y; positivity) hy step i
  have down := quotient_ticks (scale * 999367099806^i) (scale^i) (pow_pos hs i)
  rw [knotAt, ← mul_neg, exp_nat_mul]
  simp only [decay, Nat.cast_add, Nat.cast_one]
  refine (abs_sub_le _ ((scale : ℝ)*y^i) _).trans (add_le_add power ?_)
  rw [show (scale : ℝ)*y^i = (↑(scale * 999367099806^i : ℕ) : ℝ) / ↑(scale^i : ℕ) by
    unfold y
    push_cast
    rw [div_pow, mul_div_assoc]]
  exact down

theorem mass_ticks (peak : LinearPeak T) :
    |(scale : ℝ) * massPrice 0.192 T - 178035629937| ≤ 3 := by
  have lo := pow_le_pow_left₀ (by norm_num) peak.coordinate.1.le 2
  have hi := pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 2
  rw [abs_le, massPrice]
  norm_num [scale]
  constructor <;> linarith only [lo, hi]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.decay_ticks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.decay_ticks

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.mass_ticks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Replay.mass_ticks
