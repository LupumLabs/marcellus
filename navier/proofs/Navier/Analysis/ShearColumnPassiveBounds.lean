import Navier.Analysis.ShearColumnPassive

/-!
#. Prices for the joint passive estimate

The unrestricted line uses a fractional terminal charge. The proposed
steeper intercept test uses two different charges to reduce its domain.
All constants are checked here using the linear peak box.
-/

namespace Navier.Shear.Nonlinear.Column.PassivePath

open Set Real

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H}
variable {T u x d m A B β : ℝ}

/-- A price on the scalar launch and a price on the roll need not agree.
Keeping the roll price distinct allows a second test on large drift. -/
theorem priced (p : PassivePath c T) (hu : u ∈ Icc 0 T) (hx : x ∈ Icc 0 1)
    (cut : x = 1 ∨ u = T) (hd : 0 ≤ d) (hm : d < m) (hb : 0 ≤ β)
    (cover : exp (-T)^2 ≤ 4 * β * d)
    (intercept : 9 * (x * exp (-u))^2 ≤ (A - m) * (m - d))
    (roll : 18 * exp (-T)^2 * cost x u ≤ B * m) :
    ‖c.passive‖^2 ≤ 4 * β * (A + B * c.roll^2 - c.forced) := by
  have nonneg : 0 ≤ p.E T := (sq_nonneg _).trans (p.projection T
    (right_mem_Icc.mpr (hu.1.trans hu.2)))
  rw [p.passive]
  refine (mul_le_mul_of_nonneg_right cover nonneg).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha := (div_le_iff₀ (sub_pos.mpr hm)).mpr intercept
  have hr : 18 * (exp (-T) * c.roll)^2 / m * cost x u ≤ B * c.roll^2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (hd.trans_lt hm)).mpr
    linarith only [mul_le_mul_of_nonneg_right roll (sq_nonneg c.roll)]
  linarith only [p.joint hu hx cut hd hm, ha, hr]

private theorem square (peak : LinearPeak T) :
    exp (-T)^2 ∈ Icc (0.273462 : ℝ) 0.273463 := by
  constructor
  · exact le_trans (by norm_num : (0.273462 : ℝ) ≤ 0.52293663821004^2)
      (pow_le_pow_left₀ (by norm_num) peak.coordinate.1.le _)
  · exact (pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 2).trans (by norm_num)

private theorem roll_price (peak : LinearPeak T) {K : ℝ}
    (hc : cost x u ≤ K) (hk : 0 ≤ K) (compare : 18 * 0.273463 * K ≤ B * m) :
    18 * exp (-T)^2 * cost x u ≤ B * m := by
  refine le_trans ?_ compare
  rw [mul_assoc, mul_assoc 18]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (square peak).2 hk)

private theorem short_decay : exp (-0.4) ≤ 0.670321 := by
  have h := (abs_le.mp (exp_bound (x := -0.4) (n := 7) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

/-- The second charge uses only the first 0.4 units of reverse time. -/
theorem early_cut (p : PassivePath c T) (peak : LinearPeak T) :
    ‖c.passive‖^2 ≤ 0.768 * (4.40220 + 0.030248 * c.roll^2 - c.forced) := by
  rw [show (0.768 : ℝ) = 4 * 0.192 by norm_num]
  apply p.priced (u := 0.4) (x := 1) (m := 2.6) (d := 0.35608) (β := 0.192)
    ⟨by norm_num, by linarith [peak.time.1]⟩ ⟨zero_le_one, le_rfl⟩ (Or.inl rfl)
    (by norm_num) (by norm_num) (by norm_num) ((square peak).2.trans (by norm_num))
  · rw [one_mul]
    linarith only [pow_le_pow_left₀ (exp_pos _).le short_decay 2]
  apply roll_price peak (K := 0.015977) _ (by norm_num) (by norm_num)
  unfold cost
  linarith only [short_decay, sq_nonneg (exp (-0.4) - 0.670321)]

variable [InnerProductSpace ℝ H]

/-- Full horizon, with 87 percent of the initial copy charged to energy.
No small-roll assumption or upper bound on spend. -/
theorem global_line (p : PassivePath c T) (peak : LinearPeak T) :
    c.Supports 3.095 0.2295 := by
  rw [c.supports_iff (by norm_num)]
  have cost_bound : cost 0.87 T ≤ 0.093164 := by
    unfold cost
    linarith only [peak.time.2, peak.coordinate.2, (square peak).1]
  have h := p.priced (u := T) (x := 0.87) (m := 2) (d := 0.298) (β := 0.2295)
    (A := 3.095) (B := 0.2295) (right_mem_Icc.mpr peak.mem.1) (by constructor <;> norm_num)
    (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) ((square peak).2.trans (by norm_num))
    (by rw [mul_pow]; linarith only [(square peak).2])
    (roll_price peak cost_bound (by norm_num) (by norm_num))
  unfold Response.Reduced
  linarith only [h, c.budget]

/-- The candidate line now needs checks only between these two exclusions. -/
theorem core_iff (p : PassivePath c T) (peak : LinearPeak T) :
    c.Supports 1.68 0.192 ↔
      (0.482 < c.roll → c.spend < 16.83 → c.Reduced 1.68 0.192) := by
  rw [c.supports_iff (by norm_num)]
  refine ⟨fun h _ _ => h, fun core => ?_⟩
  by_cases big : 16.83 ≤ c.spend
  · unfold Response.Reduced
    linarith only [p.early_cut peak, c.budget, big]
  rcases lt_or_ge 0.482 c.roll with high | small
  · exact core high (lt_of_not_ge big)
  have cheap : cost 0 T ≤ 0.648295 := by
    unfold cost
    linarith only [peak.time.2]
  have h := p.priced (u := T) (x := 0) (m := 0.86) (d := 0.35608) (β := 0.192)
    (A := 0.86) (B := 3.711) (right_mem_Icc.mpr peak.mem.1) ⟨le_rfl, zero_le_one⟩
    (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) ((square peak).2.trans (by norm_num))
    (by norm_num) (roll_price peak cheap (by norm_num) (by norm_num))
  unfold Response.Reduced
  linarith only [h, c.budget, pow_le_pow_left₀ c.nonneg small 2]

open Finset in
/-- Arbitrary finite column mixtures at mean energy at most four. -/
theorem four {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (peak : LinearPeak T) (C : ι → Response H) (launch : ι → H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (budget : ∑ i ∈ s, w i * (C i).energy (launch i) ≤ 4)
    (paths : ∀ i ∈ s, PassivePath (C i) T) :
    ∑ i ∈ s, w i * (C i).amplitude (launch i) ≤ 4.013 := by
  refine (mixture_le C launch (β := 0.2295) (by norm_num) hw mass budget
    (fun i hi => (paths i hi).global_line peak)).trans ?_
  norm_num

end
end Navier.Shear.Nonlinear.Column.PassivePath

/-- info: 'Navier.Shear.Nonlinear.Column.PassivePath.priced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PassivePath.priced

/-- info: 'Navier.Shear.Nonlinear.Column.PassivePath.early_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PassivePath.early_cut

/-- info: 'Navier.Shear.Nonlinear.Column.PassivePath.global_line' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PassivePath.global_line

/-- info: 'Navier.Shear.Nonlinear.Column.PassivePath.core_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PassivePath.core_iff

/-- info: 'Navier.Shear.Nonlinear.Column.PassivePath.four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PassivePath.four
