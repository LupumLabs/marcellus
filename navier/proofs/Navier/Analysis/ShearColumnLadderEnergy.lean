import Navier.Analysis.ShearColumnLadder

/-! # Energy of the reflected sector and a uniform early cut for large rolls -/

namespace Navier.Shear.Nonlinear.Column.LadderPath

open Real Set

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H} {T k t u : ℝ}

theorem energy_le (p : LadderPath c T k) (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ T) :
    p.E t ≤ p.E u := by
  apply dec hut
  intro s hs
  have h : s ∈ Icc 0 T := ⟨hu.trans hs.1, hs.2.trans ht⟩
  obtain ⟨e, he, b⟩ := p.de s h
  refine ⟨e, he, ?_⟩
  linarith only [b, p.modes s h, sq_nonneg (p.x s),
    sq_nonneg (p.z s), sq_nonneg (p.v s)]

theorem low_le (p : LadderPath c T k) (ht : t ∈ Icc 0 T) : 2 * p.y t ^ 2 ≤ p.E t := by
  linarith only [p.modes t ht, sq_nonneg (p.x t), sq_nonneg (p.z t), sq_nonneg (p.v t)]

theorem slow (p : LadderPath c T k) (ht : t ∈ Icc 0 T) : |p.y t| ≤ k * (exp t - 1) := by
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) : |k * exp s * p.x s| ≤ k * exp s := by
    have hx : |p.x s| ≤ 1 := by
      have cap := p.energy_le le_rfl hs.1 hs.2
      rw [p.initial.2.2.2.1] at cap
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs]
      linarith only [cap, p.modes s hs, sq_nonneg (p.y s), sq_nonneg (p.z s), sq_nonneg (p.v s)]
    have := p.nonneg
    rw [abs_mul, abs_of_nonneg (show 0 ≤ k*exp s by positivity)]
    exact mul_le_of_le_one_right (by positivity) hx
  rw [abs_le, neg_le]
  constructor
  · apply compare (f := fun s => -p.y s) (g := fun s => k*(exp s - 1)) ht
      (by simp [p.initial.2.1])
    intro s hs
    exact ⟨_, _, (p.dy s hs).neg, ((hasDerivAt_exp s).sub_const 1).const_mul k,
      (neg_le_abs _).trans (bound s hs)⟩
  apply compare (g := fun s => k*(exp s - 1)) ht (by simp [p.initial.2.1])
  intro s hs
  exact ⟨_, _, p.dy s hs, ((hasDerivAt_exp s).sub_const 1).const_mul k,
    (le_abs_self _).trans (bound s hs)⟩

def leakage (t : ℝ) := (exp t - 1)^3/3 + (exp t - 1)^4/4

private theorem leakage_d (s : ℝ) : HasDerivAt leakage (exp s ^ 2 * (exp s - 1)^2) s := by
  have h := (hasDerivAt_exp s).sub_const 1
  refine (((h.fun_pow 3).div_const 3).add ((h.fun_pow 4).div_const 4)).congr_deriv ?_
  norm_num
  ring

theorem envelope (p : LadderPath c T k) (ht : t ∈ Icc 0 T) :
    p.E t ≤ exp (-t)^2 * (1 + 4 * k^2 * leakage t) := by
  have cap : exp t ^ 2 * p.E t ≤ 1 + 4 * k^2 * leakage t := by
    apply compare (f := fun s => exp s ^ 2 * p.E s) (g := fun s => 1 + 4*k^2 * leakage s)
      ht (by norm_num [leakage, p.initial.2.2.2.1])
    intro s hs
    obtain ⟨e, he, b⟩ := p.de s hs
    refine ⟨_, _, ((hasDerivAt_exp s).fun_pow 2).mul he,
      ((leakage_d s).const_mul (4*k^2)).const_add 1, ?_⟩
    have a := pow_le_pow_left₀ (abs_nonneg _) (p.slow hs) 2
    rw [sq_abs] at a
    norm_num
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (exp s)),
      mul_le_mul_of_nonneg_left b (sq_nonneg (exp s)), sq_nonneg (exp s * p.z s)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left cap (sq_nonneg (exp (-t))))
  linarith only [congrArg (fun z => p.E t * z^2) (cancel t)]

private theorem spent (p : LadderPath c T k) (ht : t ∈ Icc 0 T) :
    p.W t ≤ 6*k*(t - 1 + exp (-t)) := by
  apply compare (g := fun s => 6*k*(s - 1 + exp (-s))) ht (by simp [p.initial.2.2.2.2])
  intro s hs
  obtain ⟨w, hw, h⟩ := p.dw s hs
  refine ⟨_, _, hw, (((hasDerivAt_id' s).sub_const 1).add (decay s)).const_mul (6*k), ?_⟩
  linarith only [h, mul_le_mul_of_nonneg_left (p.slow hs) (show 0 ≤ 6*exp (-s) by positivity),
    congrArg (fun z => 6*k*z) (cancel s)]

private theorem remaining (p : LadderPath c T k) (hu : u ∈ Icc 0 T) :
    c.forced ≤ p.W u + 6 * exp (-u) * √(p.E u / 2) := by
  have cap (s : ℝ) (hs : s ∈ Icc u T) : |p.y s| ≤ √(p.E u / 2) := by
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    linarith only [p.energy_le hu.1 hs.1 hs.2, p.low_le ⟨hu.1.trans hs.1, hs.2⟩]
  refine p.forced.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cap T (right_mem_Icc.mpr hu.2)) (by positivity))).trans ?_)
  apply dec (f := fun s => p.W s + 6 * exp (-s) * √(p.E u / 2)) hu.2
  intro s hs
  obtain ⟨w, hw, h⟩ := p.dw s ⟨hu.1.trans hs.1, hs.2⟩
  refine ⟨_, hw.add (((decay s).const_mul 6).mul_const _), ?_⟩
  linarith only [h, mul_le_mul_of_nonneg_left (cap s hs) (show 0 ≤ 6*exp (-s) by positivity)]

theorem k_le (p : LadderPath c T k) (peak : LinearPeak T) : k ≤ 0.523*c.roll := by
  rw [p.coupling]
  exact mul_le_mul_of_nonneg_right (by linarith only [peak.coordinate.2]) c.nonneg

private theorem leak {x : ℝ} (ht : 0 ≤ t) (hu : exp t - 1 ≤ x) :
    leakage t ≤ x^3/3 + x^4/4 := by
  have h := sub_nonneg.mpr (one_le_exp_iff.mpr ht)
  unfold leakage
  linarith only [pow_le_pow_left₀ h hu 3, pow_le_pow_left₀ h hu 4]

theorem passive_le (p : LadderPath c T k) (peak : LinearPeak T) :
    ‖c.passive‖^2 ≤ 0.768 * (0.0975 + 0.023*c.roll^2) := by
  have ha : exp (-T)^2 ≤ 0.523^2 :=
    pow_le_pow_left₀ (exp_pos _).le (by linarith only [peak.coordinate.2]) 2
  have h : exp T - 1 ≤ 0.913 := by
    apply le_of_mul_le_mul_right _ (exp_pos (-T))
    linarith only [cancel T, peak.coordinate.1]
  have l : leakage T ≤ 0.428 := (leak peak.mem.1 h).trans (by norm_num)
  have aux : 1 + 4*k^2*leakage T ≤ 1 + 4*(0.523*c.roll)^2*0.428 := by
    linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg k),
      pow_le_pow_left₀ p.nonneg (p.k_le peak) 2]
  have e := (p.envelope (right_mem_Icc.mpr peak.mem.1)).trans
    ((mul_le_mul_of_nonneg_left aux (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ha (by positivity)))
  refine p.passive.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add e ha) (sq_nonneg (exp (-T))),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ 0.523^2 * (1 + 4*(0.523*c.roll)^2*0.428) +
      0.523^2 by positivity), sq_nonneg c.roll]

private theorem short : exp (-0.3) ≤ 0.741 ∧ exp 0.3 - 1 ≤ 0.35 := by
  have a := (abs_le.mp (exp_bound (x := -0.3) (n := 6) (by norm_num) (by decide))).2
  have b := (abs_le.mp (exp_bound (x := 0.3) (n := 6) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at a b
  constructor <;> linarith only [a,b]

/-- Once the roll is large, waiting until reverse time 0.3 is sufficient.
This comparison has no upper limit on the roll or on drift. -/
theorem large (p : LadderPath c T k) (peak : LinearPeak T) (big : 2.65 ≤ c.roll) :
    c.Reduced 1.665 0.192 := by
  have ht : (0.3 : ℝ) ∈ Icc 0 T := ⟨by norm_num, by linarith only [peak.time.1]⟩
  have e : p.E 0.3 ≤ 0.55 + 0.011*c.roll^2 := by
    have l := leak ht.1 short.2
    have aux : 1 + 4*k^2*leakage 0.3 ≤ 1 + 0.02*c.roll^2 := by
      linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg k),
        pow_le_pow_left₀ p.nonneg (p.k_le peak) 2, sq_nonneg c.roll]
    refine (p.envelope ht).trans ((mul_le_mul_of_nonneg_left aux (sq_nonneg _)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le short.1 2)
      (show 0 ≤ 1 + 0.02*c.roll^2 by positivity), sq_nonneg c.roll]
  have f : c.forced ≤ 0.129*c.roll + 2*p.E 0.3 + 1.236 := by
    have nn : 0 ≤ p.E 0.3/2 := by linarith only [p.low_le ht, sq_nonneg (p.y 0.3)]
    linarith only [p.remaining ht, p.spent ht, mul_le_mul_of_nonneg_right short.1 p.nonneg,
      p.k_le peak, c.nonneg, mul_le_mul_of_nonneg_right short.1 (sqrt_nonneg (p.E 0.3/2)),
      sq_sqrt nn, sq_nonneg (2*√(p.E 0.3/2) - 1.1115)]
  have a : exp (-T)^2 ≤ 0.274 :=
    (pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 2).trans (by norm_num)
  have h := add_le_add ((p.energy_le ht.1 ht.2 le_rfl).trans e) a
  unfold Response.Reduced
  linarith only [p.passive, f, e, c.budget, big, sq_nonneg (c.roll - 2.65),
    mul_le_mul_of_nonneg_left h (sq_nonneg (exp (-T))),
    mul_le_mul_of_nonneg_right a (show 0 ≤ 0.55 + 0.011*c.roll^2 + 0.274 by positivity)]

end
end Navier.Shear.Nonlinear.Column.LadderPath

/-- info: 'Navier.Shear.Nonlinear.Column.LadderPath.large' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LadderPath.large
