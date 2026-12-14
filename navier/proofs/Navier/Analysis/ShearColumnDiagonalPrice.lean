import Navier.Analysis.ShearColumnImbalance

/-! # Affine prices retaining the initially empty diagonal -/

namespace Navier.Shear.Nonlinear.Column.DiagonalPath

open Real Set PassivePath

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H}
  {T x u U z m d A B β y : ℝ}

private theorem cost_le (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ≤ U)
    (hz : exp (-u) ≤ z) (hz' : z ≤ 1) :
    cost x u ≤ U - 2*x*(1-z) + x^2/2*(1-z^2) := by
  have h : x * (exp (-u) + z) ≤ 4 :=
    (mul_le_of_le_one_left (by linarith [exp_pos (-u)]) hx.2).trans (by linarith)
  unfold cost
  linarith only [hu, mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hz)) (sub_nonneg.mpr h)]

/-- Support the reciprocal by its tangent at the chosen roll energy y. -/
private theorem rebate (hu : 1/3 ≤ u) (b : ℝ) (hy : 0 ≤ y) :
    0.85 * (3.15 + 1.03*y - 0.515*b^2) / (3*(3.15 + 0.515*y)^2) ≤ loss b u := by
  have pos : 0 < slope b := by unfold slope; positivity
  have hit : 1 - slope b*u ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left hu pos.le,
      show 3 ≤ slope b by unfold slope; linarith [sq_nonneg b]]
  rw [loss, max_eq_right hit]
  norm_num
  field_simp
  unfold slope
  linarith only [sq_nonneg (b^2-y)]

private theorem price (p : DiagonalPath c T) (peak : LinearPeak T)
    (hu : u ∈ Icc (1/3 : ℝ) T) (hx : x ∈ Icc (0 : ℝ) 1) (cut : x = 1 ∨ u = T)
    (time : u ≤ U) (decay : exp (-u) ≤ z) (hz : z ≤ 1)
    (hd : 0 ≤ d) (hm : d < m) (hy : 0 ≤ y) (hb : 0 ≤ β)
    (valid : 0 ≤ U - 2*x*(1-z) + x^2/2*(1-z^2))
    (cover : 0.522937^2 ≤ 4*β*d)
    (intercept : m + 9*(x*z)^2/(m-d) -
      m*0.85*(3.15 + 1.03*y)/(3*(3.15 + 0.515*y)^2) ≤ A)
    (roll : 4.5*2.35*0.522937^2/m * (U - 2*x*(1-z) + x^2/2*(1-z^2)) +
      m*0.85*0.515/(3*(3.15 + 0.515*y)^2) ≤ B) :
    ‖c.passive‖^2 ≤ 4*β*(A+B*c.roll^2-c.forced) := by
  have hm' := hd.trans_lt hm
  have charge := p.joint_with_loss (p.transfer peak) ⟨by linarith [hu.1], hu.2⟩ hx cut hd hm
  have pos := (sq_nonneg _).trans (p.projection T (right_mem_Icc.mpr peak.mem.1))
  have clock := pow_le_pow_left₀ (exp_pos (-T)).le
    (show exp (-T) ≤ 0.522937 by linarith [peak.coordinate.2]) 2
  rw [p.passive]
  refine (mul_le_mul_of_nonneg_right (clock.trans cover) pos).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have timeCost := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hx.1 (exp_pos _).le)
      (mul_le_mul_of_nonneg_left decay hx.1) 2) (show (0:ℝ) ≤ 9 by norm_num))
    (sub_nonneg.mpr hm.le)
  have step := mul_le_mul_of_nonneg_left (cost_le hx time decay hz)
    (show 0 ≤ 18 * (exp (-T) * (√2.35 / 2 * c.roll))^2 / m by positivity)
  have clockCost := mul_le_mul_of_nonneg_right clock
    (show 0 ≤ 4.5*2.35/m * c.roll^2 * (U - 2*x*(1-z) + x^2/2*(1-z^2)) from
      mul_nonneg (by positivity) valid)
  have saved := mul_le_mul_of_nonneg_left (rebate hu.1 c.roll hy) hm'.le
  have budget := mul_le_mul_of_nonneg_right roll (sq_nonneg c.roll)
  simp only [mul_pow, sq_sqrt (show (0 : ℝ) ≤ 2.35 by norm_num), div_eq_mul_inv]
    at charge step clockCost intercept timeCost saved budget
  linarith only [charge, timeCost, step, clockCost, intercept, saved, budget]

private theorem early_decay : exp (-0.535) ≤ 0.585670 := by
  have h := (abs_le.mp (exp_bound (x := -0.535) (n := 9) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private theorem early (p : DiagonalPath c T) (peak : LinearPeak T) :
    ‖c.passive‖^2 ≤ 4*0.192*(3.804 + 0.04493*c.roll^2 - c.forced) := by
  apply p.price peak (u := 0.535) (U := 0.535) (x := 1) (m := 2.42) (y := 14)
    (d := 0.35608) ⟨by norm_num, by linarith [peak.time.1]⟩
    ⟨zero_le_one, le_rfl⟩ (Or.inl rfl) le_rfl early_decay <;> norm_num

private theorem full (p : DiagonalPath c T) (peak : LinearPeak T) :
    ‖c.passive‖^2 ≤ 4*0.192*(1 + 1.49*c.roll^2 - c.forced) := by
  apply p.price peak (u := T) (U := 0.648295) (z := 0.522937) (x := 0.165)
    (m := 0.98) (y := 0.5) (d := 0.35608) (right_mem_Icc.mpr (by linarith [peak.time.1]))
    (by constructor <;> norm_num) (Or.inr rfl) (by linarith [peak.time.2])
    (by linarith [peak.coordinate.2]) <;> norm_num

variable [InnerProductSpace ℝ H]

theorem core_iff (p : DiagonalPath c T) (peak : LinearPeak T) :
    c.Supports 1.68 0.192 ↔
      (0.723 < c.roll → c.spend < 14.45 → c.Reduced 1.68 0.192) := by
  rw [c.supports_iff (by norm_num)]
  refine ⟨fun h _ _ => h, fun core => ?_⟩
  by_cases big : 14.45 ≤ c.spend
  · unfold Response.Reduced
    linarith only [p.early peak, c.budget, big]
  rcases lt_or_ge 0.723 c.roll with high | small
  · exact core high (lt_of_not_ge big)
  unfold Response.Reduced
  linarith only [p.full peak, c.budget, pow_le_pow_left₀ c.nonneg small 2]

theorem global_line (p : DiagonalPath c T) (peak : LinearPeak T) :
    c.Supports 2.531 0.24175 := by
  rw [c.supports_iff (by norm_num)]
  unfold Response.Reduced
  have h := p.price peak (u := T) (U := 0.648295) (z := 0.522937) (x := 0.723)
    (m := 1.857) (y := 3.65) (d := 0.2828) (A := 2.531) (B := 0.24175) (β := 0.24175)
    (right_mem_Icc.mpr (by linarith [peak.time.1])) (by constructor <;> norm_num)
    (Or.inr rfl) (by linarith [peak.time.2]) (by linarith [peak.coordinate.2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, c.budget]

/-- At the proposed slope, an unrestricted column costs at most 1.093
more in intercept than a pure roll. -/
theorem target_slope (p : DiagonalPath c T) (peak : LinearPeak T) :
    c.Supports 2.758 0.192 := by
  rw [c.supports_iff (by norm_num)]
  unfold Response.Reduced
  have h := p.price peak (u := T) (U := 0.648295) (z := 0.522937) (x := 0.7812)
    (m := 1.983) (y := 4.2) (d := 0.35608) (A := 2.758) (B := 0.192) (β := 0.192)
    (right_mem_Icc.mpr (by linarith [peak.time.1])) (by constructor <;> norm_num)
    (Or.inr rfl) (by linarith [peak.time.2]) (by linarith [peak.coordinate.2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, c.budget]

open Finset in
theorem four {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (peak : LinearPeak T) (C : ι → Response H) (launch : ι → H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (budget : ∑ i ∈ s, w i * (C i).energy (launch i) ≤ 4)
    (paths : ∀ i ∈ s, DiagonalPath (C i) T) :
    ∑ i ∈ s, w i * (C i).amplitude (launch i) ≤ 3.498 := by
  refine (mixture_le C launch (β := 0.24175) (by norm_num) hw mass budget
    (fun i hi => (paths i hi).global_line peak)).trans ?_
  norm_num

end
end Navier.Shear.Nonlinear.Column.DiagonalPath

/-- info: 'Navier.Shear.Nonlinear.Column.DiagonalPath.core_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.DiagonalPath.core_iff

/-- info: 'Navier.Shear.Nonlinear.Column.DiagonalPath.global_line' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.DiagonalPath.global_line

/-- info: 'Navier.Shear.Nonlinear.Column.DiagonalPath.four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.DiagonalPath.four

/-- info: 'Navier.Shear.Nonlinear.Column.DiagonalPath.target_slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.DiagonalPath.target_slope
