import Navier.Analysis.ShearNonlinearTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Testing the vertical background against a fixed detector

Use forward time s and a mean-free velocity of launch norm R. For fixed
x, m(s,x) pairs the reverse detector with 2 sin(z+x). The maintained
source and the initial background both have coefficient six in this
normalization. The horizontal detector frequency makes m(T,x) zero.
The derivative in s is m plus the pairing against 2 cos(z+x) B_z.
The two heat contractions give an absolute drive bound
2 R exp(−s) exp(s−T) = 2 R exp(−T).

The inputs are these scalar tests, including continuity up to the two
endpoints. No derivative with respect to the velocity launch is needed.
-/

namespace Navier.Shear.Nonlinear.Column.Reduction

open Real Set MeasureTheory

set_option autoImplicit false
noncomputable section

/-- The phase derivative n pairs the same detector with 2 cos(z+x). -/
structure Trace (T R : ℝ) where
  m : ℝ → ℝ → ℝ
  n : ℝ → ℝ → ℝ
  cont : ∀ f : ℝ → ℝ, Continuous f → ContinuousOn (fun s => m s (f s)) (Icc 0 T)
  contN : ∀ f : ℝ → ℝ, Continuous f → ContinuousOn (fun s => n s (f s)) (Icc 0 T)
  phase : ∀ s ∈ Icc 0 T, ∀ x, HasDerivAt (m s) (n s x) x
  phaseN : ∀ s ∈ Icc 0 T, ∀ x, HasDerivAt (n s) (-m s x) x
  terminal : ∀ x, m T x = 0
  heat : ∀ s ∈ Icc 0 T, ∀ x, |m s x| ≤ exp (s-T)
  row : ∀ s ∈ Ioo 0 T, ∀ x, ∃ u : ℝ, |u| ≤ 2*R*exp (-T) ∧
    HasDerivAt (fun t => m t x) (m s x + u) s

variable {T R s D : ℝ} {p : Trace T R}

private theorem endpoint {f : ℝ → ℝ} (c : ContinuousOn f (Icc 0 T))
    (e : f T = 0) (h : ∀ t ∈ Ioo 0 T, ∃ u : ℝ, -D ≤ u ∧ HasDerivAt f (f t + u) t)
    (hs : s ∈ Icc 0 T) : f s ≤ D*(1-exp (s-T)) := by
  let g := fun t => exp (-t)*(f t - D)
  have mono : MonotoneOn g (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((show Continuous (fun t : ℝ => exp (-t)) by fun_prop).continuousOn.mul
        (c.sub continuousOn_const))
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨u,_,du⟩ := h t ht
      exact (((hasDerivAt_id' t).neg.exp).mul (du.sub_const D)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨u,b,du⟩ := h t ht
    erw [(((hasDerivAt_id' t).neg.exp).mul (du.sub_const D)).deriv]
    simp only [Pi.neg_apply]
    linarith only [mul_nonneg (exp_pos (-t)).le (show 0 ≤ u+D by linarith only [b])]
  have a := mul_le_mul_of_nonneg_left (mono hs ⟨hs.1.trans hs.2,le_rfl⟩ hs.2) (exp_pos s).le
  dsimp [g] at a
  rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, e] at a
  rw [sub_eq_add_neg s T]
  linarith only [a]

/-- The late-time bound uses the zero moment at readout. -/
theorem Trace.bound (p : Trace T R) (cap : 2*R*exp (-T) ≤ D)
    (hs : s ∈ Icc 0 T) (x : ℝ) : |p.m s x| ≤ D*(1-exp (s-T)) := by
  have c := p.cont (fun _ => x) continuous_const
  rw [abs_le, neg_le]
  constructor
  · refine endpoint c.neg (by simp [p.terminal]) ?_ hs
    intro t ht
    obtain ⟨u,b,d⟩ := p.row t ht x
    refine ⟨-u, by linarith only [cap, (abs_le.mp b).2], d.neg.congr_deriv ?_⟩
    simp [add_comm]
  refine endpoint c (p.terminal x) ?_ hs
  intro t ht
  obtain ⟨u,b,d⟩ := p.row t ht x
  exact ⟨u, by linarith only [cap, (abs_le.mp b).1], d⟩

private theorem split_exp (peak : LinearPeak T) : exp (0.466-T) ≤ 0.83337 := by
  apply (exp_le_exp.mpr (show 0.466-T ≤ -0.18229 by linarith only [peak.time.1])).trans
  have b := (abs_le.mp (exp_bound (x := -0.18229) (by norm_num) (n := 7) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at b
  linarith only [b]

private theorem split {f a b : ℝ → ℝ} (peak : LinearPeak T)
    (c : ContinuousOn f (Icc 0 T)) (ca : Continuous a) (cb : Continuous b)
    (early : ∀ s ∈ Icc 0 0.466, f s ≤ a s)
    (late : ∀ s ∈ Icc 0.466 T, f s ≤ b s) :
    (∫ s in (0:ℝ)..T, f s) ≤ (∫ s in (0:ℝ)..0.466, a s) + ∫ s in (0.466:ℝ)..T, b s := by
  have hl : (0:ℝ) ≤ 0.466 := by norm_num
  have hr : 0.466 ≤ T := by linarith only [peak.time.1]
  have i : IntervalIntegrable f volume 0 0.466 := (c.mono (Icc_subset_Icc_right hr)).intervalIntegrable_of_Icc hl
  have j : IntervalIntegrable f volume 0.466 T := (c.mono (Icc_subset_Icc_left hl)).intervalIntegrable_of_Icc hr
  rw [← intervalIntegral.integral_add_adjacent_intervals i j]
  exact add_le_add (intervalIntegral.integral_mono_on hl i (ca.intervalIntegrable _ _) early)
    (intervalIntegral.integral_mono_on hr j (cb.intervalIntegrable _ _) late)

/-- The forced reading for any continuous source phase. -/
def forced (p : Trace T R) (x : ℝ → ℝ) :=
  6 * (p.m 0 (x 0) + ∫ s in (0:ℝ)..T, p.m s (x s))

private theorem heat_integral (a b T : ℝ) :
    (∫ s in a..b, exp (s-T)) = exp (b-T) - exp (a-T) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => exp (t-T))
    (fun s _ => ?_) ((show Continuous (fun t => exp (t-T)) by fun_prop).intervalIntegrable _ _)
  simpa using ((hasDerivAt_id' s).sub_const T).exp

theorem Trace.forced_le (p : Trace T R) (peak : LinearPeak T)
    {x : ℝ → ℝ} (c : Continuous x) : forced p x ≤ 6 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) peak.mem.1
    ((p.cont x c).intervalIntegrable_of_Icc peak.mem.1)
    ((show Continuous (fun s => exp (s-T)) by fun_prop).intervalIntegrable _ _)
    (fun s h => (le_abs_self _).trans (p.heat s h (x s)))
  rw [heat_integral, sub_self, exp_zero] at h
  unfold forced
  linarith only [h, (abs_le.mp (p.heat 0 ⟨le_rfl,peak.mem.1⟩ (x 0))).2]

private theorem screen (p : Trace T R) (peak : LinearPeak T)
    {x : ℝ → ℝ} (c : Continuous x) (bound : R ≤ 5) : forced p x ≤ 5.5 := by
  have cap : 2*R*exp (-T) ≤ 5.23 := by
    linarith only [mul_le_mul_of_nonneg_right bound (exp_pos (-T)).le,peak.coordinate.2]
  have h := split (a := fun s => exp (s-T)) (b := fun s => 5.23*(1-exp (s-T)))
    peak (p.cont x c) (by fun_prop) (by fun_prop)
    (fun s hs => (le_abs_self _).trans (p.heat s ⟨hs.1,by linarith only [hs.2,peak.time.1]⟩ (x s)))
    (fun s hs => (le_abs_self _).trans (p.bound cap ⟨by linarith only [hs.1],hs.2⟩ (x s)))
  rw [heat_integral,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    intervalIntegrable_const ((show Continuous (fun s => exp (s-T)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,heat_integral,sub_self,exp_zero] at h
  unfold forced
  linarith only [h, (abs_le.mp (p.heat 0 ⟨le_rfl,peak.mem.1⟩ (x 0))).2,
    split_exp peak,peak.time.2]

/-- A launch outside this radius cannot compete, even if both drifts are free.
The passive prize is bounded using the terminal detector of norm one. -/
theorem Trace.competitive (p : Trace T R) (peak : LinearPeak T)
    {x : ℝ → ℝ} (c : Continuous x)
    (win : 1.677 ≤ forced p x + exp (-T)^2/0.768 - 0.192*R^2) : R < 4.68 := by
  norm_num only [div_eq_mul_inv] at win
  have h := pow_le_pow_left₀ (exp_pos (-T)).le peak.coordinate.2.le 2
  have bound : R ≤ 5 := by linarith only [sq_nonneg (R-5),h,win,p.forced_le peak c]
  linarith only [sq_nonneg (R-4.68),h,win,screen p peak c bound]

/-- The elementary bound shared by all phases. -/
def envelope (T D s : ℝ) := min (exp (s-T)) (D*(1-exp (s-T)))

theorem Trace.envelope (p : Trace T R) (cap : 2*R*exp (-T) ≤ D)
    (hs : s ∈ Icc 0 T) (x : ℝ) : |p.m s x| ≤ Reduction.envelope T D s :=
  le_min (p.heat s hs x) (p.bound cap hs x)

/-- The choice 0.13 is a translation of the launch pattern per unit
vertical drift. Include the atom at zero as well as the continuous source. -/
def weight (T D s : ℝ) := (s-0.13)^2 * envelope T D s

def moment (T D : ℝ) := 6 * (weight T D 0 + ∫ s in (0:ℝ)..T, weight T D s)

theorem weight_cont (T D : ℝ) : Continuous (weight T D) := by
  unfold weight envelope
  fun_prop

private def factor (s : ℝ) := (s-0.13)^2-2*(s-0.13)+2

private theorem weighted_heat (a b T : ℝ) :
    (∫ s in a..b, (s-0.13)^2 * exp (s-T)) =
    factor b * exp (b-T) - factor a * exp (a-T) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => factor t * exp (t-T)) (fun s _ => ?_)
    ((show Continuous (fun t => (t-0.13)^2 * exp (t-T)) by fun_prop).intervalIntegrable _ _)
  have d := (hasDerivAt_id' s).sub_const 0.13
  refine ((((d.pow 2).sub (d.const_mul 2)).add_const 2).mul
    ((hasDerivAt_id' s).sub_const T).exp).congr_deriv ?_
  norm_num
  ring

private theorem weighted_late (a b T D : ℝ) :
    (∫ s in a..b, (s-0.13)^2 * (D*(1-exp (s-T)))) =
    D * (((b-0.13)^3 - (a-0.13)^3)/3 - (factor b * exp (b-T) - factor a * exp (a-T))) := by
  have e : (∫ s in a..b, (s-0.13)^2) = ((b-0.13)^3 - (a-0.13)^3)/3 := by
    rw [sub_div]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (t-0.13)^3/3)
      (fun s _ => ?_) ((show Continuous (fun t : ℝ => (t-0.13)^2) by fun_prop).intervalIntegrable _ _)
    refine ((((hasDerivAt_id' s).sub_const 0.13).pow 3).div_const 3).congr_deriv ?_
    norm_num
  simp_rw [show ∀ s : ℝ, (s-0.13)^2 * (D*(1-exp (s-T))) =
    D*((s-0.13)^2 - (s-0.13)^2*exp (s-T)) by intro s; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((show Continuous (fun s : ℝ => (s-0.13)^2) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun s => (s-0.13)^2*exp (s-T)) by fun_prop).intervalIntegrable _ _),
    e,weighted_heat]

private theorem total (peak : LinearPeak T) (pos : 0 ≤ D) :
    moment T D ≤ 0.114 + 0.0152*D := by
  have h := split (a := fun s => (s-0.13)^2*exp (s-T))
    (b := fun s => (s-0.13)^2*(D*(1-exp (s-T)))) peak (weight_cont T D).continuousOn
    (by fun_prop) (by fun_prop)
    (fun s _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
    (fun s _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
  rw [weighted_heat,weighted_late,sub_self,exp_zero,zero_sub] at h
  have atom : weight T D 0 ≤ (0-0.13)^2 * exp (-T) := by
    unfold weight envelope
    rw [zero_sub T]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
  have a : (T-0.13)^3 ≤ (0.6483-0.13:ℝ)^3 :=
    pow_le_pow_left₀ (by linarith only [peak.time.1]) (by linarith only [peak.time.2]) 3
  have b : factor 0.6483 ≤ factor T := by
    unfold factor
    linarith only [sq_nonneg (T-0.6483),peak.time.2]
  unfold moment
  unfold factor at h b
  linarith only [h,atom,peak.coordinate.1, split_exp peak, mul_le_mul_of_nonneg_left
    (split_exp peak) pos,mul_le_mul_of_nonneg_left a pos,mul_le_mul_of_nonneg_left b pos,pos]

theorem global_moment (peak : LinearPeak T) : moment T 4.9 ≤ 0.189 := by
  linarith only [total peak (by norm_num : (0:ℝ) ≤ 4.9)]

theorem core_moment (peak : LinearPeak T) : moment T 4 ≤ 0.1748 := by
  linarith only [total peak (by norm_num : (0:ℝ) ≤ 4)]

theorem local_moment (peak : LinearPeak T) : moment T 2.1 ≤ 0.146 := by
  linarith only [total peak (by norm_num : (0:ℝ) ≤ 2.1)]

end
end Navier.Shear.Nonlinear.Column.Reduction

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.Trace.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.Trace.bound

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.Trace.forced_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.Trace.forced_le

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.Trace.competitive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.Trace.competitive

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.Trace.envelope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.Trace.envelope

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.weight_cont' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.weight_cont

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.global_moment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.global_moment

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.local_moment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.local_moment

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.core_moment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.core_moment
