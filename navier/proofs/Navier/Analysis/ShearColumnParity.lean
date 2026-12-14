import Navier.Analysis.ShearColumnRollLocality

/-!
#. Both sides of the passive price on the infinite roll ladder

The lower estimate retains the initially excited row and optionally the
center. It holds for every phase, including a translating detector.
The upper estimate keeps the exact intercept at zero roll, which matters
for deciding the sign of arbitrarily small mixed perturbations.
-/

namespace Navier.Shear.Nonlinear.Column.RollLadder

open Real Set LadderPath

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H} {T k t : ℝ}

def price (c : Response H) := c.forced + ‖c.passive‖^2 / 0.768 - 0.192 * c.spend

def baseline (T : ℝ) := exp (-T)^4 / 0.768

private theorem second (p : RollLadder c T k) (ht : t ∈ Icc 0 T) :
    -(2*k*(exp t - 1)) ≤ p.q 2 t := by
  have hk := (p.path (ht.1.trans ht.2)).nonneg
  apply le_of_mul_le_mul_left _ (show 0 < exp (4*t) by positivity)
  apply compare (f := fun s => exp (4*s) * -(2*k*(exp s - 1)))
    (g := fun s => exp (4*s) * p.q 2 s) ht (by norm_num [p.seed])
  intro s hs
  have e := ((hasDerivAt_id' s).const_mul 4).exp
  refine ⟨_, _, e.mul (((hasDerivAt_exp s).sub_const 1).const_mul (2*k)).neg,
    e.mul (p.row 2 s hs), ?_⟩
  norm_num
  have src : -2 ≤ p.q 3 s - p.q 1 s := by
    linarith only [(abs_le.mp (p.bounded hs 1)).2, (abs_le.mp (p.bounded hs 3)).1]
  have := sub_nonneg.mpr (one_le_exp_iff.mpr hs.1)
  linarith only [mul_le_mul_of_nonneg_left src (show 0 ≤ exp (4*s)*k*exp s by positivity),
    show 0 ≤ exp (4*s)*k*(exp s - 1) by positivity]

/-- The center and the opposite sideband can only drain the seeded
row at quadratic order, uniformly even at vanishing roll. -/
theorem seed_lower (p : RollLadder c T k) (ht : t ∈ Icc 0 T) :
    exp (-t) - 1.5*k^2*(exp t - 1)^2 ≤ p.q 1 t := by
  let l := p.path (ht.1.trans ht.2)
  have hk := l.nonneg
  apply le_of_mul_le_mul_left _ (exp_pos t)
  apply compare (f := fun s => exp s * (exp (-s) - 1.5*k^2*(exp s - 1)^2))
    (g := fun s => exp s * p.q 1 s) ht (by norm_num [p.seed])
  intro s hs
  have e := hasDerivAt_exp s
  refine ⟨_, _, e.mul ((decay s).sub (((e.sub_const 1).fun_pow 2).const_mul (1.5*k^2))),
    e.mul (p.row 1 s hs), ?_⟩
  norm_num
  have center : p.q 0 s ≤ k * (exp s - 1) := (le_abs_self _).trans (l.slow hs)
  have src : -(3*k*(exp s - 1)) ≤ p.q 2 s - p.q 0 s := by
    linarith only [center, p.second hs]
  linarith only [mul_le_mul_of_nonneg_left src (show 0 ≤ exp s ^ 2*k by positivity),
    show 0 ≤ exp s*k^2*(exp s - 1)^2 by positivity]

private theorem pair_lower (p : RollLadder c T k) :
    exp (-T)^2 * (p.q 0 T ^ 2 + p.q 1 T ^ 2) ≤ ‖c.passive‖^2 := by
  let b := p.fold 1 (by simp) (fun s => 2 * p.q 0 s) (by intro; ring)
  let d := p.fold (-1) (by simp) (fun _ => 0) (by intro; ring)
  have m : Summable (fun n : ℕ => p.q (n+1) T ^ 2 + p.q (-(n+1)) T ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((b.finite T).add (d.finite T))
    intro n
    change _ ≤ (foldRoll p.q 1 n T)^2 + (foldRoll p.q (-1) n T)^2
    have sign : ((-1:ℝ)^(n+1))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    unfold foldRoll
    linarith only [congrArg (fun z => z * p.q (-(n+1)) T ^ 2) sign,
      sq_nonneg (p.q (n+1) T), sq_nonneg (p.q (-(n+1)) T)]
  rw [p.passive]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg _)
  refine le_trans ?_ (m.le_tsum 0 (fun _ _ => by positivity))
  simpa using (le_add_of_nonneg_right (a := p.q 1 T ^ 2) (sq_nonneg (p.q (-1) T)))

private theorem peak_exp (peak : LinearPeak T) : exp T - 1 ≤ 0.913 := by
  apply le_of_mul_le_mul_right _ (exp_pos (-T))
  linarith only [cancel T, peak.coordinate.1]

/-- A two-sided bound about the *exact* unperturbed scalar optimum. -/
theorem passive_interval (p : RollLadder c T k) (peak : LinearPeak T) :
    baseline T + 0.35 * p.q 0 T ^ 2 - 0.128 * c.roll^2 ≤ ‖c.passive‖^2 / 0.768 ∧
      ‖c.passive‖^2 / 0.768 ≤ baseline T + 0.023 * c.roll^2 := by
  let l := p.path peak.mem.1
  have a : exp (-T) ≤ 0.523 := by linarith only [peak.coordinate.2]
  have k2 := pow_le_pow_left₀ l.nonneg (l.k_le peak) 2
  have h := sub_nonneg.mpr (one_le_exp_iff.mpr peak.mem.1)
  have h2 := pow_le_pow_left₀ h (peak_exp peak) 2
  have lo : exp (-T) - 0.343*c.roll^2 ≤ p.q 1 T := by
    linarith only [p.seed_lower (right_mem_Icc.mpr peak.mem.1),
      mul_le_mul k2 h2 (sq_nonneg _) (sq_nonneg _), sq_nonneg c.roll]
  unfold baseline
  rw [show (0.768 : ℝ) = 96/125 by norm_num]
  simp only [div_div_eq_mul_div]
  constructor
  · have f : 0.768*0.35 ≤ exp (-T)^2 := by
      linarith only [pow_le_pow_left₀ (by norm_num) peak.coordinate.1.le 2]
    linarith only [p.pair_lower, mul_le_mul_of_nonneg_right f (sq_nonneg (p.q 0 T)),
      mul_le_mul_of_nonneg_left lo (show 0 ≤ exp (-T)^3 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le a 3) (sq_nonneg c.roll),
      sq_nonneg (exp (-T) * (exp (-T) - p.q 1 T)), sq_nonneg c.roll]
  have leak : leakage T ≤ 0.428 := by
    unfold leakage
    linarith only [pow_le_pow_left₀ h (peak_exp peak) 3, pow_le_pow_left₀ h (peak_exp peak) 4]
  have kl : k^2 * leakage T ≤ (0.523*c.roll)^2 * 0.428 := by
    linarith only [mul_le_mul_of_nonneg_left leak (sq_nonneg k), k2]
  linarith only [l.passive, mul_le_mul_of_nonneg_left (l.envelope (right_mem_Icc.mpr peak.mem.1))
    (sq_nonneg (exp (-T))), mul_le_mul_of_nonneg_left kl (show 0 ≤ exp (-T)^4 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le a 4) (sq_nonneg c.roll),
    sq_nonneg c.roll]

end
end Navier.Shear.Nonlinear.Column.RollLadder

/-- info: 'Navier.Shear.Nonlinear.Column.RollLadder.passive_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.RollLadder.passive_interval
