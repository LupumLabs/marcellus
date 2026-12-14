import Mhd.Kyp.Hall.Locality.Stencil
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A strict stencil at 79 percent of the full radius

The condition on the integer degree rounds the requested fraction up
to the next even radius. The rate is a constant times the inverse
squared gap, hence quadratic in the half-length.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Mhd.HallCycle

namespace Stencil

private theorem double {x b : ℝ} (h : 1 ≤ b ∧ b ≤ cosh x) :
    1 ≤ 2*b^2-1 ∧ 2*b^2-1 ≤ cosh (2*x) := by
  rw [cosh_two_mul]
  have hb : 0 ≤ b := by linarith [h.1]
  constructor
  · linarith only [pow_le_pow_left₀ zero_le_one h.1 2]
  · linarith only [pow_le_pow_left₀ hb h.2 2,cosh_sq_sub_sinh_sq x]

/-- Six doublings from the tangent bound on the hyperbolic sine. -/
theorem cosh_lower : 301/50 ≤ cosh (79/100*π) := by
  let x : ℝ := 2.4815/128
  have hx : 0 ≤ x := by unfold x; norm_num
  have h₀ : 1 ≤ 1+2*x^2 ∧ 1+2*x^2 ≤ cosh (2*x) := by
    rw [cosh_two_mul]
    constructor
    · nlinarith
    · linarith only [pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) 2,cosh_sq_sub_sinh_sq x]
  have h := (double (double (double (double (double (double h₀)))))).2
  apply le_trans _ (le_trans h (cosh_strictMonoOn.monotoneOn (by rw [Set.mem_Ici]; positivity)
    (by rw [Set.mem_Ici]; positivity) (by unfold x; linarith only [pi_gt_d4])))
  unfold x
  norm_num

end Stencil

variable {m d : ℕ} [NeZero (2*m)] {l : ℝ}

/-- Any even radius of at least 79% of the half-length is feasible
at the displayed common rate, with the open live storage window. -/
theorem stencil_79 (hm : 3 ≤ m) (hd : 79*m ≤ 200*d) (hl : 64 ≤ l*sin (π/m)^2) :
    ∃ B : Storage m, Radius (2*d) B ∧ Admissible B ∧ Strict 0 l B := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast show 0 < m by omega
  have hd' : 79*(m:ℝ) ≤ 200*d := by exact_mod_cast hd
  have hi : 79/100*π ≤ d*(2*(π/m)) := by
    field_simp
    linarith only [hd']
  let D := cosh (d*(2*(π/m)))
  have hD : 301/50 ≤ D := Stencil.cosh_lower.trans
    (cosh_strictMonoOn.monotoneOn (by rw [Set.mem_Ici]; positivity) (by rw [Set.mem_Ici]; positivity) hi)
  have hp : 0 < l := pos_of_mul_pos_left (by linarith : 0 < l*sin (π/m)^2) (sq_nonneg _)
  refine stencil_trial hm hp (show D = _ from rfl) (by linarith only [hD]) ?_
  have h : 1/1505 ≤ (D-6)/(5*D) := by
    rw [le_div_iff₀ (by linarith only [hD])]
    linarith only [hD]
  exact (show (5:ℝ)/2 ≤ 1/1505*64^2 by norm_num).trans
    (mul_le_mul h (pow_le_pow_left₀ (by norm_num) hl 2) (by norm_num) (by linarith))

/-- A single explicit radius and rate valid on every cycle of length at least six. -/
theorem stencil_rounded (hm : 3 ≤ m) :
    ∃ B : Storage m, Radius (2*((79*m+199)/200)) B ∧ Admissible B ∧
      Strict 0 (64/sin (π/m)^2) B := by
  have hm' : (1:ℝ) < m := by exact_mod_cast show 1 < m by omega
  have hr : 0 < sin (π/m) := sin_pos_of_pos_of_lt_pi
    (div_pos pi_pos (by linarith)) (div_lt_self pi_pos hm')
  apply stencil_79 hm (by omega)
  rw [div_mul_cancel₀ _ (by positivity)]

end
end Mhd.Kyp.Hall.Model.Cycle
