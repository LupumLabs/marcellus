import Navier.Analysis.ShearColumnPhaseSmallBound
import Navier.Analysis.ShearColumnPhasePhysical

/-!
# Small first harmonics at arbitrary relative phase and drift

The launch split between even and odd modes is unknown. Cauchy gives
an all-time bound in terms of the scalar launch alone. At the peak,
a quadratic upper bound retains a charge for the other velocity modes.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Real

set_option autoImplicit false
noncomputable section

variable {a b c d T : ℝ} {u : ℝ → Physical.RealScalar} {f : ℝ → Sector}

namespace Small

theorem transfer_le (ht : 0 ≤ T) {L : ℝ} (v : Sector) (hl : ‖v‖^2 ≤ L) (a : ℝ) :
    transfer a v T ≤ √(L * (1 + (1.362*T*|a|)^2)) +
      |a| * (8.49 * (exp T - 1) + T * (0.248 + 0.186*L)) := by
  let k := 1.362*T*|a|
  have h : ‖oddPart v‖ + k * ‖v - oddPart v‖ ≤ √(L * (1 + k^2)) := by
    apply le_sqrt_of_sq_le
    have e := mul_le_mul_of_nonneg_right ((split_norm v).trans_le hl)
      (show 0 ≤ 1 + k^2 by positivity)
    linarith only [e, sq_nonneg (‖v - oddPart v‖ - k*‖oddPart v‖)]
  unfold transfer allowance
  unfold k at h
  linarith only [h, mul_le_mul_of_nonneg_left hl (mul_nonneg (abs_nonneg a) ht)]

/-- A launch price with no restriction on the velocity amplitudes. -/
def price (a L : ℝ) :=
  0.273463 * (0.74627 + 7.912322*|a| + 0.583095*a^2 + (0.335 + 0.120714*|a|)*L)

theorem peak_price (peak : LinearPeak T) {L : ℝ} (v : Sector) (hl : ‖v‖^2 ≤ L) (a : ℝ) :
    exp (-T)^2 * transfer a v T ≤ price a L := by
  have h : exp T - 1 ≤ 0.913 := by
    apply le_of_mul_le_mul_right _ (exp_pos (-T))
    have one : exp T * exp (-T) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [peak.coordinate.1, one]
  have e : exp (-T)^2 ≤ 0.273463 :=
    (pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 2).trans (by norm_num)
  have bound : 8.49 * (exp T - 1) + T * allowance v ≤
      8.49 * 0.913 + 0.649 * allowance v := by
    linarith only [h, mul_le_mul_of_nonneg_right
      (show T ≤ 0.649 by linarith only [peak.time.2]) (allowance_nonneg v)]
  refine (mul_le_mul_of_nonneg_right e (transfer_nonneg a v peak.mem.1)).trans ?_
  unfold price
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have joint : ‖oddPart v‖ + 1.362*0.649*|a| * ‖v - oddPart v‖ ≤
      0.74627 + 0.583095*a^2 + 0.335 * L := by
    have hs := sq_nonneg (0.67 * ‖v - oddPart v‖ - 1.362 * 0.649 * |a|)
    rw [← sq_abs a]
    linarith only [hs, sq_nonneg (0.67 * ‖oddPart v‖ - 1), sq_nonneg |a|,
      (split_norm v).trans_le hl]
  unfold transfer
  unfold allowance at bound ⊢
  linarith only [joint, mul_le_mul_of_nonneg_left bound (abs_nonneg a),
    mul_le_mul_of_nonneg_left hl (abs_nonneg a)]

theorem price_le {L : ℝ} (hl : 0 ≤ L) (ha : |a| ≤ 0.806)
    (budget : a^2 + b^2 + c^2 + d^2/2 + L ≤ 4) :
    price a L + 2.16 * (0.806 - |a|) + 0.118 * (b^2 + c^2 + d^2/2) ≤ 2.4477 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hs
  unfold price
  linarith only [hs, ha, budget, mul_le_mul_of_nonneg_right ha hl,
    sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- At larger second-harmonic or drift costs less launch mass remains.
This also credits unspent budget. -/
theorem price_cut {L : ℝ} (hl : 0 ≤ L) (budget : a^2 + L ≤ 4)
    (ha : |a| ≤ 0.806 + 0.05 * (4 - a^2 - L)) : price a L ≤ 2.4477 := by
  rcases le_total |a| 0.806 with h|h
  · have e := price_le (b := 0) (c := 0) (d := 0) hl h (by simpa using budget)
    linarith only [e,h]
  unfold price
  rw [← sq_abs a] at budget ha ⊢
  have g := sub_nonneg.mpr h
  linarith only [budget, ha, g, mul_nonneg g (sub_nonneg.mpr budget),
    sq_nonneg (|a| - 0.806), pow_nonneg g 3]

end Small

theorem Evolution.small_first (flow : Evolution a b c d T f) (peak : LinearPeak T)
    (ha : |a| ≤ 0.806) (budget : a^2 + b^2 + c^2 + d^2/2 + ‖f 0‖^2 ≤ 4) :
    ‖f T 1‖ ≤ 2.4477 := by
  have h := (flow.first_bound peak.mem.1).trans (Small.peak_price peak _ le_rfl a)
  linarith only [h, Small.price_le (sq_nonneg _) ha budget, ha,
    sq_nonneg b, sq_nonneg c, sq_nonneg d]

theorem ClassicalSolution.first_bound (sol : ClassicalSolution a b c d T u) (ht : 0 ≤ T) :
    let L := Physical.launch (u 0)
    |Physical.observation (u T)| ≤ exp (-T)^2 *
      (√(L * (1 + (1.362*T*|a|)^2)) +
        |a| * (8.49 * (exp T - 1) + T * (0.248 + 0.186*L))) := by
  obtain ⟨f,flow,hl,obs⟩ := sol.sector
  rw [obs]
  exact (Complex.abs_re_le_norm _).trans ((flow.first_bound ht).trans
    (mul_le_mul_of_nonneg_left (Small.transfer_le ht _ hl a) (sq_nonneg _)))

theorem ClassicalSolution.peak_price (sol : ClassicalSolution a b c d T u) (peak : LinearPeak T) :
    |Physical.observation (u T)| ≤ Small.price a (Physical.launch (u 0)) := by
  obtain ⟨f,flow,hl,obs⟩ := sol.sector
  rw [obs]
  exact (Complex.abs_re_le_norm _).trans ((flow.first_bound peak.mem.1).trans
    (Small.peak_price peak _ hl a))

theorem ClassicalSolution.launch_cut (sol : ClassicalSolution a b c d T u) (peak : LinearPeak T)
    (budget : spend a b c d + Physical.launch (u 0) ≤ 4)
    (ha : |a| ≤ 0.806 + 0.05 * (4 - a^2 - Physical.launch (u 0))) :
    |Physical.observation (u T)| ≤ 2.4477 := by
  obtain ⟨f,_,hl,_⟩ := sol.sector
  rw [spend_eq] at budget
  exact (sol.peak_price peak).trans (Small.price_cut ((sq_nonneg _).trans hl)
    (by linarith only [budget, sq_nonneg b, sq_nonneg c, sq_nonneg d]) ha)

theorem ClassicalSolution.small_first (sol : ClassicalSolution a b c d T u) (peak : LinearPeak T)
    (ha : |a| ≤ 0.806) (budget : spend a b c d + Physical.launch (u 0) ≤ 4) :
    |Physical.observation (u T)| ≤ 2.4477 := by
  obtain ⟨f,flow,hl,obs⟩ := sol.sector
  rw [spend_eq] at budget
  rw [obs]
  exact (Complex.abs_re_le_norm _).trans
    (flow.small_first peak ha ((add_le_add le_rfl hl).trans budget))

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.first_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.first_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.peak_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.peak_price

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.small_first' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.small_first

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.launch_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.launch_cut
