import Navier.CyclicTail.ExposureError
import Navier.CyclicTail.TransientGrowth

/-! A balanced pulse can be strictly contractive at its end while growing
partway through. Timing and exposure errors enter separately. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

local notation "Op" => Lattice →L[ℝ] Lattice

/-- Compress the proven transient into a shorter pulse with the same exposure. -/
theorem pulse_growth {t : ℝ} (ht : t ≤ 1 / 15) :
    100168 / 100000 < ‖exposureFlow t (4 / 3)‖ := by
  have h := Transient.amplification
  rw [exposureFlow_const, show (1 / 15 : ℝ) * 20 = 4 / 3 by norm_num] at h
  apply h.trans_le
  rw [exposureFlow, exposureFlow, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ht)) (norm_nonneg _)

/-- Equal opposite pulses, with arbitrarily short positive duration. -/
theorem balanced_pulse {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 15) :
    let a := (4 / 3 : ℝ) / t
    let run (u : ℝ) := NormedSpace.exp (t • (-atAmplitude u))
    100168 / 100000 < ‖run a‖ ∧
      run (-a) * run a = Real.exp (-(2 * t)) • (1 : Op) ∧ ‖run (-a) * run a‖ < 1 := by
  intro a run
  have e (u : ℝ) : run u = exposureFlow t (t * u) := exposureFlow_const t u
  have eq : run (-a) * run a = Real.exp (-(2 * t)) • (1 : Op) := by
    rw [e, e, exposureFlow_add, mul_neg, neg_add_cancel, exposureFlow_zero, two_mul]
  refine ⟨?_, eq, ?_⟩
  · rw [e, show t * a = 4 / 3 by unfold a; field_simp]
    exact pulse_growth hu
  · rw [eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (Real.exp_pos _).le norm_id_le)
      (Real.exp_lt_one_iff.mpr (by linarith only [ht]))

/-- The strict gain at time 1/15 survives a signed exposure error of 1/1000. -/
theorem pulse_window {A : ℝ} (ha : |A - 4 / 3| ≤ 1 / 1000) :
    1 < ‖exposureFlow (1 / 15) A‖ := by
  have err := identity_metric.exposure_error (by norm_num) (1 / 15) A (4 / 3)
  rw [div_one, Real.sqrt_one, one_mul] at err
  have mag : max |A| |(4 / 3 : ℝ)| ≤ 4 / 3 + 1 / 1000 := by
    refine max_le (abs_le.mpr ?_) (by norm_num)
    constructor <;> linarith only [(abs_le.mp ha).1, (abs_le.mp ha).2]
  have exp : Real.exp (-(1 / 15) + (1 - -3849 / 100000) * max |A| |(4 / 3 : ℝ)| / 20) ≤
      11 / 10 := by
    rw [← inv_inv (Real.exp _), ← Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (-(-(1 / 15) + (1 - -3849 / 100000) *
      max |A| |(4 / 3 : ℝ)| / 20)), mag]
  have cap := err.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left exp (by norm_num : (0 : ℝ) ≤ 4 / 3)) ha
    (abs_nonneg _) (by norm_num))
  have tri := norm_sub_norm_le (exposureFlow (1 / 15) (4 / 3)) (exposureFlow (1 / 15) A)
  rw [norm_sub_rev] at tri
  linarith only [cap, tri, pulse_growth (t := 1 / 15) le_rfl]

end
end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.pulse_growth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.pulse_growth

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.balanced_pulse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.balanced_pulse

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.pulse_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.pulse_window
