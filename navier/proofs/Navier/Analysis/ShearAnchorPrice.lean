import Navier.Analysis.ShearFourierHill
import Navier.Analysis.ShearFourierObservation

/-!
# One-sided weak comparison at one percent

The forward test is in physical units. The adjoint is allowed one unit of
strain above the free terminal envelope. No stationarity condition enters
the endpoint estimate. In particular it applies to a fixed feasible launch.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

/-- Squared errors grow at twice the sum of the Hill and forward strain bounds. -/
def anchorPrice (T : ℝ) := ∫ s in (0 : ℝ)..T, 3.7 * exp (6.154 * s)

private theorem exp_four : exp 4 ≤ 55 := by
  have h := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith only [h]

private theorem anchorPrice_eq (T : ℝ) :
    anchorPrice T = 3.7 * ((exp (6.154 * T) - 1) / 6.154) := by
  rw [anchorPrice, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (by norm_num : (6.154 : ℝ) ≠ 0),
    integral_exp, mul_zero, exp_zero, smul_eq_mul]
  ring

theorem anchorPrice_le (hT : T ≤ 0.648295) : anchorPrice T ≤ 33 := by
  have h := (exp_le_exp.mpr (show 6.154 * T ≤ 4 by linarith only [hT])).trans exp_four
  rw [anchorPrice_eq, ← mul_div_assoc, div_le_iff₀ (by norm_num)]
  linarith only [h]

theorem anchorPrice_window (hT : T ≤ 0.7) : anchorPrice T ≤ 48 := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (4 - 6.154 * T))
    (exp_pos (6.154 * T)).le
  rw [← exp_add, add_sub_cancel] at h
  have lo := mul_le_mul_of_nonneg_left (show 0.69 ≤ 4 - 6.154 * T + 1 by linarith only [hT])
    (exp_pos (6.154 * T)).le
  rw [anchorPrice_eq, ← mul_div_assoc, div_le_iff₀ (by norm_num)]
  linarith only [lo, h, exp_four]

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : EnergyForms V H} {W ψ v : ℝ → H} {u : ℝ → V}

/-- Both bounds are one-sided and hold for every form direction, independently
of the competitor. The free adjoint envelope is evaluated at zero amplitude. -/
structure AnchorPair (P : EnergyForms V H) (W ψ : ℝ → H) (T : ℝ)
    extends TestedPair P W ψ T where
  strain : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, P.B x (w s) x ≤ 0.2 * ‖P.lift x‖ ^ 2
  stress : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x,
    P.B x x (p s) ≤ (adjointStrain 0 T s + 1) * ‖P.lift x‖ ^ 2

theorem AnchorPair.stress_le (pair : AnchorPair P W ψ T) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ x, P.B x x (pair.p s) ≤ 3.7 * ‖P.lift x‖ ^ 2 := by
  filter_upwards [pair.stress, ae_restrict_mem measurableSet_Icc] with s hs ht
  have free : adjointStrain 0 T s ≤ 27/10 :=
    terminal_strain ⟨(exp_pos _).le, exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)⟩
      ⟨le_rfl, by norm_num⟩
  intro x
  exact (hs x).trans (mul_le_mul_of_nonneg_right (by linarith only [free]) (sq_nonneg _))

namespace WeakCompetitor

variable (h : WeakCompetitor P v u T) (pair : AnchorPair P W ψ T)
  (linear : ∀ x, P.L x x ≤ 2877/1000 * ‖P.lift x‖ ^ 2)
include h pair linear

theorem anchor_relative (hT : T ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v t - W t‖ ^ 2 ≤ exp (6.154 * t) * ‖v 0 - W 0‖ ^ 2 := by
  refine h.tested_relative pair.toTestedPair hT (by norm_num) ?_ ht
  filter_upwards [pair.strain] with s hs
  intro x
  linarith only [linear x, hs x]

/-- The adjoint pairing pays only the initial squared distance. -/
theorem anchor_estimate (hT : T ∈ Icc (0 : ℝ) 1) :
    ⟪ψ T, v T - W T⟫_ℝ ≤ ⟪ψ 0, v 0 - W 0⟫_ℝ + anchorPrice T * ‖v 0 - W 0‖ ^ 2 :=
  h.tested_endpoint_le pair.toTestedPair hT.1 (by norm_num) pair.stress_le
    (fun _ => h.anchor_relative pair linear hT.2) le_rfl

theorem anchor_endpoint_le (hT : T ∈ Icc (0 : ℝ) 0.648295) :
    ⟪ψ T, v T - W T⟫_ℝ ≤ ⟪ψ 0, v 0 - W 0⟫_ℝ + 33 * ‖v 0 - W 0‖ ^ 2 := by
  refine (h.anchor_estimate pair linear ⟨hT.1, hT.2.trans (by norm_num)⟩).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (anchorPrice_le hT.2) (sq_nonneg _)) _

theorem window_endpoint_le (hT : T ∈ Icc (0 : ℝ) 0.7) :
    ⟪ψ T, v T - W T⟫_ℝ ≤ ⟪ψ 0, v 0 - W 0⟫_ℝ + 48 * ‖v 0 - W 0‖ ^ 2 := by
  refine (h.anchor_estimate pair linear ⟨hT.1, hT.2.trans (by norm_num)⟩).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right (anchorPrice_window hT.2) (sq_nonneg _)) _

end WeakCompetitor

namespace Fourier

open NormedSpace

variable {W ψ : ℝ → FullEnergy}

/-- The real part of the physical single-frequency detector at both weak
endpoints. The Hill estimate uses the full three-dimensional form domain. -/
theorem anchor_reading_le (pair : AnchorPair forms W ψ T) (hT : T ∈ Ioc (0 : ℝ) 0.648295)
    (terminal : ∀ x, ⟪ψ T, x⟫_ℝ = (sensor x).re) (hW : W ∈ competitors forms T 0.01)
    (v : ℝ → FullEnergy) (hv : v ∈ competitors forms T 0.01) :
    (reading (v T)).re - (reading (W T)).re ≤
      ⟪ψ 0, v 0 - W 0⟫_ℝ + 33 * ‖v 0 - W 0‖ ^ 2 := by
  have last := right_mem_Icc.mpr hT.1.le
  rw [← sensor_eq_reading hT.1 hv last, ← sensor_eq_reading hT.1 hW last,
    ← terminal, ← terminal, ← inner_sub_right]
  obtain ⟨u, weak⟩ := hv.2
  exact weak.anchor_endpoint_le pair hill_bound ⟨hT.1.le, hT.2⟩

/-- At a stationary launch the radial coefficient is at least 75. Only
the squared displacement pays the price 48. The unused budget keeps its
full coefficient for every weak continuation through the observation. -/
theorem stationary_reading_gap (pair : AnchorPair forms W ψ T) (hT : T ∈ Ioc (0 : ℝ) 0.7)
    (terminal : ∀ x, ⟪ψ T, x⟫_ℝ = (sensor x).re)
    (radial : W 0 = (0.01 : ℝ) • normalize (ψ 0)) (floor : 1.5 ≤ ‖ψ 0‖)
    (v : ℝ → FullEnergy) (hv : v ∈ competitors forms T 0.01) :
    27 * ‖v 0 - W 0‖ ^ 2 + 75 * (0.01 ^ 2 - ‖v 0‖ ^ 2) ≤
      (reading (W T)).re - (reading (v T)).re := by
  have sat : ‖W 0‖ = 0.01 := by
    rw [radial, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_normalize (norm_pos_iff.mp (by linarith only [floor])), mul_one]
  have hW : W ∈ competitors forms T 0.01 := ⟨sat.le, pair.w, pair.competitor hT.1.le⟩
  have last := right_mem_Icc.mpr hT.1.le
  rw [← sensor_eq_reading hT.1 hW last, ← sensor_eq_reading hT.1 hv last,
    ← terminal, ← terminal]
  obtain ⟨ball, u, weak⟩ := hv
  have cost := weak.window_endpoint_le pair hill_bound ⟨hT.1.le, hT.2⟩
  rw [inner_sub_right (ψ T)] at cost
  have initial := radial_identity (v 0) sat radial
  have slack : ‖v 0‖ ^ 2 - 0.01 ^ 2 - ‖v 0 - W 0‖ ^ 2 ≤ 0 :=
    sub_nonpos.mpr ((sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) ball 2)).trans
      (sq_nonneg _))
  linarith only [cost, initial, mul_le_mul_of_nonpos_right floor slack]

end Fourier
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.anchorPrice_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.anchorPrice_le

/-- info: 'Navier.Shear.Nonlinear.anchorPrice_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.anchorPrice_window

/-- info: 'Navier.Shear.Nonlinear.AnchorPair.stress_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.AnchorPair.stress_le

/-- info: 'Navier.Shear.Nonlinear.WeakCompetitor.anchor_relative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakCompetitor.anchor_relative

/-- info: 'Navier.Shear.Nonlinear.WeakCompetitor.anchor_estimate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakCompetitor.anchor_estimate

/-- info: 'Navier.Shear.Nonlinear.WeakCompetitor.anchor_endpoint_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakCompetitor.anchor_endpoint_le

/-- info: 'Navier.Shear.Nonlinear.WeakCompetitor.window_endpoint_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.WeakCompetitor.window_endpoint_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.anchor_reading_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.anchor_reading_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.stationary_reading_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.stationary_reading_gap
