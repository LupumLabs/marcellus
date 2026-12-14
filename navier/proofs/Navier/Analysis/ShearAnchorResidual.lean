import Navier.Analysis.ShearAnchorResidualPrice
import Navier.Analysis.ShearAnchorTrial

/-!
# Retiming with two inexact paths and one weak launch

Run the same backward test to the two stopping times. Subtract before
bounding the signed centers. Only the short interval and a detector
increment remain. The forward and backward tests need not solve either
equation. A weak path from the launch need exist only to the earlier time.
-/

namespace Navier.Shear.Nonlinear

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : EnergyForms V H} {w p : MovingTest V H} {v z : ℝ → H} {u y : ℝ → V}
  {T U R A : ℝ}

/-- Physical amplitude earned by the two signed centers. For polynomial
coefficients this is a local endpoint pairing and a polynomial integral. -/
def centerGain (P : EnergyForms V H) (w p : MovingTest V H) (U T : ℝ) : ℝ :=
  ⟪p.trace T - p.trace U, w.trace U⟫_ℝ -
    ∫ s in U..T, p.rate P s (w.form s)

/-- Signed retiming with explicit prices for the initial displacement,
the two residuals and the short terminal mismatch. -/
theorem ResidualAnchor.retiming (pair : ResidualAnchor P w p T R A)
    (linear : ∀ x, P.L x x ≤ 2877/1000 * ‖P.lift x‖^2)
    (hT : T ≤ 0.648295) (hU : U ∈ Icc 0 T)
    (hv : WeakCompetitor P v u T) (hz : WeakCompetitor P z y U)
    (seed : z 0 = w.trace 0) :
    ⟪p.trace T, v T⟫_ℝ + centerGain P w p U T ≤ ⟪p.trace T, z U⟫_ℝ +
      (⟪p.trace 0, v 0 - w.trace 0⟫_ℝ + 69 * ‖v 0 - w.trace 0‖^2) +
      (690 * R^2 + 2 * A^2 + ‖p.trace T - p.trace U‖ * (11 * |R|)) := by
  have early : U ∈ Icc (0 : ℝ) 0.648295 := ⟨hU.1, hU.2.trans hT⟩
  have upper := (abs_le.mp (pair.tested_center linear hv ⟨hU.1.trans hU.2, hT⟩)).2
  have lower := (abs_le.mp ((pair.restrict hU).tested_center linear hz early)).1
  rw [seed, sub_self, norm_zero] at lower
  have trace := (pair.restrict hU).trace_error linear hz early seed
  have error := (real_inner_le_norm (p.trace T - p.trace U) (w.trace U - z U)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le trace) (norm_nonneg _))
  have rate := pair.backward.rate_integrable pair.forward
  have short : uIcc U T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hU.2, uIcc_of_le (hU.1.trans hU.2)]
    exact Icc_subset_Icc_left hU.1
  have split := intervalIntegral.integral_add_adjacent_intervals
    ((pair.restrict hU).backward.rate_integrable (pair.restrict hU).forward)
    (rate.mono_set short)
  rw [← split] at upper
  rw [inner_sub_right, inner_sub_left, inner_sub_left] at error
  rw [centerGain, inner_sub_left, inner_sub_right]
  linarith only [upper, lower, error]

namespace Fourier

variable {w p : MovingTest Form FullEnergy} {z : ℝ → FullEnergy} {y : ℝ → Form}
  {h : FullEnergy}

/-- Launch and short-interval checks on the finite paths alone.
The cap on the detector increment prices an error at a single time. -/
structure ResidualTrial (w p : MovingTest Form FullEnergy) (h : FullEnergy) (U T : ℝ) : Prop where
  launch : w.trace 0 = (0.01 : ℝ) • h
  unit : ‖h‖ = 1
  radial : 1.5 ≤ ⟪p.trace 0, h⟫_ℝ
  tangent : ‖defect (p.trace 0) h‖ ≤ 1e-6
  terminal : ∀ x, ⟪p.trace T, x⟫_ℝ = (sensor x).re
  increment : ‖p.trace T - p.trace U‖ ≤ 4e-5
  gain : 6e-13 ≤ centerGain forms w p U T

private theorem zero_weak (T : ℝ) :
    WeakCompetitor forms (fun _ => 0) (fun _ => 0) T := by
  constructor
  · exact ⟨fun _ => continuousOn_const, ⟨0, by simp⟩, by simp, by simp,
      fun _ => by simp [EnergyForms.drift]⟩
  · simp

namespace ResidualTrial

variable (trial : ResidualTrial w p h U T) (pair : ResidualAnchor forms w p T 1e-9 1e-7)
  (hT : T ≤ 0.648295) (hU : U ∈ Ioc 0 T)
  (hz : WeakCompetitor forms z y U) (seed : z 0 = w.trace 0)
include trial pair hT hU hz seed

private theorem comparison {v : ℝ → FullEnergy} {u : ℝ → Form}
    (hv : WeakCompetitor forms v u T) :
    (sensor (v T)).re + 1.39e-13 ≤ (sensor (z U)).re +
      (⟪p.trace 0, v 0 - w.trace 0⟫_ℝ + 69 * ‖v 0 - w.trace 0‖^2) := by
  have retime := pair.retiming hill_bound hT (Ioc_subset_Icc_self hU) hv hz seed
  rw [trial.terminal, trial.terminal, abs_of_pos (by norm_num : (0 : ℝ) < 1e-9)] at retime
  linarith only [trial.gain, trial.increment, retime]

/-- Comparing to zero supplies an amplitude floor without any reference
value enclosure. Phase alignment is used only for the later competitor. -/
theorem amplitude :
    0.008 ≤ (reading (z U)).re ∧
    ∀ v ∈ competitors forms T 0.01, ‖reading (v T)‖ + 9.5e-14 ≤ (reading (z U)).re := by
  have sat : ‖z 0‖ = 0.01 := by
    rw [seed, trial.launch, norm_smul, trial.unit, mul_one,
      Real.norm_of_nonneg (by norm_num)]
  have mem : z ∈ competitors forms U 0.01 := ⟨sat.le, y, hz⟩
  rw [← sensor_eq_reading hU.1 mem (right_mem_Icc.mpr hU.1.le)]
  constructor
  · have floor := trial.comparison pair hT hU hz seed (zero_weak T)
    have zero : sensor 0 = 0 := by simp [sensor]
    rw [zero, Complex.zero_re, zero_sub, norm_neg, ← seed, sat,
      inner_neg_right, seed, trial.launch, real_inner_smul_right] at floor
    linarith only [floor, trial.radial]
  intro v hv
  obtain ⟨a, ha, phase⟩ := align v hv
  rw [← sensor_eq_reading (hU.1.trans_le hU.2) hv (right_mem_Icc.mpr (hU.1.le.trans hU.2)),
    phase]
  obtain ⟨ball, b, hb⟩ := ha
  have bound := trial.comparison pair hT hU hz seed hb
  rw [trial.launch] at bound
  have tilt := tilt_defect_bound trial.unit (by norm_num : (0 : ℝ) < 0.01)
    (by norm_num : (0 : ℝ) ≤ 69) ball (by norm_num : (0 : ℝ) < 1.5 - 2 * 0.01 * 69)
    (sub_le_sub trial.radial le_rfl) trial.tangent
  linarith only [bound, tilt]

/-- The weak path need not reach T and need not be unique. The conclusion
compares the physical and normalized suprema at the two stopping times. -/
theorem earlier :
    normalized (T, 0.01) + 1.5e-11 < normalized (U, 0.01) ∧
    optimum T 0.01 + 1.5e-15 < optimum U 0.01 := by
  obtain ⟨floor, le⟩ := trial.amplitude pair hT hU hz seed
  have sat : ‖z 0‖ = 0.01 := by
    rw [seed, trial.launch, norm_smul, trial.unit, mul_one,
      Real.norm_of_nonneg (by norm_num)]
  have mem : z ∈ competitors forms U 0.01 := ⟨sat.le, y, hz⟩
  have lower := trialReading_le mem (right_mem_Icc.mpr hU.1.le)
  rw [trialReading, div_pow, div_le_iff₀ (by norm_num)] at lower
  have upper : optimum T 0.01 ≤ ((reading (z U)).re - 9.5e-14)^2 := by
    have zero : (fun _ => (0 : FullEnergy)) ∈ competitors forms T 0.01 :=
      ⟨by norm_num, _, zero_weak T⟩
    refine csSup_le ⟨_, _, zero, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (le_sub_iff_add_le.mpr (le v hv)) 2
  have radius : (0 : ℝ) < 0.01 := by norm_num
  rw [← normalized_physical _ radius] at upper
  constructor
  · linarith only [upper, lower, floor]
  · rw [← normalized_physical _ radius, ← normalized_physical _ radius]
    linarith only [upper, lower, floor]

end ResidualTrial

/-- One-percent retiming at the linear peak. Only the last hypothesis
is an existence assertion about a solution of the nonlinear equation. -/
theorem residual_one_percent_earlier (peak : LinearPeak T)
    (pair : ResidualAnchor forms w p T 1e-9 1e-7)
    (trial : ResidualTrial w p h (T - 0.000004) T)
    (witness : ∃ z y, WeakCompetitor forms z y (T - 0.000004) ∧ z 0 = w.trace 0) :
    normalized (T, 0.01) + 1.5e-11 < normalized (T - 0.000004, 0.01) ∧
    optimum T 0.01 + 1.5e-15 < optimum (T - 0.000004) 0.01 := by
  obtain ⟨z, y, hz, seed⟩ := witness
  exact trial.earlier pair (by linarith only [peak.time.2])
    ⟨by linarith only [peak.time.1], by linarith⟩ hz seed

end Fourier
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.ResidualAnchor.retiming' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.ResidualAnchor.retiming

/-- info: 'Navier.Shear.Nonlinear.Fourier.ResidualTrial.amplitude' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.ResidualTrial.amplitude

/-- info: 'Navier.Shear.Nonlinear.Fourier.ResidualTrial.earlier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.ResidualTrial.earlier

/-- info: 'Navier.Shear.Nonlinear.Fourier.residual_one_percent_earlier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.residual_one_percent_earlier
