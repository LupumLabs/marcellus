import Max.Heat.Electrothermal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Calibration, drift, and onset controls for parallel thermistors

At ambient one and source current twenty, both branches can maintain temperature
five for every coupling. The pointwise diagonal calibration agrees at all
couplings. A finite temperature difference distinguishes couplings zero and one
half. The same model has an exactly attained onset and a rational unequal pair.
-/

namespace Max.Electrothermal.Controls

set_option autoImplicit false

/-- Any common signed current and any common temperature give both couplings the same rate. -/
theorem identical_symmetric_rates (a k₁ k₂ I t : ℝ) :
    rate a k₁ (voltage I t t) t t = rate a k₂ (voltage I t t) t t := by
  rw [symmetric_rate, symmetric_rate]

/-- The terminal voltage, each branch current, and both thermal balances at calibration. -/
theorem symmetric_calibration (k : ℝ) :
    voltage 20 5 5 = 2 / 5 ∧ voltage 20 5 5 * 5 ^ 2 = 10 ∧ Steady 1 k 20 5 5 := by
  refine ⟨by norm_num [voltage], by norm_num [voltage], ?_⟩
  rw [steady_iff_voltage]
  norm_num [voltage, rate]

/-- The derivative of the common rate along the diagonal, with the signed current held fixed. -/
theorem common_derivative (k : ℝ) :
    HasDerivAt (fun t => rate 1 k (voltage 20 t t) t t) (-13 / 5) 5 := by
  have ht := hasDerivAt_id' (5 : ℝ)
  have hq := (ht.fun_pow 2).fun_add (ht.fun_pow 2)
  have hv := (hasDerivAt_const (5 : ℝ) (20 : ℝ)).fun_div hq (by norm_num)
  have hr := ((hasDerivAt_const (5 : ℝ) (1 : ℝ)).fun_sub ht).fun_add
    ((hv.fun_pow 2).fun_mul (ht.fun_pow 2))
  norm_num at hr
  simp_rw [symmetric_rate]
  simpa only [voltage, neg_div] using hr

/-- The derivative of the difference rate with respect to the full temperature difference
at fixed mean temperature five. -/
theorem transverse_derivative (k : ℝ) :
    HasDerivAt (fun d : ℝ => differenceRate 1 k 20 (5 + d / 2) (5 - d / 2)) (3 / 5 - 2 * k) 0 := by
  let g (d : ℝ) := (voltage 20 (5 + d / 2) (5 - d / 2)) ^ 2 * 10 - (1 + 2 * k)
  have formula (d : ℝ) : differenceRate 1 k 20 (5 + d / 2) (5 - d / 2) = d * g d := by
    rw [differenceRate, difference_rate]
    dsimp [g]
    ring
  have hg : DifferentiableAt ℝ g 0 := by
    dsimp [g, voltage]
    fun_prop (disch := norm_num)
  simp_rw [formula]
  have value : g 0 = 3 / 5 - 2 * k := by
    norm_num [g, voltage]
    ring
  simpa only [one_mul, zero_mul, add_zero, value] using
    (hasDerivAt_id' (0 : ℝ)).fun_mul hg.hasDerivAt

/-- The actual drift at temperatures six and four, using their registered current split. -/
theorem finite_perturbation (k : ℝ) :
    differenceRate 1 k 20 6 4 = 162 / 169 - 4 * k := by
  rw [differenceRate, difference_rate]
  norm_num [voltage]
  ring

theorem opposite_signed_drift :
    differenceRate 1 0 20 6 4 = 162 / 169 ∧ 0 < differenceRate 1 0 20 6 4 ∧
    differenceRate 1 (1 / 2) 20 6 4 = -176 / 169 ∧ differenceRate 1 (1 / 2) 20 6 4 < 0 := by
  norm_num [finite_perturbation]

/-- At coupling three tenths the current twenty attains the threshold exactly. -/
theorem exact_onset :
    onset 1 (3 / 10) = 10 ∧ drive 1 (onset 1 (3 / 10)) = (1 + 2 * (3 / 10)) * 20 ^ 2 ∧
      ¬ ∃ x y, Steady 1 (3 / 10) 20 x y ∧ x ≠ y := by
  rw [bifurcation (by norm_num) (by norm_num)]
  norm_num [onset, drive]

theorem half_coupling (I : ℝ) : ¬ ∃ x y, Steady 1 (1 / 2) I x y ∧ x ≠ y := by
  rw [bifurcation (by norm_num) (by norm_num)]
  norm_num

/-- This unequal equilibrium reconstructs the common voltage and the two signed branch currents. -/
theorem unequal_equilibrium :
    Steady 1 0 (85 / 8) 5 (5 / 4) ∧ voltage (85 / 8) 5 (5 / 4) = 2 / 5 ∧
      voltage (85 / 8) 5 (5 / 4) * 5 ^ 2 = 10 ∧
      voltage (85 / 8) 5 (5 / 4) * (5 / 4) ^ 2 = 5 / 8 := by
  rw [steady_iff_voltage]
  norm_num [voltage, rate]

theorem reversed_current :
    Steady 1 0 (-85 / 8) 5 (5 / 4) ∧ voltage (-85 / 8) 5 (5 / 4) = -2 / 5 := by
  rw [steady_iff_voltage]
  norm_num [voltage, rate]

theorem unequal_pair_classification (x y : ℝ) :
    (Steady 1 0 (85 / 8) x y ∧ x ≠ y) ↔
      (x = 5 ∧ y = 5 / 4) ∨ (x = 5 / 4 ∧ y = 5) :=
  unequal_iff_eq_or_swap (by norm_num) (by norm_num) unequal_equilibrium.1 (by norm_num)

/-- Exact rational inputs below, at, and above onset, plus a reversed signed current
and the limiting coupling. All five comparisons reduce in the kernel. -/
theorem rational_decisions :
    checkUnequal 1 (3 / 10) 19 (by norm_num) (by norm_num) = false ∧
    checkUnequal 1 (3 / 10) 20 (by norm_num) (by norm_num) = false ∧
    checkUnequal 1 (3 / 10) 21 (by norm_num) (by norm_num) = true ∧
    checkUnequal 1 0 (-85 / 8) (by norm_num) (by norm_num) = true ∧
    checkUnequal 1 (1 / 2) 20 (by norm_num) (by norm_num) = false := by decide +kernel

end Max.Electrothermal.Controls

/-- info: 'Max.Electrothermal.Controls.transverse_derivative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Electrothermal.Controls.transverse_derivative

/-- info: 'Max.Electrothermal.Controls.opposite_signed_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Electrothermal.Controls.opposite_signed_drift

/-- info: 'Max.Electrothermal.Controls.unequal_pair_classification' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Electrothermal.Controls.unequal_pair_classification
