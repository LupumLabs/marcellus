import Max.Frontiers.MaskedPairing
import Mathlib.Tactic.FinCases

/-! Exact signed mask and concentration witnesses in a three-region physical measure. -/

namespace Max.MaskedPairingRegressions

open MeasureTheory Max.MaskedPairing Max.MixedPairing Matrix
open scoped InnerProductSpace

set_option autoImplicit false

private noncomputable def atomMeasure (r : ℝ) : Measure (Fin 3) :=
  r.toNNReal • Measure.dirac 0 + r.toNNReal • Measure.dirac 1 +
    (1 - 2 * r).toNNReal • Measure.dirac 2

private instance (r : ℝ) : IsFiniteMeasure (atomMeasure r) := by
  unfold atomMeasure
  infer_instance

private def mask : Set (Fin 3) := {x | x ≠ 2}

private def defect (x : Fin 3) : ℝ :=
  if x = 0 then -1 else if x = 1 then 1 else 0

private def field (value : ℝ) (x : Fin 3) : ℝ :=
  if x = 0 then value else if x = 1 then -value else 0

private def scalar (coefficient : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => coefficient

@[local simp] private theorem zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
@[local simp] private theorem one_ne_two : (1 : Fin 3) ≠ 2 := by decide
@[local simp] private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
@[local simp] private theorem two_ne_one : (2 : Fin 3) ≠ 1 := by decide

private theorem integral_atoms {r : ℝ} (nonnegative : 0 ≤ r) (fits : 2 * r ≤ 1)
    (f : Fin 3 → ℝ) :
    (∫ x, f x ∂(atomMeasure r)) = r * f 0 + r * f 1 + (1 - 2 * r) * f 2 := by
  unfold atomMeasure
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp [integral_dirac, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ nonnegative,
    Real.coe_toNNReal _ (sub_nonneg.mpr fits)]

private theorem mask_volume {r : ℝ} (nonnegative : 0 ≤ r) : (atomMeasure r).real mask = 2 * r := by
  unfold atomMeasure
  rw [measureReal_add_apply, measureReal_add_apply]
  simp only [measureReal_nnreal_smul_apply]
  norm_num [measureReal_def, mask, Set.indicator, Real.coe_toNNReal _ nonnegative]
  ring

private theorem current_energy {r : ℝ} (nonnegative : 0 ≤ r) (fits : 2 * r ≤ 1) (c : ℝ) :
    volumeEnergy (atomMeasure r) (fun _ => c) = c ^ 2 := by
  rw [volumeEnergy, integral_atoms nonnegative fits]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

private theorem field_energy {r : ℝ} (nonnegative : 0 ≤ r) (fits : 2 * r ≤ 1) (e : ℝ) :
    volumeEnergy (atomMeasure r) (field e) = 2 * r * e ^ 2 := by
  rw [volumeEnergy, integral_atoms nonnegative fits]
  norm_num [field, Real.norm_eq_abs, sq_abs]
  ring

private theorem masked_action {r : ℝ} (nonnegative : 0 ≤ r) (fits : 2 * r ≤ 1) (c e : ℝ) :
    masked (atomMeasure r) mask defect (fun _ => c) (field e) = (-2 * r) * c * e := by
  have supported : ∀ᵐ x ∂(atomMeasure r), x ∉ mask → defect x = 0 :=
    Filter.Eventually.of_forall fun x => by fin_cases x <;> norm_num [defect, mask]
  rw [masked_eq_integral _ _ supported, integral_atoms nonnegative fits]
  norm_num [defect, field, Real.inner_apply]
  ring

private theorem mixed_scalar (coefficient : ℝ) (i e : Fin 1 → ℝ) :
    mixed (scalar coefficient) i e = coefficient * i 0 * e 0 := by
  simp [mixed, scalar, dotProduct, mulVec]
  ring

private theorem energy_scalar (coefficient : ℝ) (v : Fin 1 → ℝ) :
    energy (scalar coefficient) v = coefficient * (v 0) ^ 2 := by
  change mixed (scalar coefficient) v v = _
  rw [mixed_scalar]
  ring

/-- A constant physical current gives squared factor `2*r` for every admitted
coordinate pair. The verifier clips the supplied loose field factor of two. -/
theorem bounded_current_certificate {r : ℝ} (nonnegative : 0 ≤ r) (fits : 2 * r ≤ 1) :
    UniformBound (scalar (-2 * r)) (scalar 1) (scalar (2 * r)) (2 * r) := by
  have measurable : AEStronglyMeasurable defect ((atomMeasure r).restrict mask) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  have magnitude : ∀ᵐ x ∂(atomMeasure r).restrict mask, |defect x| ≤ 1 :=
    Filter.Eventually.of_forall fun x => by fin_cases x <;> norm_num [defect]
  have certified := Max.MaskedPairing.uniform_squared
    (μ := atomMeasure r) (mask := mask) (m := defect) (m₀ := 1) (a := 2 * r) (b := 2)
    (fun i _ => i 0) (fun e => field (e 0)) (scalar (-2 * r)) (scalar 1) (scalar (2 * r))
    (fun _ => MemLp.of_discrete) (fun _ => MemLp.of_discrete) measurable zero_le_one magnitude
    (fun i e => by rw [mixed_scalar, masked_action nonnegative fits])
    (fun i => by rw [current_energy nonnegative fits, energy_scalar, one_mul])
    (fun e => by rw [field_energy nonnegative fits, energy_scalar])
    (fun i => by
      rw [energy_scalar, one_mul, ← mask_volume nonnegative]
      refine restrictedEnergy_le_measure_mul (measure_lt_top _ _) MemLp.of_discrete ?_
      simp [Real.norm_eq_abs])
    (fun e => by
      rw [energy_scalar, ← field_energy nonnegative fits]
      exact (volumeEnergy_mono_measure Measure.restrict_le_self MemLp.of_discrete).trans
        (le_mul_of_one_le_left (volumeEnergy_nonnegative _ _) (by norm_num)))
  simpa only [min_eq_right fits, min_eq_left (by norm_num : (1 : ℝ) ≤ 2), one_pow, one_mul,
    mul_one] using certified

/-- Equal physical volumes are omitted and duplicated. The signed volume defect
vanishes, yet the current and oppositely signed field attain the square-root rate. -/
theorem signed_mask_sharp {r : ℝ} (positive : 0 < r) (fits : 2 * r ≤ 1) :
    (∫ x, defect x ∂(atomMeasure r)) = 0 ∧
    ∀ boundSq < (atomMeasure r).real mask,
      ¬ UniformBound (scalar (-2 * r)) (scalar 1) (scalar (2 * r)) boundSq := by
  refine ⟨?_, ?_⟩
  · rw [integral_atoms positive.le fits]
    norm_num [defect]
  · rw [mask_volume positive.le]
    intro boundSq below bound
    have probe := bound (fun _ => 1) (fun _ => 1)
    rw [mixed_scalar, energy_scalar, energy_scalar] at probe
    have gap := mul_pos (sub_pos.mpr below) (mul_pos (show (0 : ℝ) < 2 by norm_num) positive)
    nlinarith only [probe, gap]

/-- The same bounded physical current space cannot have a uniform linear-volume
rate against the full field-volume class, even with zero signed volume defect. -/
theorem no_uniform_linear_volume_rate (C : ℝ) :
    ∃ r, 0 < r ∧ 2 * r ≤ 1 ∧
      ¬ UniformBound (scalar (-2 * r)) (scalar 1) (scalar (2 * r))
        (C ^ 2 * ((atomMeasure r).real mask) ^ 2) := by
  let r : ℝ := (1 / (C ^ 2 + 2)) / 2
  have denom : 0 < C ^ 2 + 2 := by positivity
  have positive : 0 < r := by
    dsimp [r]
    positivity
  have rho : 2 * r = 1 / (C ^ 2 + 2) := by
    dsimp [r]
    ring
  have fits : 2 * r ≤ 1 := by
    rw [rho, div_le_one denom]
    linarith only [sq_nonneg C]
  have scaled : C ^ 2 * (2 * r) < 1 := by
    rw [rho, mul_one_div, div_lt_one denom]
    linarith
  refine ⟨r, positive, fits, (signed_mask_sharp positive fits).2 _ ?_⟩
  rw [mask_volume positive.le]
  calc
    _ = (C ^ 2 * (2 * r)) * (2 * r) := by ring
    _ < 1 * (2 * r) := mul_lt_mul_of_pos_right scaled (by positivity)
    _ = _ := one_mul _

end Max.MaskedPairingRegressions

/-- info: 'Max.MaskedPairingRegressions.no_uniform_linear_volume_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MaskedPairingRegressions.no_uniform_linear_volume_rate
