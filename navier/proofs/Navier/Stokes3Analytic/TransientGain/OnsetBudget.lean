import Navier.Stokes3Analytic.TransientGain.ProductBudget
import Mathlib.Analysis.Real.Sqrt

/-! Transfer the trial's positive form to the selected equilibrium. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

noncomputable def equilibriumA0Cap : ℝ := 702 / 10 ^ 9

/-- Apply the supplied equilibrium attachment to the cutoff-48 residual and `H₀` caps.
These caps are the bounds for the full trial in `equilibrium/validation.json`. -/
theorem equilibriumA0Cap_of_attachment {ρ H₀ discrepancy : ℝ} (hρ : 0 ≤ ρ)
    (hρcap : ρ ≤ 42440359757213960540 / 10 ^ 30)
    (hH₀cap : H₀ ≤ 49176458755907721293318754 / 10 ^ 25)
    (hattach : discrepancy ≤ 100 * (1 + 112 * (67 / 60) + 8 * H₀) * ρ) :
    discrepancy ≤ equilibriumA0Cap := by
  let factor : ℝ := 100 * (1 + 112 * (67 / 60) + 8 * (49176458755907721293318754 / 10 ^ 25))
  have hfactor : 100 * (1 + 112 * (67 / 60) + 8 * H₀) ≤ factor := by
    dsimp [factor]
    linarith only [hH₀cap]
  calc
    discrepancy ≤ 100 * (1 + 112 * (67 / 60) + 8 * H₀) * ρ := hattach
    _ ≤ factor * ρ := mul_le_mul_of_nonneg_right hfactor hρ
    _ ≤ factor * (42440359757213960540 / 10 ^ 30) := mul_le_mul_of_nonneg_left hρcap (by positivity)
    _ ≤ equilibriumA0Cap := by norm_num [factor, equilibriumA0Cap]

private theorem witnessNormSq_upper : witnessNormSq ≤ 1004929 / 10 ^ 6 := by
  rw [witnessNormSq_eq, witnessNormSqQ_eq]
  norm_num

private theorem witnessNorm_upper : Real.sqrt witnessNormSq ≤ 101 / 100 := by
  apply (Real.sqrt_le_left (by norm_num)).2
  exact witnessNormSq_upper.trans (by norm_num)

private theorem witnessGradient_upper : Real.sqrt witnessGradientSq ≤ 31 / 100 := by
  apply (Real.sqrt_le_left (by norm_num)).2
  rw [witnessGradientSq_eq, witnessGradientSqQ_eq]
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
  exact (mul_le_mul_of_nonneg_right hπ (by positivity)).trans (by norm_num)

private theorem form_error_upper {form : ℝ} {base : Mode → RationalRow}
    (herror : |form - trialForm base| ≤ equilibriumA0Cap * Real.sqrt witnessNormSq *
      Real.sqrt witnessGradientSq) : |form - trialForm base| ≤ 2197962 / 10 ^ 13 := by
  have hε : 0 ≤ equilibriumA0Cap := by norm_num [equilibriumA0Cap]
  calc
    |form - trialForm base| ≤ equilibriumA0Cap * Real.sqrt witnessNormSq *
        Real.sqrt witnessGradientSq := herror
    _ ≤ equilibriumA0Cap * (101 / 100) * (31 / 100) :=
      mul_le_mul (mul_le_mul_of_nonneg_left witnessNorm_upper hε) witnessGradient_upper
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by norm_num [equilibriumA0Cap]

private theorem trial_form_lower {base : Mode → RationalRow} (hbase : OnWitnessDifferences base) :
    (12426777752941 / 281474976710656 : ℝ) ≤ trialForm base := by
  rw [trialForm_eq_coefficients hbase]
  exact principal_product_form_lower

private theorem exact_form_lower_of_error_upper {base : Mode → RationalRow} {form : ℝ}
    (hbase : OnWitnessDifferences base) (herror : |form - trialForm base| ≤ 2197962 / 10 ^ 13) :
    (4414856 / 10 ^ 8 : ℝ) < form := by
  have herrorLower := (abs_le.mp herror).1
  linarith only [trial_form_lower hbase, herrorLower]

/-- A form discrepancy in the physical norm preserves the positive trial margin. -/
theorem exact_form_lower {base : Mode → RationalRow} {form : ℝ} (hbase : OnWitnessDifferences base)
    (herror : |form - trialForm base| ≤ equilibriumA0Cap * Real.sqrt witnessNormSq *
      Real.sqrt witnessGradientSq) : (4414856 / 10 ^ 8 : ℝ) < form :=
  exact_form_lower_of_error_upper hbase (form_error_upper herror)

/-- A certified absolute form error can be used directly in the normalized margin. -/
theorem exact_form_margin_of_error_upper {base : Mode → RationalRow} {form : ℝ}
    (hbase : OnWitnessDifferences base) (herror : |form - trialForm base| ≤ 2197962 / 10 ^ 13) :
    (0.087864 : ℝ) * witnessNormSq < 2 * form := by
  have hnorm := mul_le_mul_of_nonneg_left witnessNormSq_upper (show (0 : ℝ) ≤ 0.087864 by norm_num)
  linarith only [hnorm, exact_form_lower_of_error_upper hbase herror]

/-- The smaller error from grouping the witness pairings by difference permits a sharper rate. -/
theorem exact_form_margin_of_quarter_A0 {base : Mode → RationalRow} {form : ℝ}
    (hbase : OnWitnessDifferences base) (herror : |form - trialForm base| ≤ equilibriumA0Cap / 4) :
    (0.0878641 : ℝ) * witnessNormSq < 2 * form := by
  have hnorm := mul_le_mul_of_nonneg_left witnessNormSq_upper (show (0 : ℝ) ≤ 0.0878641 by norm_num)
  have herrorLower := (abs_le.mp herror).1
  unfold equilibriumA0Cap at herrorLower
  linarith only [hnorm, trial_form_lower hbase, herrorLower]

/-- Onset exceeds `0.087864` per physical second after dividing the initial
energy derivative by the actual squared Cartesian Fourier norm. -/
theorem exact_form_margin {base : Mode → RationalRow} {form : ℝ} (hbase : OnWitnessDifferences base)
    (herror : |form - trialForm base| ≤ equilibriumA0Cap * Real.sqrt witnessNormSq *
      Real.sqrt witnessGradientSq) : (0.087864 : ℝ) * witnessNormSq < 2 * form :=
  exact_form_margin_of_error_upper hbase (form_error_upper herror)

/-- The form onset margin using the full trial's published residual and
gradient-sum caps, the equilibrium attachment, and the physical discrepancy bound. -/
theorem exact_form_margin_of_attachment {base : Mode → RationalRow} {form ρ H₀ discrepancy : ℝ}
    (hbase : OnWitnessDifferences base) (hρ : 0 ≤ ρ)
    (hρcap : ρ ≤ 42440359757213960540 / 10 ^ 30)
    (hH₀cap : H₀ ≤ 49176458755907721293318754 / 10 ^ 25)
    (hattach : discrepancy ≤ 100 * (1 + 112 * (67 / 60) + 8 * H₀) * ρ)
    (herror : |form - trialForm base| ≤ discrepancy * Real.sqrt witnessNormSq *
      Real.sqrt witnessGradientSq) : (0.087864 : ℝ) * witnessNormSq < 2 * form := by
  have hcap := equilibriumA0Cap_of_attachment hρ hρcap hH₀cap hattach
  exact exact_form_margin hbase (herror.trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- info: 'Navier.Stokes3Analytic.TransientGain.exact_form_margin_of_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_form_margin_of_attachment

end Navier.Stokes3Analytic.TransientGain
