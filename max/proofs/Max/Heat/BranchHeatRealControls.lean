import Max.Heat.BranchHeatRealProjection
import Mathlib.NumberTheory.Real.Irrational

/-! # Exact boundary controls for real branch-heat transcripts -/

namespace Max.BranchHeatRealProjection.Controls

open BranchHeatProjection (Endpoints HeatScale)

set_option autoImplicit false

private def unitScale : HeatScale := ⟨1, by norm_num⟩

private def singleton (change total : ℚ) (positiveReplacement : -1 < change) : Reading where
  change := change
  positiveReplacement := positiveReplacement
  lower := total
  upper := total
  lowerTag := .closed
  upperTag := .closed
  nonempty := le_rfl

private theorem singleton_total {p x : ℝ}
    (h : Endpoints.closed.allows p x ∧ Endpoints.closed.allows x p) : x = p :=
  le_antisymm h.2 h.1

/-- Exact total powers at edits zero, two and six. -/
def exactPowers : Transcript 2 where
  scale := unitScale
  reading := ![singleton 0 1 (by norm_num), singleton 2 (9 / 8) (by norm_num),
    singleton 6 (19 / 16) (by norm_num)]
  baseline := rfl
  edited := by decide +kernel

/-- The three singleton bands force the compliance, squared drop and shared baseline. -/
theorem exactPowers_forced {a z b : ℝ} (domain : Domain a z) (fit : exactPowers.Fits a z b) :
    a = 1 / 2 ∧ z ^ 2 = 1 / 8 ∧ b = 1 := by
  have base := singleton_total (fit.2 0)
  have first := singleton_total (fit.2 1)
  have second := singleton_total (fit.2 2)
  norm_num [exactPowers, singleton, rise, heat, unitScale, denominator, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail] at base first second
  have aPos := domain.positiveCompliance
  have firstRise : z ^ 2 * 2 / (1 + a * 2) = 1 / 8 := by linarith only [base, first]
  have secondRise : z ^ 2 * 6 / (1 + a * 6) = 3 / 16 := by linarith only [base, second]
  have firstCross := (div_eq_iff (by positivity : 1 + a * 2 ≠ 0)).mp firstRise
  have secondCross := (div_eq_iff (by positivity : 1 + a * 6 ≠ 0)).mp secondRise
  exact ⟨by linarith only [firstCross, secondCross], by linarith only [firstCross, secondCross], base⟩

/-- The nonnegative square root gives a fit, including the physical cap and power floor. -/
theorem exactPowers_real_fit :
    let z := Real.sqrt (1 / 8)
    Domain (1 / 2) z ∧ exactPowers.Fits (1 / 2) z 1 ∧ heat exactPowers.scale z = 1 / 8 := by
  dsimp only
  have zNonneg := Real.sqrt_nonneg (1 / 8 : ℝ)
  have zSq := Real.sq_sqrt (by norm_num : 0 ≤ (1 / 8 : ℝ))
  have zCap : Real.sqrt (1 / 8) ≤ 1 / 2 := by
    apply (sq_le_sq₀ zNonneg (by norm_num)).mp
    rw [zSq]
    norm_num
  refine ⟨⟨by norm_num, zNonneg, by linarith only [zCap]⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [exactPowers, floorPower, unitScale, Rat.cast_one, one_mul]
    apply (div_le_iff₀ (by norm_num : 0 < (1 / 2 : ℝ))).mpr
    nlinarith only [zCap, zSq]
  · intro i
    fin_cases i <;>
      norm_num [exactPowers, singleton, Endpoints.allows, rise, heat, unitScale, denominator, zSq]
  · simpa only [exactPowers, heat, unitScale, Rat.cast_one, one_mul] using zSq

/-- A fit with rational normalized drop would make the square root of two rational. -/
theorem exactPowers_no_rational_drop {a b : ℝ} (q : ℚ) (domain : Domain a (q : ℝ)) :
    ¬ exactPowers.Fits a (q : ℝ) b := by
  intro fit
  have qSq := (exactPowers_forced domain fit).2.1
  have scaledSq : (4 * (q : ℝ)) ^ 2 = 2 := by nlinarith only [qSq]
  have sqrtTwo := Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) domain.nonnegativeDrop)
  rw [scaledSq] at sqrtTwo
  exact irrational_sqrt_two ⟨4 * q, by simpa only [Rat.cast_mul, Rat.cast_ofNat] using sqrtTwo.symm⟩

/-- Exact total powers at edits zero, one and two. -/
def zeroCompliance : Transcript 2 where
  scale := unitScale
  reading := ![singleton 0 1 (by norm_num), singleton 1 2 (by norm_num),
    singleton 2 3 (by norm_num)]
  baseline := rfl
  edited := by decide +kernel

private def zeroPair (a z : ℝ) (i j : Fin 3) : ℝ :=
  pairResidual zeroCompliance.scale a z (zeroCompliance.reading i) (zeroCompliance.reading j)

/-- The two closed residuals and the strict compliance guard cancel exactly. -/
theorem zeroCompliance_combination (a z : ℝ) :
    2 * zeroPair a z 0 1 + zeroPair a z 2 0 + 2 * (-a) = 0 := by
  norm_num [zeroPair, zeroCompliance, singleton, pairResidual, denominator, heat, unitScale,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

/-- Positive compliance makes the weighted sum strictly negative, excluding a real fit. -/
theorem zeroCompliance_no_real_fit {a z b : ℝ} (domain : Domain a z) :
    ¬ zeroCompliance.Fits a z b := by
  intro fit
  have projected := (zeroCompliance.projected_iff domain).mpr ⟨b, fit⟩
  have h01 : zeroPair a z 0 1 ≤ 0 := projected.1 0 1
  have h20 : zeroPair a z 2 0 ≤ 0 := projected.1 2 0
  linarith only [h01, h20, domain.positiveCompliance, zeroCompliance_combination a z]

/-- Closing the strict compliance guard would admit this projected boundary point. -/
theorem zeroCompliance_projected_boundary :
    zeroCompliance.Projected 0 1 ∧ ¬ Domain 0 1 := by
  refine ⟨⟨?_, ?_⟩, fun domain => (lt_irrefl (0 : ℝ)) domain.positiveCompliance⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [zeroCompliance, singleton, Endpoints.allows, Endpoints.pair, pairResidual,
        denominator, heat, unitScale]
  · intro j
    fin_cases j <;>
      norm_num [zeroCompliance, singleton, Endpoints.allows, floorResidual, denominator, heat,
        unitScale]

/-- Flipping the probe's lower tag leaves its upper endpoint closed. -/
def contact (lowerTag : Endpoints) : Transcript 1 where
  scale := unitScale
  reading := ![singleton 0 1 (by norm_num), {
    change := 2
    positiveReplacement := by norm_num
    lower := 17 / 16
    upper := 17 / 16 + 1 / 2 ^ 52
    lowerTag := lowerTag
    upperTag := .closed
    nonempty := by cases lowerTag <;> norm_num [Endpoints.pair, Endpoints.allows] }]
  baseline := rfl
  edited := by
    intro i
    fin_cases i
    exact (by norm_num : (2 : ℚ) ≠ 0)

/-- The exact lower contact satisfies the closed band and violates the open band. -/
theorem contact_fixed_point :
    Domain (1 / 2) (1 / 4) ∧ (contact .closed).Fits (1 / 2) (1 / 4) 1 ∧
      ¬ (contact .openInterval).Fits (1 / 2) (1 / 4) 1 := by
  refine ⟨by constructor <;> norm_num, ⟨?_, ?_⟩, ?_⟩
  · norm_num [contact, floorPower, unitScale]
  · intro i
    fin_cases i <;> norm_num [contact, singleton, Endpoints.allows, rise, denominator, heat, unitScale]
  · intro fit
    have lower := (fit.2 1).1
    norm_num [contact, Endpoints.allows, rise, denominator, heat, unitScale] at lower

/-- The independently open lower endpoint still allows a nearby exact real fit. -/
theorem contact_open_fit :
    let z := (1 / 4 + 1 / 2 ^ 54 : ℝ)
    Domain (1 / 2) z ∧ (contact .openInterval).Fits (1 / 2) z 1 := by
  dsimp only
  refine ⟨by constructor <;> norm_num, ⟨?_, ?_⟩⟩
  · norm_num [contact, floorPower, unitScale]
  · intro i
    fin_cases i <;> norm_num [contact, singleton, Endpoints.allows, rise, denominator, heat, unitScale]

end Max.BranchHeatRealProjection.Controls
