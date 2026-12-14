import Navier.Semantics.FreeSurfaceExposureCovarianceWindow
import Mathlib.Analysis.Real.Pi.Bounds

/-! Wave contact on actual rectangle window means. On the half period
`[-π/2, π/2]²`, `r = A sin X` and `s = ± A sin 2X` have the same `v`, `t`, full-torus means
and energies, yet at `A = 1/20`, `eps = 1/500` one sign violates and the other accepts.
Only `3 < π < 4` is used. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions

open MeasureTheory Set FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
  FreeSurfaceExposureCovariance

set_option autoImplicit false

noncomputable section

local notation "π" => Real.pi

def halfPeriod : Rectangle where
  lower := ![-(π / 2), -(π / 2)]
  upper := ![π / 2, π / 2]
  positive i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]

def quarterPeriod : Rectangle where
  lower := ![-(π / 4), -(π / 4)]
  upper := ![π / 4, π / 4]
  positive i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]

def shiftedHalfPeriod : Rectangle where
  lower := ![π / 2, π / 2]
  upper := ![3 * π / 2, 3 * π / 2]
  positive i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]

def torus : Rectangle where
  lower := 0
  upper := ![2 * π, 2 * π]
  positive i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]

theorem inv_pi_bounds : 1 / 4 < π⁻¹ ∧ π⁻¹ < 1 / 3 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_four
  rw [inv_eq_one_div, div_lt_div_iff₀ (by norm_num) Real.pi_pos,
    div_lt_div_iff₀ Real.pi_pos (by norm_num)]
  constructor <;> linarith

/-! ### Window values of `cos(k x)` and `sin(k x)` -/

theorem sin_three_half_pi : Real.sin (π / 2 + π) = -1 := by
  rw [Real.sin_add_pi, Real.sin_pi_div_two]

theorem half_cos_one : cosWindow 1 (-(π / 2)) (π / 2) = 2 * π⁻¹ := by
  rw [cosWindow_nonzero 1 (by norm_num)]
  simp only [Int.cast_one, one_mul, mul_one, Real.sin_neg, Real.sin_pi_div_two]
  field_simp

theorem half_cos_two : cosWindow 2 (-(π / 2)) (π / 2) = 0 := by
  rw [cosWindow_nonzero 2 (by norm_num)]
  have h : ((2 : ℤ) : ℝ) * (π / 2) = π := by push_cast; ring
  rw [mul_neg, h, Real.sin_neg, Real.sin_pi]
  simp

theorem half_cos_three : cosWindow 3 (-(π / 2)) (π / 2) = -(2 / 3) * π⁻¹ := by
  rw [cosWindow_nonzero 3 (by norm_num)]
  have h : ((3 : ℤ) : ℝ) * (π / 2) = π / 2 + π := by push_cast; ring
  rw [mul_neg, h, Real.sin_neg, sin_three_half_pi]
  field_simp
  ring

theorem half_cos_four : cosWindow 4 (-(π / 2)) (π / 2) = 0 := by
  rw [cosWindow_nonzero 4 (by norm_num)]
  have h : ((4 : ℤ) : ℝ) * (π / 2) = ((2 : ℤ) : ℝ) * π := by push_cast; ring
  rw [mul_neg, h, Real.sin_neg, Real.sin_int_mul_pi]
  simp

theorem quarter_cos_two : cosWindow 2 (-(π / 4)) (π / 4) = 2 * π⁻¹ := by
  rw [cosWindow_nonzero 2 (by norm_num)]
  have h : ((2 : ℤ) : ℝ) * (π / 4) = π / 2 := by push_cast; ring
  rw [mul_neg, h, Real.sin_neg, Real.sin_pi_div_two]
  field_simp
  ring

theorem quarter_cos_four : cosWindow 4 (-(π / 4)) (π / 4) = 0 := by
  rw [cosWindow_nonzero 4 (by norm_num)]
  have h : ((4 : ℤ) : ℝ) * (π / 4) = π := by push_cast; ring
  rw [mul_neg, h, Real.sin_neg, Real.sin_pi]
  simp

theorem quarter_cos_six : cosWindow 6 (-(π / 4)) (π / 4) = -(2 / 3) * π⁻¹ := by
  rw [cosWindow_nonzero 6 (by norm_num)]
  have h : ((6 : ℤ) : ℝ) * (π / 4) = π / 2 + π := by push_cast; ring
  rw [mul_neg, h, Real.sin_neg, sin_three_half_pi]
  field_simp
  ring

theorem shifted_cos_one : cosWindow 1 (π / 2) (3 * π / 2) = -2 * π⁻¹ := by
  rw [cosWindow_nonzero 1 (by norm_num)]
  have h : ((1 : ℤ) : ℝ) * (3 * π / 2) = π / 2 + π := by push_cast; ring
  rw [h, Int.cast_one, one_mul, sin_three_half_pi, Real.sin_pi_div_two]
  field_simp
  ring

theorem shifted_cos_two : cosWindow 2 (π / 2) (3 * π / 2) = 0 := by
  rw [cosWindow_nonzero 2 (by norm_num)]
  have h1 : ((2 : ℤ) : ℝ) * (3 * π / 2) = ((3 : ℤ) : ℝ) * π := by push_cast; ring
  have h2 : ((2 : ℤ) : ℝ) * (π / 2) = ((1 : ℤ) : ℝ) * π := by push_cast; ring
  rw [h1, h2, Real.sin_int_mul_pi, Real.sin_int_mul_pi]
  simp

theorem shifted_cos_three : cosWindow 3 (π / 2) (3 * π / 2) = (2 / 3) * π⁻¹ := by
  rw [cosWindow_nonzero 3 (by norm_num)]
  have h1 : ((3 : ℤ) : ℝ) * (3 * π / 2) = π / 2 + ((2 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  have h2 : ((3 : ℤ) : ℝ) * (π / 2) = π / 2 + π := by push_cast; ring
  rw [h1, h2, Real.sin_add_int_mul_two_pi, sin_three_half_pi, Real.sin_pi_div_two]
  field_simp
  ring

theorem shifted_cos_four : cosWindow 4 (π / 2) (3 * π / 2) = 0 := by
  rw [cosWindow_nonzero 4 (by norm_num)]
  have h1 : ((4 : ℤ) : ℝ) * (3 * π / 2) = ((6 : ℤ) : ℝ) * π := by push_cast; ring
  have h2 : ((4 : ℤ) : ℝ) * (π / 2) = ((2 : ℤ) : ℝ) * π := by push_cast; ring
  rw [h1, h2, Real.sin_int_mul_pi, Real.sin_int_mul_pi]
  simp

theorem shifted_sin_one : sinWindow 1 (π / 2) (3 * π / 2) = 0 := by
  rw [sinWindow_nonzero 1 (by norm_num)]
  have h : ((1 : ℤ) : ℝ) * (3 * π / 2) = π / 2 + π := by push_cast; ring
  rw [h, Int.cast_one, one_mul, Real.cos_add_pi, Real.cos_pi_div_two]
  simp

theorem shifted_sin_two : sinWindow 2 (π / 2) (3 * π / 2) = 0 := by
  rw [sinWindow_nonzero 2 (by norm_num)]
  have h1 : ((2 : ℤ) : ℝ) * (3 * π / 2) = π + 2 * π := by push_cast; ring
  have h2 : ((2 : ℤ) : ℝ) * (π / 2) = π := by push_cast; ring
  rw [h1, h2, Real.cos_add_two_pi]
  simp

/-! ### The half-period phase flip (S2 wave form, S8 half-torus shift) -/

/-- Retained `A sin X` and omitted `σ A sin 2X`. -/
def retainedWave (A : ℝ) : Horizontal → ℝ := lift (sinProfile A 1)

def omittedWave (σ A : ℝ) : Horizontal → ℝ := lift (sinProfile (σ * A) 2)

theorem half_energies (σ A : ℝ) :
    windowCov halfPeriod (retainedWave A) (retainedWave A) = A ^ 2 / 2 ∧
      windowCov halfPeriod (omittedWave σ A) (omittedWave σ A) = σ ^ 2 * A ^ 2 / 2 := by
  have hab : halfPeriod.lower 0 < halfPeriod.upper 0 := halfPeriod.positive 0
  have lo : halfPeriod.lower 0 = -(π / 2) := rfl
  have hi : halfPeriod.upper 0 = π / 2 := rfl
  have h0 : cosWindow 0 (-(π / 2)) (π / 2) = 1 := cosWindow_zero (by rw [← lo, ← hi]; exact hab)
  simp only [retainedWave, omittedWave]
  rw [windowCov_lift, windowCov_lift, lineCov_sinProfile hab, lineCov_sinProfile hab, lo, hi]
  simp only [sinWindow_symm, mul_zero, sub_zero]
  rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    show (2 : ℤ) - 2 = 0 by norm_num, show (2 : ℤ) + 2 = 4 by norm_num, h0, half_cos_two,
    half_cos_four]
  constructor <;> ring

theorem half_cross (σ A : ℝ) :
    windowCov halfPeriod (retainedWave A) (omittedWave σ A) = (4 / 3) * σ * A ^ 2 * π⁻¹ := by
  have hab : halfPeriod.lower 0 < halfPeriod.upper 0 := halfPeriod.positive 0
  simp only [retainedWave, omittedWave, windowCov_lift, lineCov_sinProfile hab]
  simp only [halfPeriod, Matrix.cons_val_zero, sinWindow_symm]
  rw [show (1 : ℤ) - 2 = -1 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, cosWindow_neg,
    half_cos_one, half_cos_three]
  ring

theorem half_change (σ A : ℝ) :
    windowChange halfPeriod (retainedWave A) (omittedWave σ A) =
      (8 / 3) * σ * A ^ 2 * π⁻¹ + σ ^ 2 * A ^ 2 / 2 := by
  rw [windowChange, half_cross, (half_energies σ A).2]
  ring

/-- The full-torus cancellation `m = 0`, with zero means and energies `A²/2`, `σ² A²/2`. -/
theorem torus_moments (σ A : ℝ) :
    torus.mean (retainedWave A) = 0 ∧ torus.mean (omittedWave σ A) = 0 ∧
      windowCov torus (retainedWave A) (omittedWave σ A) = 0 ∧
      windowCov torus (retainedWave A) (retainedWave A) = A ^ 2 / 2 ∧
      windowCov torus (omittedWave σ A) (omittedWave σ A) = σ ^ 2 * A ^ 2 / 2 := by
  have hab : torus.lower 0 < torus.upper 0 := torus.positive 0
  have lo : torus.lower 0 = 0 := rfl
  have hi : torus.upper 0 = 2 * π := rfl
  have h0 : cosWindow 0 0 (2 * π) = 1 := cosWindow_zero (by rw [← lo, ← hi]; exact hab)
  simp only [retainedWave, omittedWave]
  rw [mean_lift, mean_lift, windowCov_lift, windowCov_lift, windowCov_lift,
    lineCov_sinProfile hab, lineCov_sinProfile hab, lineCov_sinProfile hab, lineMean_sinProfile,
    lineMean_sinProfile, lo, hi]
  simp only [sinWindow_period, mul_zero, sub_zero]
  rw [show (1 : ℤ) - 2 = -1 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num,
    show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    show (2 : ℤ) - 2 = 0 by norm_num, show (2 : ℤ) + 2 = 4 by norm_num, cosWindow_neg,
    cosWindow_period 1 (by norm_num), cosWindow_period 3 (by norm_num),
    cosWindow_period 2 (by norm_num), cosWindow_period 4 (by norm_num), h0]
  exact ⟨trivial, trivial, by ring, by ring, by ring⟩

theorem half_period_verdicts :
    verdict (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20)))
        (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20))) (1 / 500) =
        .violation ∧
      verdict (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave (-1) (1 / 20)))
        (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave (-1) (1 / 20))) (1 / 500) =
        .accept := by
  obtain ⟨h4, h3⟩ := inv_pi_bounds
  rw [half_change, half_change]
  constructor
  · exact verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inr (by nlinarith)⟩
  · exact verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by nlinarith, by nlinarith⟩

/-- S2, wave form: equal window `v`, `t`, equal torus moments, opposite verdicts. -/
theorem wave_verdict_is_not_function_of_energies :
    windowCov halfPeriod (omittedWave 1 (1 / 20)) (omittedWave 1 (1 / 20)) =
        windowCov halfPeriod (omittedWave (-1) (1 / 20)) (omittedWave (-1) (1 / 20)) ∧
      windowCov torus (retainedWave (1 / 20)) (omittedWave 1 (1 / 20)) =
        windowCov torus (retainedWave (1 / 20)) (omittedWave (-1) (1 / 20)) ∧
      windowCov torus (omittedWave 1 (1 / 20)) (omittedWave 1 (1 / 20)) =
        windowCov torus (omittedWave (-1) (1 / 20)) (omittedWave (-1) (1 / 20)) ∧
      torus.mean (omittedWave 1 (1 / 20)) = torus.mean (omittedWave (-1) (1 / 20)) ∧
      verdict (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20)))
          (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20))) (1 / 500) ≠
        verdict (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave (-1) (1 / 20)))
          (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave (-1) (1 / 20))) (1 / 500) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(half_energies 1 _).2, (half_energies (-1) _).2]
    norm_num
  · rw [(torus_moments 1 _).2.2.1, (torus_moments (-1) _).2.2.1]
  · rw [(torus_moments 1 _).2.2.2.2, (torus_moments (-1) _).2.2.2.2]
    norm_num
  · rw [(torus_moments 1 _).2.1, (torus_moments (-1) _).2.1]
  · rw [half_period_verdicts.1, half_period_verdicts.2]
    exact fun h => Verdict.noConfusion h

/-- S8: the half-torus shift of the window flips the cross moment and the verdict. -/
theorem shifted_change (A : ℝ) :
    windowChange shiftedHalfPeriod (retainedWave A) (omittedWave 1 A) =
      -(8 / 3) * A ^ 2 * π⁻¹ + A ^ 2 / 2 := by
  have hab : shiftedHalfPeriod.lower 0 < shiftedHalfPeriod.upper 0 := shiftedHalfPeriod.positive 0
  have lo : shiftedHalfPeriod.lower 0 = π / 2 := rfl
  have hi : shiftedHalfPeriod.upper 0 = 3 * π / 2 := rfl
  have h0 : cosWindow 0 (π / 2) (3 * π / 2) = 1 := cosWindow_zero (by rw [← lo, ← hi]; exact hab)
  simp only [retainedWave, omittedWave]
  rw [windowChange_lift, lineChange, lineCov_sinProfile hab, lineCov_sinProfile hab, lo, hi,
    show (1 : ℤ) - 2 = -1 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, cosWindow_neg,
    show (2 : ℤ) - 2 = 0 by norm_num, show (2 : ℤ) + 2 = 4 by norm_num, h0, shifted_cos_one,
    shifted_cos_three, shifted_cos_four, shifted_sin_one, shifted_sin_two]
  ring

theorem window_reuse_is_not_sound :
    verdict (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20)))
        (windowChange halfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20))) (1 / 500) =
        .violation ∧
      verdict (windowChange shiftedHalfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20)))
        (windowChange shiftedHalfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20)))
        (1 / 500) = .accept := by
  obtain ⟨h4, h3⟩ := inv_pi_bounds
  refine ⟨half_period_verdicts.1, ?_⟩
  rw [shifted_change]
  exact verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by nlinarith, by nlinarith⟩

/-! ### S1, trigonometric form: `sin 3X` against `-sin X` on `[-π/4, π/4]` -/

theorem s1_trig_torus_orthogonal :
    torus.mean (lift (sinProfile 1 3)) = 0 ∧ torus.mean (lift (sinProfile (-1) 1)) = 0 ∧
      torus.mean (fun x => lift (sinProfile 1 3) x * lift (sinProfile (-1) 1) x) = 0 := by
  have hab : torus.lower 0 < torus.upper 0 := torus.positive 0
  have lo : torus.lower 0 = 0 := rfl
  have hi : torus.upper 0 = 2 * π := rfl
  have hp : (fun x => lift (sinProfile 1 3) x * lift (sinProfile (-1) 1) x) =
      lift (fun u => sinProfile 1 3 u * sinProfile (-1) 1 u) := rfl
  rw [hp, mean_lift, mean_lift, mean_lift, lineMean_sinProfile_mul hab, lineMean_sinProfile,
    lineMean_sinProfile, lo, hi, sinWindow_period, sinWindow_period,
    show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num,
    cosWindow_period _ (by norm_num), cosWindow_period _ (by norm_num)]
  norm_num

theorem s1_trig_window_change :
    windowChange quarterPeriod (lift (sinProfile 1 3)) (lift (sinProfile (-1) 1)) =
      1 / 2 - 3 * π⁻¹ := by
  have hab : quarterPeriod.lower 0 < quarterPeriod.upper 0 := quarterPeriod.positive 0
  have lo : quarterPeriod.lower 0 = -(π / 4) := rfl
  have hi : quarterPeriod.upper 0 = π / 4 := rfl
  rw [windowChange_lift, lineChange, lineCov_sinProfile hab, lineCov_sinProfile hab, lo, hi,
    sinWindow_symm, sinWindow_symm, show (3 : ℤ) - 1 = 2 by norm_num,
    show (3 : ℤ) + 1 = 4 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
    show (1 : ℤ) + 1 = 2 by norm_num, cosWindow_zero (by rw [← lo, ← hi]; exact hab),
    quarter_cos_two, quarter_cos_four]
  ring

theorem trig_torus_orthogonality_is_not_window_nonnegativity :
    ¬ ∀ r s : ℝ → ℝ, torus.mean (lift r) = 0 → torus.mean (lift s) = 0 →
      torus.mean (fun x => lift r x * lift s x) = 0 →
      0 ≤ windowChange quarterPeriod (lift r) (lift s) := by
  intro h
  obtain ⟨hr, hs, hrs⟩ := s1_trig_torus_orthogonal
  have := h _ _ hr hs hrs
  rw [s1_trig_window_change] at this
  obtain ⟨h4, _⟩ := inv_pi_bounds
  linarith

/-! ### Continuous fields are sources; arbitrary fields are not -/

theorem wave_fields_continuous (σ A : ℝ) :
    Continuous (retainedWave A) ∧ Continuous (omittedWave σ A) :=
  ⟨(sinProfile_continuous _ _).comp (continuous_apply 0),
    (sinProfile_continuous _ _).comp (continuous_apply 0)⟩

/-- On every window the wave moments above are an admissible triple and `windowChange` is the
change of a variance: the premise of the verdicts is discharged, not assumed. -/
theorem wave_windows_are_sources (R : Rectangle) (σ A : ℝ) :
    Admissible (windowCov R (retainedWave A) (retainedWave A))
        (windowCov R (omittedWave σ A) (omittedWave σ A))
        (windowCov R (retainedWave A) (omittedWave σ A)) ∧
      windowChange R (retainedWave A) (omittedWave σ A) =
        windowCov R (retainedWave A + omittedWave σ A) (retainedWave A + omittedWave σ A) -
          windowCov R (retainedWave A) (retainedWave A) :=
  ⟨windowCov_admissible R (wave_fields_continuous σ A).1 (wave_fields_continuous σ A).2,
    (windowChange_eq R (wave_fields_continuous σ A).1 (wave_fields_continuous σ A).2).symm⟩

theorem trig_windows_are_sources (R : Rectangle) :
    Admissible (windowCov R (lift (sinProfile 1 3)) (lift (sinProfile 1 3)))
        (windowCov R (lift (sinProfile (-1) 1)) (lift (sinProfile (-1) 1)))
        (windowCov R (lift (sinProfile 1 3)) (lift (sinProfile (-1) 1))) ∧
      windowChange R (lift (sinProfile 1 3)) (lift (sinProfile (-1) 1)) =
        windowCov R (lift (sinProfile 1 3) + lift (sinProfile (-1) 1))
          (lift (sinProfile 1 3) + lift (sinProfile (-1) 1)) -
          windowCov R (lift (sinProfile 1 3)) (lift (sinProfile 1 3)) := by
  have h1 : Continuous (lift (sinProfile 1 3)) := (sinProfile_continuous _ _).comp (continuous_apply 0)
  have h2 : Continuous (lift (sinProfile (-1) 1)) :=
    (sinProfile_continuous _ _).comp (continuous_apply 0)
  exact ⟨windowCov_admissible R h1 h2, (windowChange_eq R h1 h2).symm⟩

def unitSquare : Rectangle where
  lower := 0
  upper := ![1, 1]
  positive i := by fin_cases i <;> simp

/-- `s = x₀^(-1/2)`, which is `0` at the boundary since `0 ^ (-1/2) = 0`. -/
def inverseRootField : Horizontal → ℝ := lift fun u => u ^ (-(1 / 2) : ℝ)

theorem inverse_root_mean : unitSquare.mean inverseRootField = 2 := by
  have lo : unitSquare.lower 0 = 0 := rfl
  have hi : unitSquare.upper 0 = 1 := rfl
  rw [inverseRootField, mean_lift, lo, hi, lineMean, integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

theorem inverse_root_square_not_integrable :
    ¬ IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ) * u ^ (-(1 / 2) : ℝ)) volume 0 1 := by
  intro h
  have heq : EqOn (fun u : ℝ => u ^ (-(1 / 2) : ℝ) * u ^ (-(1 / 2) : ℝ)) (fun u => u⁻¹)
      (Set.uIoc 0 1) := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    simp only
    rw [← Real.rpow_add hu.1, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hinv := (intervalIntegrable_congr heq).mp h
  rw [intervalIntegrable_inv_iff] at hinv
  rcases hinv with h1 | h1
  · norm_num at h1
  · exact h1 Set.left_mem_uIcc

/-- Lean's integral reports `0` for the second moment of `s`, which is not integrable. -/
theorem inverse_root_second_moment :
    unitSquare.mean (fun x => inverseRootField x * inverseRootField x) = 0 := by
  have hl : (fun x => inverseRootField x * inverseRootField x) =
      lift (fun u => u ^ (-(1 / 2) : ℝ) * u ^ (-(1 / 2) : ℝ)) := rfl
  have lo : unitSquare.lower 0 = 0 := rfl
  have hi : unitSquare.upper 0 = 1 := rfl
  rw [hl, mean_lift, lo, hi, lineMean,
    intervalIntegral.integral_undef inverse_root_square_not_integrable, mul_zero]

/-- With the zero retained field the raw change is `-4`, and the reported variance of `s` is `-4`. -/
theorem inverse_root_change :
    windowCov unitSquare inverseRootField inverseRootField = -4 ∧
      windowChange unitSquare (fun _ => 0) inverseRootField = -4 ∧
      verdict (-4) (-4) 1 = .violation := by
  have hc : windowCov unitSquare inverseRootField inverseRootField = -4 := by
    rw [windowCov, inverse_root_second_moment, inverse_root_mean]; norm_num
  have hz : windowCov unitSquare (fun _ => 0) inverseRootField = 0 := by
    simp only [windowCov, zero_mul, unitSquare.mean_const]
    ring
  refine ⟨hc, by rw [windowChange, hz, hc]; norm_num, ?_⟩
  exact verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inl (by norm_num)⟩

/-- Refuted: the window moments of an arbitrary field form an admissible triple. -/
theorem arbitrary_field_window_moments_are_not_admissible :
    ¬ ∀ (R : Rectangle) (r s : Horizontal → ℝ),
      Admissible (windowCov R r r) (windowCov R s s) (windowCov R r s) := by
  intro h
  have := (h unitSquare (fun _ => 0) inverseRootField).omitted
  rw [inverse_root_change.1] at this
  norm_num at this

theorem inverse_root_integrable : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

/-- `(1 + s)^2` is not integrable: otherwise `s^2 = (1 + s)^2 - 1 - 2 s` would be. -/
theorem shifted_square_not_integrable :
    ¬ IntervalIntegrable
      (fun u : ℝ => (1 + u ^ (-(1 / 2) : ℝ)) * (1 + u ^ (-(1 / 2) : ℝ))) volume 0 1 := by
  intro h
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hs := (h.sub h1).sub (inverse_root_integrable.const_mul 2)
  apply inverse_root_square_not_integrable
  have hfun : (fun u : ℝ => (1 + u ^ (-(1 / 2) : ℝ)) * (1 + u ^ (-(1 / 2) : ℝ)) - 1 -
      2 * u ^ (-(1 / 2) : ℝ)) = fun u : ℝ => u ^ (-(1 / 2) : ℝ) * u ^ (-(1 / 2) : ℝ) := by
    funext u; ring
  rw [← hfun]
  exact hs

def oneField : Horizontal → ℝ := fun _ => 1

/-- With the retained field `1`: `E(1 + s) = 3`, the reported `E[(1 + s)^2]` is `0`, so the
difference of the two `windowCov` values is `-9 - 0`, while the raw change is `-4`. -/
theorem shifted_inverse_root_values :
    unitSquare.mean (oneField + inverseRootField) = 3 ∧
      unitSquare.mean (fun x => (oneField + inverseRootField) x *
        (oneField + inverseRootField) x) = 0 ∧
      windowCov unitSquare (oneField + inverseRootField) (oneField + inverseRootField) -
        windowCov unitSquare oneField oneField = -9 ∧
      windowChange unitSquare oneField inverseRootField = -4 := by
  have lo : unitSquare.lower 0 = 0 := rfl
  have hi : unitSquare.upper 0 = 1 := rfl
  have hsum : oneField + inverseRootField = lift (fun u => 1 + u ^ (-(1 / 2) : ℝ)) := rfl
  have hmean : unitSquare.mean (oneField + inverseRootField) = 3 := by
    rw [hsum, mean_lift, lo, hi, lineMean,
      intervalIntegral.integral_add intervalIntegrable_const inverse_root_integrable,
      intervalIntegral.integral_const, integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  have hsq : (fun x => (oneField + inverseRootField) x * (oneField + inverseRootField) x) =
      lift (fun u => (1 + u ^ (-(1 / 2) : ℝ)) * (1 + u ^ (-(1 / 2) : ℝ))) := rfl
  have hsecond : unitSquare.mean (fun x => (oneField + inverseRootField) x *
      (oneField + inverseRootField) x) = 0 := by
    rw [hsq, mean_lift, lo, hi, lineMean,
      intervalIntegral.integral_undef shifted_square_not_integrable, mul_zero]
  have hm1 : unitSquare.mean oneField = 1 := unitSquare.mean_const 1
  have hone : windowCov unitSquare oneField oneField = 0 := by
    rw [windowCov, hm1, show (fun x => oneField x * oneField x) = fun _ => (1 : ℝ) by
      funext x; simp [oneField], unitSquare.mean_const]
    ring
  have hcross : windowCov unitSquare oneField inverseRootField = 0 := by
    rw [windowCov, hm1, inverse_root_mean, show (fun x => oneField x * inverseRootField x) =
      inverseRootField by funext x; simp [oneField], inverse_root_mean]
    ring
  refine ⟨hmean, hsecond, ?_, ?_⟩
  · rw [hone, windowCov, hsecond, hmean]; norm_num
  · rw [windowChange, hcross, inverse_root_change.1]; norm_num

/-- Refuted: `windowChange_eq` without its continuity premises. -/
theorem window_change_identity_needs_integrability :
    ¬ ∀ (R : Rectangle) (r s : Horizontal → ℝ),
      windowCov R (r + s) (r + s) - windowCov R r r = windowChange R r s := by
  intro h
  have := h unitSquare oneField inverseRootField
  rw [shifted_inverse_root_values.2.2.1, shifted_inverse_root_values.2.2.2] at this
  norm_num at this

end
end Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inv_pi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inv_pi_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.sin_three_half_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.sin_three_half_pi

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cos_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cos_one

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cos_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cos_two

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cos_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cos_three

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cos_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cos_four

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.quarter_cos_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.quarter_cos_two

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.quarter_cos_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.quarter_cos_four

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.quarter_cos_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.quarter_cos_six

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_cos_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_cos_one

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_cos_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_cos_two

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_cos_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_cos_three

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_cos_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_cos_four

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_sin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_sin_one

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_sin_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_sin_two

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_energies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_energies

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.torus_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.torus_moments

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_period_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.half_period_verdicts

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.wave_verdict_is_not_function_of_energies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.wave_verdict_is_not_function_of_energies

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.window_reuse_is_not_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.window_reuse_is_not_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.s1_trig_torus_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.s1_trig_torus_orthogonal

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.s1_trig_window_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.s1_trig_window_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.trig_torus_orthogonality_is_not_window_nonnegativity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.trig_torus_orthogonality_is_not_window_nonnegativity

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.wave_fields_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.wave_fields_continuous

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.wave_windows_are_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.wave_windows_are_sources

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.trig_windows_are_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.trig_windows_are_sources

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_mean

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_square_not_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_square_not_integrable

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_second_moment

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.arbitrary_field_window_moments_are_not_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.arbitrary_field_window_moments_are_not_admissible

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.inverse_root_integrable

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_square_not_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_square_not_integrable

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_inverse_root_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.shifted_inverse_root_values

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.window_change_identity_needs_integrability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions.window_change_identity_needs_integrability
