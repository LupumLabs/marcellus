import Max.Fracture.FrozenPatchNoisyProbeCertificates

/-! # Original-record zero exposures and restricted noisy heat bounds

A zero exposure applies to every finite patch fitting the original record.
Every atom of positive conductance lies at a zero of its affine row, and
each nonzero coefficient forces the corresponding original read to its
adverse endpoint. Restricted bounds still use the original raw error box.
-/

namespace Max.FrozenPatchNoisyEndpoint

open FrozenPatchNoisyProbeCertificates
open scoped BigOperators
set_option autoImplicit false

noncomputable section

/-- One constant and one real coefficient per original raw read. -/
structure AffineRow (record : Record) where
  constant : ℝ
  coefficient : Fin record.reads.size → ℝ

namespace AffineRow

variable {record : Record}

def eval (row : AffineRow record) (x : ℝ) : ℝ :=
  row.constant + ∑ j, row.coefficient j * kernel (record.readAt j) x

/-- The affine integral evaluated on a supplied vector of original reads. -/
def rawValue (row : AffineRow record) (reads : Fin record.reads.size → ℝ) : ℝ :=
  row.constant * record.mass + ∑ j, row.coefficient j * reads j

def center (row : AffineRow record) : ℝ :=
  row.rawValue fun j => (record.readAt j).observed

def debit (row : AffineRow record) : ℝ :=
  ∑ j, (record.readAt j).radius * |row.coefficient j|

def upperValue (row : AffineRow record) : ℝ :=
  row.center + row.debit

def lowerValue (row : AffineRow record) : ℝ :=
  row.center - row.debit

variable {ι : Type*} [Fintype ι]

def integral (row : AffineRow record) (drive conductance : ι → ℝ) : ℝ :=
  ∑ i, conductance i * row.eval (drive i)

theorem integral_eq {drive conductance : ι → ℝ} (row : AffineRow record)
    (fits : Fits record drive conductance) :
    row.integral drive conductance =
      row.rawValue (fun j => prediction (record.readAt j) drive conductance) := by
  simp only [integral, eval, rawValue, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    fits.mass, Finset.mul_sum, prediction]
  rw [Finset.sum_comm]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem rawValue_error (row : AffineRow record) {values : Fin record.reads.size → ℝ}
    (bounded : ∀ j, |values j - (record.readAt j).observed| ≤
      ((record.readAt j).radius : ℝ)) :
    |row.rawValue values - row.center| ≤ row.debit := by
  rw [center, rawValue, rawValue, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact FiniteProbeRecovery.abs_dot_le_debit row.coefficient
    (FiniteProbeRecovery.mem_errorBox.mpr bounded)

theorem integral_bounds {drive conductance : ι → ℝ} (row : AffineRow record)
    (fits : Fits record drive conductance) :
    row.lowerValue ≤ row.integral drive conductance ∧
      row.integral drive conductance ≤ row.upperValue := by
  rw [row.integral_eq fits]
  have error := abs_le.mp (row.rawValue_error fits.bounded)
  constructor <;> simp only [lowerValue, upperValue] <;> linarith only [error.1, error.2]

def ofMultipliers (m : Multipliers record) : AffineRow record :=
  ⟨m.constant, fun j => m.coefficient j⟩

@[simp] theorem ofMultipliers_eval (m : Multipliers record) (x : ℝ) :
    (ofMultipliers m).eval x = affineAt record m x :=
  (affineAt_eq record m x).symm

@[simp] theorem ofMultipliers_upperValue (m : Multipliers record) :
    (ofMultipliers m).upperValue =
      ((FrozenPatchNoisyProbeCertificates.center record m +
        FrozenPatchNoisyProbeCertificates.debit record m : ℚ) : ℝ) := by
  unfold ofMultipliers upperValue center rawValue debit
    FrozenPatchNoisyProbeCertificates.center FrozenPatchNoisyProbeCertificates.debit
  push_cast
  rfl

@[simp] theorem ofMultipliers_lowerValue (m : Multipliers record) :
    (ofMultipliers m).lowerValue =
      ((FrozenPatchNoisyProbeCertificates.center record m -
        FrozenPatchNoisyProbeCertificates.debit record m : ℚ) : ℝ) := by
  unfold ofMultipliers lowerValue center rawValue debit
    FrozenPatchNoisyProbeCertificates.center FrozenPatchNoisyProbeCertificates.debit
  push_cast
  rfl

end AffineRow

/-- Original-record evidence. Its premises make no reference to any target
slice or submitted compatible state. -/
structure ZeroExposure {record : Record} (row : AffineRow record) : Prop where
  nonnegative : ∀ x : ℝ, Allowed (record.floor : ℝ) x → 0 ≤ row.eval x
  upper_zero : row.upperValue = 0

theorem checkExposure_zeroExposure {budget : ReplayBudget} {record : Record}
    {certificate : Certificate record} (ok : checkExposure budget record certificate = .ok ()) :
    ZeroExposure (AffineRow.ofMultipliers certificate.multipliers) := by
  obtain ⟨zero, pointwise⟩ := checkExposure_sound ok
  refine ⟨?_, ?_⟩
  · simpa only [AffineRow.ofMultipliers_eval] using pointwise
  · rw [AffineRow.ofMultipliers_upperValue, zero, Rat.cast_zero]

namespace ZeroExposure

variable {record : Record} {row bound : AffineRow record} {retained : Set ℝ}
variable {ι : Type*} [Fintype ι] {drive conductance : ι → ℝ}

theorem integral_eq_zero (exposure : ZeroExposure row) (fits : Fits record drive conductance) :
    row.integral drive conductance = 0 := by
  refine le_antisymm ((row.integral_bounds fits).2.trans_eq exposure.upper_zero) ?_
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (fits.nonnegative i) (exposure.nonnegative _ (fits.support i))

theorem contact (exposure : ZeroExposure row) (fits : Fits record drive conductance)
    (i : ι) (positive : 0 < conductance i) : row.eval (drive i) = 0 := by
  have nonnegative (j : ι) (_ : j ∈ Finset.univ) :
      0 ≤ conductance j * row.eval (drive j) :=
    mul_nonneg (fits.nonnegative j) (exposure.nonnegative _ (fits.support j))
  have tight := (Finset.sum_eq_zero_iff_of_nonneg nonnegative).mp
    (exposure.integral_eq_zero fits) i (Finset.mem_univ _)
  exact (mul_eq_zero.mp tight).resolve_left (ne_of_gt positive)

/-- The entire fitting fiber is supported inside any set covering all
admissible zeros, once atoms of zero conductance are ignored. -/
theorem retains (exposure : ZeroExposure row) (fits : Fits record drive conductance)
    (cover : ∀ x : ℝ, Allowed (record.floor : ℝ) x → row.eval x = 0 → x ∈ retained)
    (i : ι) (positive : 0 < conductance i) : drive i ∈ retained :=
  cover _ (fits.support i) (exposure.contact fits i positive)

private theorem upper_error_eq (exposure : ZeroExposure row) (fits : Fits record drive conductance)
    (j : Fin record.reads.size) :
    row.coefficient j * (prediction (record.readAt j) drive conductance -
      (record.readAt j).observed) = (record.readAt j).radius * |row.coefficient j| := by
  let slack (k : Fin record.reads.size) : ℝ :=
    (record.readAt k).radius * |row.coefficient k| -
      row.coefficient k * (prediction (record.readAt k) drive conductance -
        (record.readAt k).observed)
  have nonnegative (k : Fin record.reads.size) (_ : k ∈ Finset.univ) : 0 ≤ slack k := by
    apply sub_nonneg.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm ((record.readAt k).radius : ℝ)]
    exact mul_le_mul_of_nonneg_left (fits.bounded k) (abs_nonneg _)
  have total : ∑ k, slack k = row.upperValue - row.integral drive conductance := by
    rw [row.integral_eq fits]
    simp only [slack, mul_sub, Finset.sum_sub_distrib, AffineRow.upperValue, AffineRow.center,
      AffineRow.debit, AffineRow.rawValue]
    ring
  rw [exposure.upper_zero, exposure.integral_eq_zero fits, sub_zero] at total
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nonnegative).mp
    total j (Finset.mem_univ _))).symm

theorem prediction_eq_upper (exposure : ZeroExposure row) (fits : Fits record drive conductance)
    (j : Fin record.reads.size) (positive : 0 < row.coefficient j) :
    prediction (record.readAt j) drive conductance =
      (record.readAt j).observed + (record.readAt j).radius := by
  have tight := exposure.upper_error_eq fits j
  rw [abs_of_pos positive, mul_comm ((record.readAt j).radius : ℝ)] at tight
  have error := mul_left_cancel₀ (ne_of_gt positive) tight
  linarith only [error]

theorem prediction_eq_lower (exposure : ZeroExposure row) (fits : Fits record drive conductance)
    (j : Fin record.reads.size) (negative : row.coefficient j < 0) :
    prediction (record.readAt j) drive conductance =
      (record.readAt j).observed - (record.readAt j).radius := by
  have tight : row.coefficient j * (prediction (record.readAt j) drive conductance -
      (record.readAt j).observed) = row.coefficient j * -(record.readAt j).radius := calc
    _ = (record.readAt j).radius * |row.coefficient j| := exposure.upper_error_eq fits j
    _ = _ := by rw [abs_of_neg negative]; ring
  have error := mul_left_cancel₀ (ne_of_lt negative) tight
  linarith only [error]

private theorem weighted_mono_on (exposure : ZeroExposure row) (fits : Fits record drive conductance)
    (cover : ∀ x : ℝ, Allowed (record.floor : ℝ) x → row.eval x = 0 → x ∈ retained)
    {left right : ℝ → ℝ} (pointwise : ∀ x ∈ retained, left x ≤ right x) :
    (∑ i, conductance i * left (drive i)) ≤ ∑ i, conductance i * right (drive i) := by
  apply Finset.sum_le_sum
  intro i _
  by_cases positive : 0 < conductance i
  · exact mul_le_mul_of_nonneg_left (pointwise _ (exposure.retains fits cover i positive)) positive.le
  · have zero := le_antisymm (le_of_not_gt positive) (fits.nonnegative i)
    simp only [zero, zero_mul, le_refl]

theorem upper_sound (exposure : ZeroExposure row) (fits : Fits record drive conductance)
    (cover : ∀ x : ℝ, Allowed (record.floor : ℝ) x → row.eval x = 0 → x ∈ retained)
    (majorizes : ∀ x ∈ retained, pointLifetime x ≤ bound.eval x) :
    lifetime drive conductance ≤ bound.upperValue := by
  calc
    _ ≤ bound.integral drive conductance := exposure.weighted_mono_on fits cover majorizes
    _ ≤ _ := (bound.integral_bounds fits).2

theorem lower_sound (exposure : ZeroExposure row) (fits : Fits record drive conductance)
    (cover : ∀ x : ℝ, Allowed (record.floor : ℝ) x → row.eval x = 0 → x ∈ retained)
    (minorizes : ∀ x ∈ retained, bound.eval x ≤ pointLifetime x) :
    bound.lowerValue ≤ lifetime drive conductance := by
  calc
    _ ≤ bound.integral drive conductance := (bound.integral_bounds fits).1
    _ ≤ _ := exposure.weighted_mono_on fits cover minorizes

theorem complement {cutoff : ℝ} (exposure : ZeroExposure row)
    (cover : ∀ x : ℝ, Allowed (record.floor : ℝ) x → row.eval x = 0 → x ∈ retained)
    (majorizes : ∀ x ∈ retained, pointLifetime x ≤ bound.eval x)
    (inclusive : bound.upperValue ≤ cutoff) (compatible : Compatible record) :
    UniversalComplement record cutoff := by
  refine ⟨compatible, ?_⟩
  rintro _ ⟨_, _, _, fits, rfl⟩
  exact (exposure.upper_sound fits cover majorizes).trans inclusive

theorem strict {cutoff : ℝ} (exposure : ZeroExposure row)
    (cover : ∀ x : ℝ, Allowed (record.floor : ℝ) x → row.eval x = 0 → x ∈ retained)
    (minorizes : ∀ x ∈ retained, bound.eval x ≤ pointLifetime x)
    (strict : cutoff < bound.lowerValue) (compatible : Compatible record) :
    UniversalStrict record cutoff := by
  refine ⟨compatible, ?_⟩
  rintro _ ⟨_, _, _, fits, rfl⟩
  exact strict.trans_le (exposure.lower_sound fits cover minorizes)

end ZeroExposure

end

end Max.FrozenPatchNoisyEndpoint
