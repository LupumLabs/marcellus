import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.TransferEvidence.Data
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.CongruenceRows

/-! The endpoint forms of the dyadic enclosures and the exact integer shifts used for
their mode counts. The physical normalized form must still be shown to lie between these
endpoints. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.TransferEvidence

noncomputable section

open Matrix ModeCount

abbrev Coordinates := Index → ℝ

def thresholdDenominator : ℕ := 10000000

/-- The retained mass in normalized coordinates. -/
def mass : QuadraticForm ℝ Coordinates :=
  (1 : Matrix Index Index ℝ).toQuadraticForm'

theorem mass_apply (x : Coordinates) : mass x = ∑ i, x i ^ 2 := by
  simp [mass, matrixForm_apply, dotProduct, sq]

private def centerMatrix (degree : Degree) : Matrix Index Index ℝ :=
  (centerDenominator : ℝ)⁻¹ • (centerNumerators degree).map (↑)

/-- The real quadratic form of the packet's dyadic center. -/
def center (degree : Degree) : QuadraticForm ℝ Coordinates :=
  (centerMatrix degree).toQuadraticForm'

/-- The nonnegative dyadic Loewner radius. -/
def radius (degree : Degree) : ℝ :=
  (radiusNumerator degree : ℝ) / (centerDenominator : ℝ)

private def enclosure (degree : Degree) (offset : ℤ) : QuadraticForm ℝ Coordinates :=
  center degree + ((offset : ℝ) / (centerDenominator : ℝ)) • mass

def lower (degree : Degree) : QuadraticForm ℝ Coordinates :=
  enclosure degree (-(radiusNumerator degree : ℤ))

def upper (degree : Degree) : QuadraticForm ℝ Coordinates :=
  enclosure degree (radiusNumerator degree : ℤ)

theorem lower_eq (degree : Degree) : lower degree = center degree - radius degree • mass := by
  simp [lower, enclosure, radius, sub_eq_add_neg, neg_div]

theorem upper_eq (degree : Degree) : upper degree = center degree + radius degree • mass := by
  simp [upper, enclosure, radius]

/-- Clearing the denominators of the shifted endpoint uses the same positive scale on every entry.
The offset is the signed radius numerator. -/
def shiftedNumerators (degree : Degree) (offset threshold : ℤ) : Matrix Index Index ℤ :=
  (thresholdDenominator : ℤ) • centerNumerators degree +
    ((thresholdDenominator : ℤ) * offset - threshold * (centerDenominator : ℤ)) • 1

private def scale : ℝ := (centerDenominator : ℝ) * thresholdDenominator

private theorem scale_pos : 0 < scale := by
  norm_num [scale, centerDenominator, thresholdDenominator]

private theorem shiftedNumerators_scaled (degree : Degree) (offset threshold : ℤ) :
    scale⁻¹ • (shiftedNumerators degree offset threshold).map ((↑) : ℤ → ℝ) =
      centerMatrix degree +
        ((offset : ℝ) / (centerDenominator : ℝ)) • (1 : Matrix Index Index ℝ) -
        ((threshold : ℝ) / (thresholdDenominator : ℝ)) • (1 : Matrix Index Index ℝ) := by
  ext i j
  simp only [shiftedNumerators, centerMatrix, Matrix.map_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply, Int.cast_add,
    Int.cast_sub, Int.cast_mul]
  by_cases hij : i = j <;>
    norm_num [hij, scale, centerDenominator, thresholdDenominator, div_eq_mul_inv] <;> ring

private theorem shifted_form_apply (degree : Degree) (offset threshold : ℤ) (x : Coordinates) :
    enclosure degree offset x - ((threshold : ℝ) / (thresholdDenominator : ℝ)) * mass x =
      scale⁻¹ * (x ⬝ᵥ (shiftedNumerators degree offset threshold).map ((↑) : ℤ → ℝ) *ᵥ x) := by
  have h := congrArg (fun S : Matrix Index Index ℝ => x ⬝ᵥ S *ᵥ x)
    (shiftedNumerators_scaled degree offset threshold)
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sub_mulVec, add_mulVec,
    dotProduct_sub, dotProduct_add] at h
  simpa only [enclosure, QuadraticMap.add_apply, QuadraticMap.smul_apply, smul_eq_mul,
    center, mass, matrixForm_apply] using h.symm

/-- The submitted columns certify a count when the shifted matrix is symmetric, the congruence
is strictly signed dominant, and its diagonal has the claimed number of negative entries. -/
abbrev CountCheck (S : Matrix Index Index ℤ) (columns : List (List ℤ)) (count : ℕ) : Prop :=
  (∀ i j, S i j = S j i) ∧ rowsCheck 15 S columns = true ∧ rowsNegCount 15 S columns = count

private theorem count_of_check {degree : Degree} {offset threshold : ℤ}
    {columns : List (List ℤ)} {count : ℕ}
    (h : CountCheck (shiftedNumerators degree offset threshold) columns count) :
    modeCount (enclosure degree offset) mass ((threshold : ℝ) / (thresholdDenominator : ℝ)) =
      count := by
  have hequiv := equivalent_of_scaled scale_pos (LinearEquiv.refl ℝ Coordinates)
    (Q := enclosure degree offset - ((threshold : ℝ) / (thresholdDenominator : ℝ)) • mass)
    fun x => by
      rw [shifted_apply]
      exact shifted_form_apply degree offset threshold x
  rw [modeCount, hequiv.sigNeg_eq]
  exact (inertia_of_rowsCheck h.1 h.2.1).2.trans h.2.2

theorem lower_count_of_check (degree : Degree) (threshold : ℤ)
    (columns : List (List ℤ)) (count : ℕ)
    (h : CountCheck (shiftedNumerators degree (-(radiusNumerator degree : ℤ)) threshold)
      columns count) :
    modeCount (lower degree) mass ((threshold : ℝ) / (thresholdDenominator : ℝ)) = count :=
  count_of_check h

theorem upper_count_of_check (degree : Degree) (threshold : ℤ)
    (columns : List (List ℤ)) (count : ℕ)
    (h : CountCheck (shiftedNumerators degree (radiusNumerator degree : ℤ) threshold)
      columns count) :
    modeCount (upper degree) mass ((threshold : ℝ) / (thresholdDenominator : ℝ)) = count :=
  count_of_check h

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.TransferEvidence
