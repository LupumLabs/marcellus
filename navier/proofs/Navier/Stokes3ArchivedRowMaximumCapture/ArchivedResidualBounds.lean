import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidual
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedCaps

/-! Directed coordinate norm and complete order-six residual cap consumption. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier
open ArchivedContinuation (first second)
open ArchivedCorrection (ArchiveRow firstRows secondRows)

set_option autoImplicit false

private def piLo : ℚ := 314159265358979323846 / 100000000000000000000
private def piHi : ℚ := 314159265358979323847 / 100000000000000000000

private def directedLow (coefficient lower upper : ℚ) : ℚ :=
  (if 0 ≤ coefficient then lower else upper) * coefficient

private def directedHigh (coefficient lower upper : ℚ) : ℚ :=
  (if 0 ≤ coefficient then upper else lower) * coefficient

private theorem directed_product {a lo hi : ℚ} {x : ℝ} (lower : (lo : ℝ) ≤ x) (upper : x ≤ hi) :
    (directedLow a lo hi : ℝ) ≤ x * (a : ℝ) ∧ x * (a : ℝ) ≤ (directedHigh a lo hi : ℝ) := by
  by_cases sign : 0 ≤ a
  · have nonnegative : 0 ≤ (a : ℝ) := by exact_mod_cast sign
    simp only [directedLow, directedHigh, if_pos sign, Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_right lower nonnegative, mul_le_mul_of_nonneg_right upper nonnegative⟩
  · have nonpositive : (a : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp sign).le
    simp only [directedLow, directedHigh, if_neg sign, Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_right upper nonpositive, mul_le_mul_of_nonpos_right lower nonpositive⟩

private def coordinateCap (p : Parts) (i : Fin 3) : ℚ :=
  let lo := p.rate i + directedLow (p.convection i) piLo piHi +
    directedLow (p.diagonal i) (piLo ^ 2) (piHi ^ 2)
  let hi := p.rate i + directedHigh (p.convection i) piLo piHi +
    directedHigh (p.diagonal i) (piLo ^ 2) (piHi ^ 2)
  max (-lo) hi

/-- A single signed interval is formed per coordinate before bounding its squared norm. -/
def squareUpper (p : Parts) : ℚ := ∑ i, coordinateCap p i ^ 2

private theorem abs_coordinate_le (p : Parts) (i : Fin 3) : |p.value i| ≤ (coordinateCap p i : ℝ) := by
  have lowPi : (piLo : ℝ) ≤ Real.pi := by
    have bound := Real.pi_gt_d20
    norm_num at bound
    norm_num [piLo]
    exact bound.le
  have highPi : Real.pi ≤ (piHi : ℝ) := by
    have bound := Real.pi_lt_d20
    norm_num at bound
    norm_num [piHi]
    exact bound.le
  have lowPi2 : ((piLo ^ 2 : ℚ) : ℝ) ≤ Real.pi ^ 2 := by
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ (by norm_num [piLo]) lowPi 2
  have highPi2 : Real.pi ^ 2 ≤ ((piHi ^ 2 : ℚ) : ℝ) := by
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ Real.pi_pos.le highPi 2
  obtain ⟨conv_lo, conv_hi⟩ := directed_product (a := p.convection i) lowPi highPi
  obtain ⟨diag_lo, diag_hi⟩ := directed_product (a := p.diagonal i) lowPi2 highPi2
  rw [abs_le]
  simp only [coordinateCap, Rat.cast_max, Rat.cast_neg, Rat.cast_add, Parts.value]
  constructor
  · exact (neg_le_neg (le_max_left _ _)).trans (by linarith)
  · have hi : (p.rate i : ℝ) + Real.pi * (p.convection i : ℝ) + Real.pi ^ 2 * (p.diagonal i : ℝ) ≤
        (p.rate i : ℝ) + (directedHigh (p.convection i) piLo piHi : ℝ) +
          (directedHigh (p.diagonal i) (piLo ^ 2) (piHi ^ 2) : ℝ) := by linarith
    exact hi.trans (le_max_right _ _)

/-- An outward rational squared-norm witness bounds the original combined residual row. -/
theorem norm_le_of_square {p : Parts} {price : ℚ} (nonnegative : 0 ≤ price)
    (checked : squareUpper p ≤ price ^ 2) : ‖Residual.complexVector p.value‖ ≤ (price : ℝ) := by
  have price_nonnegative : 0 ≤ (price : ℝ) := by exact_mod_cast nonnegative
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left price_nonnegative]
  simp only [Residual.complexVector, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have square : (∑ i, p.value i ^ 2) ≤ (squareUpper p : ℝ) := by
    simp only [squareUpper, Rat.cast_sum, Rat.cast_pow]
    apply Finset.sum_le_sum
    intro i _
    have h := abs_coordinate_le p i
    rw [← sq_abs (p.value i)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact square.trans (by exact_mod_cast checked)

/-- Normalized coordinates for every mode of the complete residual, including zero. -/
noncomputable def rawBox : Finset Mode := insert 0 (rawModes 6 ∪ (rawModes 6).image fun n => -n)

private theorem mem_box {m : Mode} (bound : indexNorm m ≤ 6) : m ∈ rawBox := by
  classical
  by_cases zero : m = 0
  · simp [rawBox, zero]
  · apply Finset.mem_insert_of_mem
    rcases positive_or_neg zero with positive | negative
    · exact Finset.mem_union_left _ (mem_rawModes.mpr ⟨positive, bound⟩)
    · have bounded : indexNorm (-m) ≤ ((6 : ℕ) : ℤ) := by
        rw [indexNorm_neg]
        exact bound
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨-m, mem_rawModes.mpr ⟨negative, bounded⟩, neg_neg m⟩

private theorem full_carrier_subset {N F : ℕ} (outputs : 2 * N ≤ 6) (forcing : F ≤ 6) :
    ((carrier fixtureK N ∪ carrier fixtureK F) ∪ Residual.sumCarrier (carrier fixtureK N) (carrier fixtureK N))
      ⊆ rawBox.image (frequency fixtureK) := by
  classical
  intro l inside
  obtain ⟨m, equal, bound⟩ : ∃ m : Mode, frequency fixtureK m = l ∧ indexNorm m ≤ 6 := by
    rcases Finset.mem_union.mp inside with linear | quadratic
    · rcases Finset.mem_union.mp linear with state | source
      · obtain ⟨m, same, small⟩ := carrier_raw state
        exact ⟨m, same, small.trans (by exact_mod_cast (show N ≤ 6 by omega))⟩
      · obtain ⟨m, same, small⟩ := carrier_raw source
        exact ⟨m, same, small.trans (by exact_mod_cast forcing)⟩
    · obtain ⟨m, same, small⟩ := residual_carrier_raw (Finset.mem_union_right _ quadratic)
      exact ⟨m, same, small.trans (by exact_mod_cast outputs)⟩
  exact Finset.mem_image.mpr ⟨m, mem_box bound, equal⟩

private theorem sum_le_of_rows {d : Fin 7} {z : Coeff} {rows : List ArchiveRow} {price : Mode → ℚ}
    (exact_row : ∀ m, z (frequency fixtureK m) =
      character m • Residual.complexVector (evaluate rows d m).value)
    (checked : ∀ m ∈ rawBox, 0 ≤ price m ∧ squareUpper (evaluate rows d m) ≤ price m ^ 2) :
    (∑ l ∈ ((carrier fixtureK 3 ∪ carrier fixtureK 1) ∪
      Residual.sumCarrier (carrier fixtureK 3) (carrier fixtureK 3)), ‖z l‖) ≤
      ((∑ m ∈ rawBox, price m : ℚ) : ℝ) := by
  classical
  have determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; decide
  refine (Finset.sum_le_sum_of_subset_of_nonneg (full_carrier_subset (by decide) (by decide)) fun _ _ _ => norm_nonneg _).trans ?_
  rw [Finset.sum_image (fun a _ b _ equal => frequency_injective determinant equal), Rat.cast_sum]
  refine Finset.sum_le_sum fun m inside => ?_
  rw [exact_row m, norm_smul, norm_character, one_mul]
  exact norm_le_of_square (checked m inside).1 (checked m inside).2

/-- The explicit finite rational ledger is the only remaining provider for the first cap record. -/
theorem first_caps_of_prices (price : Fin 7 → Mode → ℚ)
    (checked : ∀ d m, m ∈ rawBox →
      0 ≤ price d m ∧ squareUpper (evaluate firstRows d m) ≤ price d m ^ 2)
    (total : ∀ d : Fin 7, ((∑ m ∈ rawBox, price d m : ℚ) : ℝ) ≤ first.defectCap d) :
    first.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) :=
  ArchivedCaps.first_caps fun d => (sum_le_of_rows (first_at d) (checked d)).trans (total d)

/-- The same finite rational ledger applies to the independent second cap record. -/
theorem second_caps_of_prices (price : Fin 7 → Mode → ℚ)
    (checked : ∀ d m, m ∈ rawBox →
      0 ≤ price d m ∧ squareUpper (evaluate secondRows d m) ≤ price d m ^ 2)
    (total : ∀ d : Fin 7, ((∑ m ∈ rawBox, price d m : ℚ) : ℝ) ≤ second.defectCap d) :
    second.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) :=
  ArchivedCaps.second_caps fun d => (sum_le_of_rows (second_at d) (checked d)).trans (total d)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_of_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_caps_of_prices

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_caps_of_prices
