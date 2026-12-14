import Navier.FreeSurfaceResponseVerticalEnstrophy.Captured
import Navier.FreeSurfaceResponseSource.Basis
import Navier.FreeSurfaceResponseResidualSource.PhysicalBasis

/-! Exact transverse depth quadrature using the source basis descriptors.
The integer Gram entries record every ordered pair of depth powers, including
coefficients of equal degree. The two real phases contribute independent norms. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy

open Navier.FreeSurfaceResponse (wordValue realPolynomial transversePotential)
open Navier.FreeSurfaceResponseDetail (Receipt RowWords Sector cellValue)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSource Capture
open Navier.Semantics FreeSurfaceCellCertificate
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

abbrev Power := Fin 9

def descriptor (i : Fin 8) (power : Power) : free_surface.response.basis.RationalCoefficient :=
  Classical.choose (Basis.transverse_call i power)

theorem descriptor_call (i : Fin 8) (power : Power) :
    free_surface.response.basis.transverse_coefficient
      (Basis.argument i (by decide)) (Basis.argument power (by decide)) =
      ok (some (descriptor i power)) :=
  (Classical.choose_spec (Basis.transverse_call i power)).1

private def transverseShape (i : Fin 8) : Polynomial ℝ :=
  (realPolynomial (transversePotential i).polynomial).derivative

private theorem transverseShape_coeff (i : Fin 8) (n : ℕ) :
    (transverseShape i).coeff n = ((transversePotential i).polynomial.derivative.coeff n : ℝ) := by
  simp [transverseShape, realPolynomial, Polynomial.derivative_map]

private theorem transverseShape_degree (i : Fin 8) : (transverseShape i).natDegree < 9 := by
  apply Nat.lt_succ_iff.mpr
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n outside
  rw [transverseShape_coeff, Polynomial.coeff_derivative,
    Navier.FreeSurfaceResponseResidualSource.PhysicalBasis.zeta_support i (n+1) (by omega)]
  simp

private theorem transverseShape_constant (i : Fin 8) : (transverseShape i).coeff 0 = 0 := by
  rw [transverseShape_coeff, Polynomial.coeff_zero_eq_eval_zero, (transversePotential i).bottom_slope]
  simp

private theorem descriptor_value (i : Fin 8) (p : Power) :
    (Basis.rationalValue (descriptor i p) : ℝ) = (transverseShape i).coeff p.val := by
  rw [transverseShape_coeff]
  exact_mod_cast (Classical.choose_spec (Basis.transverse_call i p)).2.2

private theorem sub_small (left right : Usize) (bounded : left.val ≤ 8) (ordered : right.val ≤ left.val) :
    left - right = ok (small (left.val-right.val) (by omega)) := by
  obtain ⟨result, called, value⟩ := spec_imp_exists (Usize.sub_spec (x := left) (y := right) ordered)
  have exact_result : result = small (left.val-right.val) (by omega) := UScalar.eq_imp _ _ value.1
  simpa only [exact_result] using called

private theorem descriptor_denominator_divides_of_call (i : Fin 8) (p : Power)
    (value : free_surface.response.basis.RationalCoefficient)
    (called : free_surface.response.basis.transverse_coefficient
      (Basis.argument i (by decide)) (Basis.argument p (by decide)) = ok (some value)) :
    value.denominator.val ∣ 840 := by
  fin_cases i <;> fin_cases p
  all_goals norm_num [free_surface.response.basis.transverse_coefficient,
    free_surface.response.MAX_VERTICAL, free_surface.response.basis.LEGENDRE, Basis.argument,
    UScalar.eq_equiv, UScalar.le_equiv, sub_small, small, read_array, arrayAt,
    Array.make, lift, UScalar.cast_val_mod_pow_of_inBounds_eq] at called
  all_goals cases called
  all_goals norm_num

theorem descriptor_denominator (i : Fin 8) (p : Power) :
    0 < (descriptor i p).denominator.val ∧ (descriptor i p).denominator.val ∣ 840 :=
  ⟨(Classical.choose_spec (Basis.transverse_call i p)).2.1,
    descriptor_denominator_divides_of_call i p _ (descriptor_call i p)⟩

def scaledBasis (i : Fin 8) (power : Power) : ℤ :=
  let coefficient := descriptor i power
  coefficient.numerator.val * Int.ofNat ((840 : ℕ) / coefficient.denominator.val)

def scaledMoment (p q : Power) : ℤ :=
  Int.ofNat ((12252240 : ℕ) / (p.val + q.val + 1))

private theorem moment_divides (p q : Power) : p.val + q.val + 1 ∣ 12252240 := by decide +revert

private theorem scaledBasis_value (i : Fin 8) (p : Power) :
    (scaledBasis i p : ℝ) = 840 * (transverseShape i).coeff p.val := by
  rw [← descriptor_value i p, scaledBasis]
  rw [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast,
    Nat.cast_div_charZero (descriptor_denominator i p).2]
  simp only [Basis.rationalValue, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Nat.cast_ofNat]
  ring

private theorem scaledMoment_value (p q : Power) :
    (scaledMoment p q : ℝ) = 12252240 / ((p.val + q.val + 1 : ℕ) : ℝ) := by
  rw [scaledMoment, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_div_charZero (moment_divides p q),
    Nat.cast_ofNat]

theorem scaledBasis_zero (i : Fin 8) : scaledBasis i 0 = 0 := by
  have h := scaledBasis_value i 0
  change (scaledBasis i 0 : ℝ) = 840 * (transverseShape i).coeff 0 at h
  rw [transverseShape_constant, mul_zero] at h
  exact_mod_cast h

/-- The common denominator of the shape-product integrals is `840² * 12252240`. -/
def gramNumerator (i j : Fin 8) : ℤ :=
  ∑ p : Power, ∑ q : Power, scaledBasis i p * scaledBasis j q * scaledMoment p q

theorem gramNumerator_comm (i j : Fin 8) : gramNumerator i j = gramNumerator j i := by
  unfold gramNumerator
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  have symmetric : scaledMoment p q = scaledMoment q p := by
    simp only [scaledMoment, add_comm p.val q.val]
  rw [symmetric, mul_comm (scaledBasis i p) (scaledBasis j q)]

private theorem transverseShape_eval (i : Fin 8) (r : ℝ) :
    (transverseShape i).eval r = ∑ p : Power, (scaledBasis i p : ℝ) / 840 * r ^ p.val := by
  rw [Polynomial.eval_eq_sum_range' (transverseShape_degree i), ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro p _
  rw [scaledBasis_value]
  ring

private theorem integral_sum_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ → ℝ) (g : κ → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    (∫ r in (0 : ℝ)..1, (∑ i, f i r) * (∑ j, g j r)) =
      ∑ i, ∑ j, ∫ r in (0 : ℝ)..1, f i r * g j r := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum]
    intro j _
    exact ((hf i).mul (hg j)).intervalIntegrable _ _
  · intro i _
    exact (continuous_finsetSum _ (fun j _ => (hf i).mul (hg j))).intervalIntegrable _ _

theorem gramNumerator_eq (i j : Fin 8) :
    (∫ r in (0 : ℝ)..1, (transversePotential i).profile.slope r * (transversePotential j).profile.slope r) =
      (gramNumerator i j : ℝ) / (840 ^ 2 * 12252240) := by
  change (∫ r in (0 : ℝ)..1, (transverseShape i).eval r * (transverseShape j).eval r) = _
  simp_rw [transverseShape_eval]
  rw [integral_sum_mul (fun p : Power => fun r => (scaledBasis i p : ℝ) / 840 * r ^ p.val)
    (fun q : Power => fun r => (scaledBasis j q : ℝ) / 840 * r ^ q.val)
    (fun p => (continuous_id.pow p.val).const_mul _) (fun q => (continuous_id.pow q.val).const_mul _)]
  simp only [gramNumerator, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have product : (fun r : ℝ => ((scaledBasis i p : ℝ) / 840 * r ^ p.val) *
      ((scaledBasis j q : ℝ) / 840 * r ^ q.val)) =
      fun r => ((scaledBasis i p : ℝ) / 840 * ((scaledBasis j q : ℝ) / 840)) * r ^ (p.val + q.val) := by
    funext r
    rw [pow_add]
    ring
  rw [product, intervalIntegral.integral_const_mul, integral_pow, scaledMoment_value]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
  ring

def phaseGramSum (row : RowWords) (theta : ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    amplitude row .transverse i theta * amplitude row .transverse j theta * (gramNumerator i j : ℝ)

theorem phaseGramSum_active (row : RowWords) (theta : ℝ) :
    let active := Finset.univ.filter (fun i : Fin 8 => i.val < (entry row.order (1 : Fin 2)).val)
    phaseGramSum row theta = ∑ i ∈ active, ∑ j ∈ active,
      cellValue row .transverse i theta * cellValue row .transverse j theta * (gramNumerator i j : ℝ) := by
  dsimp only
  rw [phaseGramSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases inside : i.val < (entry row.order (1 : Fin 2)).val
  · simp only [if_pos inside, Finset.sum_filter, amplitude, Sector.index]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  · simp [amplitude, Sector.index, inside]

def modeGramSum (rows : Rows) (mode : Fin 3) (theta : ℝ) : ℝ :=
  ∑ phase : Fin 2, phaseGramSum (rows mode phase) theta

theorem transverse_square_integral (amplitudes : Fin 8 → ℝ) :
    (∫ r in (0 : ℝ)..1, (∑ i : Fin 8,
      amplitudes i * (transversePotential i).profile.slope r) ^ 2) =
      (∑ i : Fin 8, ∑ j : Fin 8, amplitudes i * amplitudes j * (gramNumerator i j : ℝ)) /
        (840 ^ 2 * 12252240) := by
  let f : Fin 8 → ℝ → ℝ := fun i r => amplitudes i * (transversePotential i).profile.slope r
  have continuous (i : Fin 8) : Continuous (f i) :=
    (Polynomial.continuous (transverseShape i)).const_mul _
  simp_rw [pow_two]
  rw [integral_sum_mul f f continuous continuous]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have product : (fun r => f i r * f j r) =
      fun r => (amplitudes i * amplitudes j) *
        ((transversePotential i).profile.slope r * (transversePotential j).profile.slope r) := by
    funext r
    simp only [f]
    ring
  rw [product, intervalIntegral.integral_const_mul, gramNumerator_eq]
  ring

theorem phaseGramSum_eq (row : RowWords) (theta : ℝ) :
    (∫ r in (0 : ℝ)..1, (∑ i : Fin 8,
      amplitude row .transverse i theta * (transversePotential i).profile.slope r) ^ 2) =
      phaseGramSum row theta / (840 ^ 2 * 12252240) :=
  transverse_square_integral (fun i => amplitude row .transverse i theta)

theorem phaseGramSum_nonnegative (row : RowWords) (theta : ℝ) : 0 ≤ phaseGramSum row theta := by
  have nonnegative : 0 ≤ phaseGramSum row theta / (840 ^ 2 * 12252240) := by
    rw [← phaseGramSum_eq]
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  simpa only [zero_mul] using (le_div_iff₀ (by norm_num)).mp nonnegative

theorem phaseSquareIntegral_eq (rows : Rows) (mode : Fin 3) (theta : ℝ) :
    phaseSquareIntegral (slopeProfile .transverse rows theta mode) =
      modeGramSum rows mode theta / (840 ^ 2 * 12252240) := by
  unfold phaseSquareIntegral
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, slopeProfile, sectorBasis]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [modeGramSum, Finset.sum_div, phaseGramSum_eq]
  · intro phase _
    exact ((continuous_finsetSum _ (fun _ _ => (Polynomial.continuous _).const_mul _)).pow 2).intervalIntegrable _ _

/-- Original-word modal value before changing the exact ratio representation. -/
def modeFormula (rows : Rows) (mode : Fin 3) (theta : ℝ) : ℝ :=
  let parameters := (rows 0 0).«parameters»
  let wave := integerWaveSquare (rows mode 0)
  wordValue (entry parameters (0 : Fin 6)).val *
    wordValue (entry parameters (5 : Fin 6)).val ^ 4 * (wave : ℝ) ^ 2 *
    modeGramSum rows mode theta / (2 * 840 ^ 2 * 12252240)

theorem modeFormula_eq (receipt : Receipt) (admitted : AdmittedParameters receipt) (mode : Fin 3) (theta : U64) :
    modeFormula (capturedRows receipt) mode (wordValue theta.val) =
      modeVerticalEnstrophy (originalParameters receipt admitted) mode
        (slopeProfile .transverse (capturedRows receipt) (wordValue theta.val) mode) := by
  rw [modeVerticalEnstrophy, phaseSquareIntegral_eq, captured_waveSquare receipt admitted mode 0,
    captured_depth receipt admitted mode 0]
  simp only [modeFormula, captured_parameters]
  ring

theorem totalFormula_eq (receipt : Receipt) (admitted : AdmittedParameters receipt) (theta : U64) :
    (∑ mode : Fin 3, modeFormula (capturedRows receipt) mode (wordValue theta.val)) =
      verticalEnstrophy (originalParameters receipt admitted)
        (slopeProfile .poloidal (capturedRows receipt) (wordValue theta.val))
        (slopeProfile .transverse (capturedRows receipt) (wordValue theta.val)) := by
  rw [captured_verticalEnstrophy_sum receipt admitted theta]
  exact Finset.sum_congr rfl (fun mode _ => modeFormula_eq receipt admitted mode theta)

end
end Navier.FreeSurfaceResponseVerticalEnstrophy
