import Navier.FreeSurfaceResponse.FiniteGram
import Navier.FreeSurfaceResponse.Enrichment
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Arbitrary ordinary shifted-Legendre poloidal families.

The rational recurrence uses L₁ = 2X - 1. Twice integrating its monomial
coefficients gives clamped shapes of distinct degrees. Real independence is
proved after mapping coefficients to ℝ, without a scalar-extension premise.
This is not a proof of native execution, orthogonality or approximation error.
-/

namespace Navier.FreeSurfaceResponse.IntegratedLegendre

open Polynomial Matrix
open Navier.Semantics FreeSurfaceVertical FreeSurfaceModeFamily
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def ordinary : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => C 2 * X - 1
  | n + 2 => C (((n : ℚ) + 2)⁻¹) *
      (C (2 * (n : ℚ) + 3) * (C 2 * X - 1) * ordinary (n + 1) -
        C ((n : ℚ) + 1) * ordinary n)

theorem ordinary_zero : ordinary 0 = 1 := rfl

theorem ordinary_one : ordinary 1 = C 2 * X - 1 := rfl

theorem ordinary_recurrence (n : ℕ) :
    C ((n : ℚ) + 2) * ordinary (n + 2) =
      C (2 * (n : ℚ) + 3) * (C 2 * X - 1) * ordinary (n + 1) -
        C ((n : ℚ) + 1) * ordinary n := by
  have denominator : (n : ℚ) + 2 ≠ 0 := by positivity
  change C ((n : ℚ) + 2) * (C (((n : ℚ) + 2)⁻¹) * _) = _
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ denominator, C_1, one_mul]

private theorem ordinary_degree_nonzero :
    ∀ n, (ordinary n).natDegree = n ∧ ordinary n ≠ 0 := by
  have linearDegree : (C 2 * X - 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
  have linearNonzero : (C 2 * X - 1 : Polynomial ℚ) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [linearDegree]; norm_num)
  apply Nat.twoStepInduction
  · exact ⟨by simp [ordinary], by simp [ordinary]⟩
  · exact ⟨linearDegree, linearNonzero⟩
  · intro n previous current
    have numeratorCoefficient : 2 * (n : ℚ) + 3 ≠ 0 := by positivity
    have previousCoefficient : (n : ℚ) + 1 ≠ 0 := by positivity
    have denominator : (n : ℚ) + 2 ≠ 0 := by positivity
    let high := C (2 * (n : ℚ) + 3) * (C 2 * X - 1) * ordinary (n + 1)
    let low := C ((n : ℚ) + 1) * ordinary n
    have highDegree : high.natDegree = n + 2 := by
      dsimp [high]
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr numeratorCoefficient) linearNonzero)
        current.2, natDegree_C_mul numeratorCoefficient, linearDegree, current.1]
      omega
    have lowDegree : low.natDegree = n := by
      dsimp [low]
      rw [natDegree_C_mul previousCoefficient, previous.1]
    have separation : low.natDegree < high.natDegree := by rw [highDegree, lowDegree]; omega
    have differenceDegree : (high - low).natDegree = n + 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt separation, highDegree]
    have differenceNonzero : high - low ≠ 0 :=
      ne_zero_of_natDegree_gt (n := 0) (by rw [differenceDegree]; omega)
    constructor
    · change (C (((n : ℚ) + 2)⁻¹) * (high - low)).natDegree = n + 2
      rw [natDegree_C_mul (inv_ne_zero denominator), differenceDegree]
    · change C (((n : ℚ) + 2)⁻¹) * (high - low) ≠ 0
      exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero denominator)) differenceNonzero

theorem ordinary_natDegree (n : ℕ) : (ordinary n).natDegree = n :=
  (ordinary_degree_nonzero n).1

theorem ordinary_leadingCoeff_ne_zero (n : ℕ) : (ordinary n).leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr (ordinary_degree_nonzero n).2

def doublePrimitive (P : Polynomial ℚ) : Polynomial ℚ :=
  P.sum fun j a => monomial (j + 2) (a / (((j : ℚ) + 1) * ((j : ℚ) + 2)))

theorem doublePrimitive_coeff (P : Polynomial ℚ) (j : ℕ) :
    (doublePrimitive P).coeff (j + 2) =
      P.coeff j / (((j : ℚ) + 1) * ((j : ℚ) + 2)) := by
  classical
  rw [doublePrimitive, coeff_sum, Polynomial.sum]
  simp only [coeff_monomial, Nat.add_right_cancel_iff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b inside different
    simp [different]
  · intro outside
    have zero : P.coeff j = 0 := by simpa only [mem_support_iff, not_not] using outside
    simp [zero]

private theorem doublePrimitive_low_coeff (P : Polynomial ℚ) (j : ℕ) (low : j < 2) :
    (doublePrimitive P).coeff j = 0 := by
  rw [doublePrimitive, coeff_sum, Polynomial.sum]
  apply Finset.sum_eq_zero
  intro b inside
  have different : b + 2 ≠ j := by omega
  simp [coeff_monomial, different]

theorem doublePrimitive_bottom (P : Polynomial ℚ) : (doublePrimitive P).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  exact doublePrimitive_low_coeff P 0 (by omega)

theorem doublePrimitive_bottom_slope (P : Polynomial ℚ) :
    (doublePrimitive P).derivative.eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simp only [doublePrimitive_low_coeff P 1 (by omega), zero_mul]

theorem doublePrimitive_second (P : Polynomial ℚ) :
    (doublePrimitive P).derivative.derivative = P := by
  ext j
  rw [coeff_derivative, coeff_derivative, show j + 1 + 1 = j + 2 by omega,
    doublePrimitive_coeff]
  have first : (j : ℚ) + 1 ≠ 0 := by positivity
  have second : (j : ℚ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem doublePrimitive_natDegree (P : Polynomial ℚ) (nonzero : P ≠ 0) :
    (doublePrimitive P).natDegree = P.natDegree + 2 := by
  classical
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold doublePrimitive Polynomial.sum
    apply natDegree_sum_le_of_forall_le
    intro j inside
    exact (natDegree_monomial_le _).trans
      (Nat.add_le_add_right (le_natDegree_of_mem_supp j inside) 2)
  · rw [doublePrimitive_coeff, coeff_natDegree]
    exact div_ne_zero (leadingCoeff_ne_zero.mpr nonzero) (by positivity)

theorem doublePrimitive_leadingCoeff (P : Polynomial ℚ) (nonzero : P ≠ 0) :
    (doublePrimitive P).leadingCoeff =
      P.leadingCoeff / (((P.natDegree : ℚ) + 1) * ((P.natDegree : ℚ) + 2)) := by
  rw [leadingCoeff, doublePrimitive_natDegree P nonzero, doublePrimitive_coeff,
    coeff_natDegree]

def poloidal : ℕ → ClampedPolynomial
  | 0 => beta0
  | 1 => beta1
  | n + 2 => ⟨doublePrimitive (ordinary (n + 2)), doublePrimitive_bottom _,
      doublePrimitive_bottom_slope _⟩

def basis (n : ℕ) : Fin n → ClampedPolynomial := fun i => poloidal i.val

theorem poloidal_natDegree (i : ℕ) : (poloidal i).polynomial.natDegree = i + 2 := by
  rcases i with _ | i
  · norm_num [poloidal, beta0]
  rcases i with _ | i
  · change (X ^ 3 - X ^ 2 : Polynomial ℚ).natDegree = 3
    compute_degree!
  · change (doublePrimitive (ordinary (i + 2))).natDegree = (i + 2) + 2
    rw [doublePrimitive_natDegree _ (ordinary_degree_nonzero _).2, ordinary_natDegree]

theorem poloidal_leadingCoeff_ne_zero (i : ℕ) : (poloidal i).polynomial.leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (n := 0) (by rw [poloidal_natDegree]; omega))

theorem poloidal_degree (i : ℕ) :
    (poloidal i).polynomial.degree = ((i + 2 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (poloidal_leadingCoeff_ne_zero i)),
    poloidal_natDegree]

theorem realPolynomial_natDegree (P : Polynomial ℚ) :
    (realPolynomial P).natDegree = P.natDegree := by
  exact natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective P

theorem poloidal_real_natDegree (i : ℕ) :
    (realPolynomial (poloidal i).polynomial).natDegree = i + 2 := by
  rw [realPolynomial_natDegree, poloidal_natDegree]

theorem poloidal_real_leadingCoeff_ne_zero (i : ℕ) :
    (realPolynomial (poloidal i).polynomial).leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (n := 0) (by rw [poloidal_real_natDegree]; omega))

theorem poloidal_real_degree (i : ℕ) :
    (realPolynomial (poloidal i).polynomial).degree = ((i + 2 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (poloidal_real_leadingCoeff_ne_zero i)),
    poloidal_real_natDegree]

theorem basis_independent (n : ℕ) :
    LinearIndependent ℝ (fun i => realPolynomial (basis n i).polynomial) := by
  induction n with
  | zero =>
      rw [Fintype.linearIndependent_iff]
      intro a zero i
      exact Fin.elim0 i
  | succ n previous =>
      rw [Fintype.linearIndependent_iff] at previous ⊢
      intro a zero i
      have lower : ∀ j : Fin n,
          (realPolynomial (poloidal j.val).polynomial).coeff (n + 2) = 0 := by
        intro j
        apply coeff_eq_zero_of_natDegree_lt
        rw [poloidal_real_natDegree]
        omega
      have lastCoefficient : a (Fin.last n) = 0 := by
        have coefficient := congrArg (fun P : Polynomial ℝ => P.coeff (n + 2)) zero
        simp only [Fin.sum_univ_castSucc, finsetSum_coeff, coeff_smul, coeff_add,
          coeff_zero, basis, Fin.val_castSucc, Fin.val_last, smul_eq_mul] at coefficient
        simp only [lower, mul_zero, Finset.sum_const_zero, zero_add] at coefficient
        have nonzero : (realPolynomial (poloidal n).polynomial).coeff (n + 2) ≠ 0 := by
          rw [← poloidal_real_natDegree n, coeff_natDegree]
          exact poloidal_real_leadingCoeff_ne_zero n
        exact (mul_eq_zero.mp coefficient).resolve_right nonzero
      have shorter : ∑ j : Fin n,
          a j.castSucc • realPolynomial (basis n j).polynomial = 0 := by
        simpa only [Fin.sum_univ_castSucc, basis, Fin.val_castSucc, Fin.val_last,
          lastCoefficient, zero_smul, add_zero] using zero
      refine Fin.lastCases lastCoefficient (fun j => previous _ shorter j) i

theorem mass_positive (p : Parameters) (k : Frequency) (n : ℕ) :
    (FiniteGram.mass p k (basis n)).PosDef :=
  FiniteGram.mass_positive p k (basis n) (basis_independent n)

theorem physicalMass_positive (p : Parameters) (k : Frequency) (n : ℕ) :
    (FiniteGram.physicalMass p k (basis n)).PosDef :=
  FiniteGram.physicalMass_positive p k (basis n) (basis_independent n)

theorem strain_nonnegative (p : Parameters) (k : Frequency) (n : ℕ) :
    (FiniteGram.strain p k (basis n)).PosSemidef :=
  FiniteGram.strain_nonnegative p k (basis n)

theorem physicalStrain_nonnegative (p : Parameters) (k : Frequency) (n : ℕ) :
    (FiniteGram.physicalStrain p k (basis n)).PosSemidef :=
  FiniteGram.physicalStrain_nonnegative p k (basis n)

private def packet (i : Fin 8) : Polynomial ℚ :=
  ∑ j : Fin 8, monomial j.val (legendreCoefficients i j)

private theorem packet_recurrence (n : Fin 6) :
    C ((n.val : ℚ) + 2) * packet ⟨n.val + 2, by omega⟩ =
      C (2 * (n.val : ℚ) + 3) * (C 2 * X - 1) * packet ⟨n.val + 1, by omega⟩ -
        C ((n.val : ℚ) + 1) * packet ⟨n.val, by omega⟩ := by
  fin_cases n
  all_goals apply Polynomial.funext
  all_goals intro r
  all_goals norm_num [packet, legendreCoefficients, Fin.sum_univ_succ]
  all_goals ring

private theorem ordinary_packet_of_lt :
    ∀ n (small : n < 8), ordinary n = packet ⟨n, small⟩ := by
  apply Nat.twoStepInduction
  · intro small
    apply Polynomial.funext
    intro r
    norm_num [ordinary, packet, legendreCoefficients, Fin.sum_univ_succ]
  · intro small
    apply Polynomial.funext
    intro r
    norm_num [ordinary, packet, legendreCoefficients, Fin.sum_univ_succ]
    all_goals ring
  · intro n previous current small
    have stepIndex : n < 6 := by omega
    have denominator : (n : ℚ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ (C_ne_zero.mpr denominator)
    rw [ordinary_recurrence, current (by omega), previous (by omega)]
    exact (packet_recurrence ⟨n, stepIndex⟩).symm

private theorem ordinary_first_eight (i : Fin 8) : ordinary i.val = packet i :=
  ordinary_packet_of_lt i.val i.isLt

theorem ordinary_first_eight_coefficients (i j : Fin 8) :
    (ordinary i.val).coeff j.val = legendreCoefficients i j := by
  classical
  rw [ordinary_first_eight]
  simp [packet, finsetSum_coeff, coeff_monomial, ← Fin.ext_iff]

private theorem doublePrimitive_first_eight (i : Fin 8) :
    doublePrimitive (ordinary i.val) =
      Navier.FreeSurfaceResponse.doublePrimitive (legendreCoefficients i) := by
  have bound : (ordinary i.val).degree < (8 : WithBot ℕ) := by
    rw [degree_eq_natDegree (ordinary_degree_nonzero i.val).2, ordinary_natDegree]
    exact_mod_cast i.isLt
  rw [doublePrimitive, ← Polynomial.sum_fin _ (by intro j; simp) bound]
  unfold Navier.FreeSurfaceResponse.doublePrimitive
  apply Finset.sum_congr rfl
  intro j inside
  rw [ordinary_first_eight_coefficients]

theorem poloidal_first_eight (i : Fin 8) :
    (basis 8 i).polynomial = (Navier.FreeSurfaceResponse.poloidal i).polynomial := by
  have primitive := doublePrimitive_first_eight i
  fin_cases i
  all_goals simp_all [basis, poloidal, Navier.FreeSurfaceResponse.poloidal,
    doublePrimitiveProfile]

namespace Examples

theorem zero_mass_positive (p : Parameters) (k : Frequency) :
    (FiniteGram.mass p k (basis 0)).PosDef := mass_positive p k 0

theorem one_shape : (basis 1 0).polynomial = X ^ 2 := rfl

theorem one_mass_positive (p : Parameters) (k : Frequency) :
    (FiniteGram.mass p k (basis 1)).PosDef := mass_positive p k 1

theorem two_shapes (i : Fin 2) : basis 2 i = initialBasis i := by
  fin_cases i <;> rfl

theorem two_mass_positive (p : Parameters) (k : Frequency) :
    (FiniteGram.mass p k (basis 2)).PosDef := mass_positive p k 2

end Examples

end
end Navier.FreeSurfaceResponse.IntegratedLegendre
