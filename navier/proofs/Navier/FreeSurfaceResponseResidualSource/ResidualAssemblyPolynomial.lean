import Navier.FreeSurfaceResponseResidualSource.PrimitiveAssembly
import Navier.FreeSurfaceResponse.ResidualPolynomial

/-! The accepted source coefficient and primitive integers are coefficients
of the complete stored polynomial and its rational backward primitives. The
construction uses all stored slots and gives no physical meaning to them. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyPolynomial

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open PrimitiveAssembly (coefficientValue primitiveValue primitiveDenominator
  once_guard_divisible twice_guard_divisible boundary_guard_divisible)
open Navier.FreeSurfaceResponse ResidualPolynomial
open Navier.Semantics FreeSurfacePolynomialDenotation

noncomputable section

def coefficientPolynomial {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time derivative : Nat) (timeDerivative : Bool) : Polynomial ℚ :=
  ∑ index ∈ Finset.range N.val,
    Polynomial.monomial index (coefficientValue polynomial time index derivative timeDerivative : ℚ)

theorem coefficientValue_outside {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time depth derivative : Nat) (timeDerivative : Bool) (outside : N.val ≤ depth) :
    coefficientValue polynomial time depth derivative timeDerivative = 0 := by
  unfold coefficientValue
  have power_outside : ¬depth+derivative < N.val := by omega
  simp [power_outside]

theorem coefficientPolynomial_coeff {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time depth derivative : Nat) (timeDerivative : Bool) :
    (coefficientPolynomial polynomial time derivative timeDerivative).coeff depth =
      (coefficientValue polynomial time depth derivative timeDerivative : ℚ) := by
  classical
  simp only [coefficientPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases inside : depth < N.val
  · simp only [Finset.sum_ite_eq', Finset.mem_range, if_pos inside]
  · simp only [Finset.sum_ite_eq', Finset.mem_range, if_neg inside,
      coefficientValue_outside polynomial time depth derivative timeDerivative (by omega), Int.cast_zero]

theorem coefficientValue_derivative {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time depth derivative : Nat) (timeDerivative : Bool) :
    coefficientValue polynomial time depth derivative timeDerivative =
      coefficientValue polynomial time (depth+derivative) 0 timeDerivative *
        (depth+derivative).descFactorial derivative := by
  unfold coefficientValue
  simp only [Nat.add_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one]
  split_ifs <;> simp only [zero_mul]

theorem coefficientPolynomial_derivative {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time derivative : Nat) (timeDerivative : Bool) :
    coefficientPolynomial polynomial time derivative timeDerivative =
      Polynomial.derivative^[derivative] (coefficientPolynomial polynomial time 0 timeDerivative) := by
  ext depth
  rw [coefficientPolynomial_coeff, Polynomial.coeff_iterate_derivative, coefficientPolynomial_coeff,
    coefficientValue_derivative]
  push_cast
  simp only [nsmul_eq_mul]
  ring

theorem moment_coefficientPolynomial {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time derivative : Nat) (timeDerivative : Bool) :
    Navier.FreeSurfaceResponse.moment (coefficientPolynomial polynomial time derivative timeDerivative) =
      ∑ index ∈ Finset.range N.val,
        (coefficientValue polynomial time index derivative timeDerivative : ℚ) / (index+1) := by
  rw [coefficientPolynomial, ResidualMoments.moment_sum]
  simp only [moment_monomial]

private theorem secondMoment_sum {ι : Type} (indices : Finset ι) (term : ι → Polynomial ℚ) :
    secondMoment (∑ index ∈ indices, term index) = ∑ index ∈ indices, secondMoment (term index) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [secondMoment]
  | @insert index indices outside ih => simp only [Finset.sum_insert outside, secondMoment_add, ih]

theorem secondMoment_coefficientPolynomial {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time derivative : Nat) (timeDerivative : Bool) :
    secondMoment (coefficientPolynomial polynomial time derivative timeDerivative) =
      ∑ index ∈ Finset.range N.val,
        (coefficientValue polynomial time index derivative timeDerivative : ℚ) / (index+2) := by
  rw [coefficientPolynomial, secondMoment_sum]
  simp only [secondMoment, Polynomial.sum_monomial_index, zero_div]

private theorem weighted_sum (count scale : Nat) (denominator : Nat → Nat) (term : Nat → ℤ)
    (divides : ∀ index, index < count → denominator index ∣ scale) :
    ((∑ index ∈ Finset.range count, ((scale / denominator index : Nat) : ℤ) * term index : ℤ) : ℚ) =
      (scale : ℚ) * ∑ index ∈ Finset.range count, (term index : ℚ) / (denominator index : ℚ) := by
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index inside
  rw [Nat.cast_div_charZero (divides index (Finset.mem_range.mp inside))]
  ring

private theorem backward_positive (polynomial : Polynomial ℚ) (depth : Nat) (positive : 0 < depth) :
    (backwardRat polynomial).coeff depth = -polynomial.coeff (depth-1) / (depth : ℚ) := by
  have power : depth-1+1 = depth := by omega
  have rational_power : ((depth-1 : Nat) : ℚ)+1 = (depth : ℚ) := by exact_mod_cast power
  simpa only [power, rational_power] using backward_coefficient polynomial (depth-1)

private theorem twice_backward_interior (polynomial : Polynomial ℚ) (depth : Nat) (positive : 2 ≤ depth) :
    (backwardRat (backwardRat polynomial)).coeff depth =
      polynomial.coeff (depth-2) / (((depth-1 : Nat) : ℚ) * (depth : ℚ)) := by
  have first : depth-2+1 = depth-1 := by omega
  have second : depth-2+2 = depth := by omega
  have rational_first : ((depth-2 : Nat) : ℚ)+1 = ((depth-1 : Nat) : ℚ) := by exact_mod_cast first
  have rational_second : ((depth-2 : Nat) : ℚ)+2 = (depth : ℚ) := by exact_mod_cast second
  simpa only [second, rational_first, rational_second] using twice_backward_coefficient polynomial (depth-2)

theorem primitiveValue_polynomial {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time depth derivative : Nat) (timeDerivative twice : Bool)
    (width : N.val ≤ 10) (depth_bound : depth ≤ 11) :
    (primitiveValue polynomial time depth derivative timeDerivative twice : ℚ) =
      (PrimitiveAssembly.primitiveScale twice : ℚ) *
        (if twice then backwardRat (backwardRat (coefficientPolynomial polynomial time derivative timeDerivative))
        else backwardRat (coefficientPolynomial polynomial time derivative timeDerivative)).coeff depth := by
  by_cases zero : depth = 0
  · subst depth
    cases twice with
    | false =>
      simp only [primitiveValue, Bool.false_eq_true, ↓reduceIte, PrimitiveAssembly.primitiveScale]
      rw [backward_constant, moment_coefficientPolynomial]
      simpa only [Nat.cast_add, Nat.cast_one] using weighted_sum N.val 27720 (fun index => index+1)
        (fun index => coefficientValue polynomial time index derivative timeDerivative)
        (fun index inside => once_guard_divisible _ (by omega) (by omega))
    | true =>
      simp only [primitiveValue, ↓reduceIte, PrimitiveAssembly.primitiveScale]
      rw [twice_backward_constant, secondMoment_coefficientPolynomial]
      simpa only [Nat.cast_add, Nat.cast_ofNat] using weighted_sum N.val (27720^2) (fun index => index+2)
        (fun index => coefficientValue polynomial time index derivative timeDerivative)
        (fun index inside => by
          have divisibility := boundary_guard_divisible 0 index true (by omega)
          simpa only [primitiveDenominator, PrimitiveAssembly.primitiveScale, ↓reduceIte] using divisibility)
  · cases twice with
    | false =>
      have positive : 0 < depth := by omega
      simp only [primitiveValue, if_neg zero, Bool.false_eq_true, ↓reduceIte,
        PrimitiveAssembly.primitiveScale, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      rw [backward_positive _ depth positive, coefficientPolynomial_coeff,
        Nat.cast_div_charZero (once_guard_divisible _ positive depth_bound)]
      push_cast
      ring
    | true =>
      by_cases one : depth = 1
      · subst depth
        simp only [primitiveValue, Nat.one_ne_zero, ↓reduceIte, PrimitiveAssembly.primitiveScale, Int.cast_neg]
        rw [twice_backward_linear, moment_coefficientPolynomial]
        have same := weighted_sum N.val (27720^2) (fun index => index+1)
          (fun index => coefficientValue polynomial time index derivative timeDerivative)
          (fun index inside => by
            have divisibility := boundary_guard_divisible 1 index true (by omega)
            simpa only [primitiveDenominator, PrimitiveAssembly.primitiveScale, Nat.one_ne_zero,
              ↓reduceIte] using divisibility)
        rw [same]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      · have positive : 2 ≤ depth := by omega
        simp only [primitiveValue, if_neg zero, ↓reduceIte, if_neg one,
          PrimitiveAssembly.primitiveScale, Int.cast_mul, Int.cast_natCast]
        rw [twice_backward_interior _ depth positive, coefficientPolynomial_coeff,
          Nat.cast_div_charZero (twice_guard_divisible _ positive depth_bound)]
        push_cast
        ring

end
end Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyPolynomial
