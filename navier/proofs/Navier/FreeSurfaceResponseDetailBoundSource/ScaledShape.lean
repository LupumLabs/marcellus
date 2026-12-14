import Navier.FreeSurfaceResponseSource.Basis

/-! Homogeneous integer jets at the actual depth `Z / S`, for the same
rational shapes returned by the source-derived coefficient lookup. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.FreeSurfaceResponseDetailBoundSource.ScaledShape

open Polynomial Navier.FreeSurfaceResponse
open NavierFreeSurfaceResponseSource free_surface.response
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def scaledJet (i : Fin 8) (d : ℕ) (Z S : ℝ) : ℝ :=
  ∑ p : Fin 10, if d ≤ p.val then
    5040 * ((poloidal i).polynomial.coeff p.val : ℝ) *
      (p.val.descFactorial d : ℝ) * Z ^ (p.val - d) * S ^ (8 - (p.val - d))
    else 0

theorem scaledJet_eq (i : Fin 8) (d : ℕ) (derivative : d = 1 ∨ d = 3)
    (Z S : ℝ) (nonzero : S ≠ 0) :
    scaledJet i d Z S = 5040 * S ^ 8 *
      ((Polynomial.derivative^[d]) (realPolynomial (poloidal i).polynomial)).eval (Z / S) := by
  rcases derivative with rfl | rfl
  all_goals fin_cases i
  all_goals norm_num [scaledJet, poloidal, beta0, beta1, doublePrimitiveProfile,
    doublePrimitive, legendreCoefficients, Fin.sum_univ_succ, realPolynomial,
    Function.iterate_succ_apply, Polynomial.derivative_monomial,
    Polynomial.coeff_monomial, Polynomial.coeff_X_pow]
  all_goals field_simp
  all_goals ring

private def smallWord (value : ℕ) (bounded : value ≤ 72) : Usize :=
  Usize.ofNatCore value (by scalar_tac)

private theorem add_small (left right : Usize) (bounded : left.val + right.val ≤ 72) :
    left + right = ok (smallWord (left.val + right.val) bounded) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Usize.add_spec (x := left) (y := right) (by scalar_tac))
  have equal : value = smallWord (left.val + right.val) bounded := UScalar.eq_imp _ _ same
  simpa only [equal] using called

private theorem sub_small (left right : Usize) (bounded : left.val ≤ 72)
    (ordered : right.val ≤ left.val) :
    left - right = ok (smallWord (left.val - right.val) (by omega)) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Usize.sub_spec (x := left) (y := right) ordered)
  have equal : value = smallWord (left.val - right.val) (by omega) := UScalar.eq_imp _ _ same.1
  simpa only [equal] using called

private theorem mul_small (left right : Usize) (bounded : left.val * right.val ≤ 72) :
    left * right = ok (smallWord (left.val * right.val) bounded) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Usize.mul_spec (x := left) (y := right) (by scalar_tac))
  have equal : value = smallWord (left.val * right.val) bounded := UScalar.eq_imp _ _ same
  simpa only [equal] using called

private theorem denominator_dvd (i : Fin 8) (p : Fin 10)
    (coefficient : basis.RationalCoefficient)
    (actual : basis.poloidal_coefficient
      (FreeSurfaceResponseSource.Basis.argument i (by decide))
      (FreeSurfaceResponseSource.Basis.argument p (by decide)) = ok (some coefficient)) :
    coefficient.denominator.val ∣ 5040 := by
  fin_cases i <;> fin_cases p
  all_goals norm_num [basis.poloidal_coefficient, MAX_VERTICAL, basis.LEGENDRE,
    FreeSurfaceResponseSource.Basis.argument, add_small, sub_small, mul_small, smallWord,
    UScalar.eq_equiv, FreeSurfaceResponseSource.Capture.read_array,
    FreeSurfaceResponseSource.Capture.arrayAt, Array.make, lift,
    UScalar.cast_val_mod_pow_of_inBounds_eq] at actual
  all_goals cases actual
  all_goals norm_num

theorem coefficient_integral (i : Fin 8) (p : Fin 10)
    (coefficient : basis.RationalCoefficient)
    (actual : basis.poloidal_coefficient
      (FreeSurfaceResponseSource.Basis.argument i (by decide))
      (FreeSurfaceResponseSource.Basis.argument p (by decide)) = ok (some coefficient)) :
    0 < coefficient.denominator.val ∧ coefficient.denominator.val ∣ 5040 ∧
      ((5040 / coefficient.denominator.val : ℕ) : ℝ) * (coefficient.numerator.val : ℝ) =
        5040 * ((poloidal i).polynomial.coeff p.val : ℝ) := by
  obtain ⟨j, same, _, positive, meaning⟩ :=
    FreeSurfaceResponseSource.Basis.poloidal_successful _ _ coefficient actual
  have sameIndex : j = i := Fin.ext (by simpa using same)
  subst j
  have divisor := denominator_dvd i p coefficient actual
  refine ⟨positive, divisor, ?_⟩
  have realMeaning : (coefficient.numerator.val : ℝ) / (coefficient.denominator.val : ℝ) =
      ((poloidal i).polynomial.coeff p.val : ℝ) := by
    have rationalMeaning : (coefficient.numerator.val : ℚ) / (coefficient.denominator.val : ℚ) =
        (poloidal i).polynomial.coeff p.val := by
      simpa only [FreeSurfaceResponseSource.Basis.rationalValue,
        FreeSurfaceResponseSource.Basis.argument_val] using meaning
    exact_mod_cast rationalMeaning
  have product : ((5040 / coefficient.denominator.val : ℕ) : ℝ) *
      (coefficient.denominator.val : ℝ) = 5040 := by
    exact_mod_cast Nat.div_mul_cancel divisor
  have denominatorNonzero : (coefficient.denominator.val : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt positive
  rw [← realMeaning, ← mul_div_assoc]
  apply (eq_div_iff denominatorNonzero).2
  calc
    ((5040 / coefficient.denominator.val : ℕ) : ℝ) * (coefficient.numerator.val : ℝ) *
        (coefficient.denominator.val : ℝ) =
      (((5040 / coefficient.denominator.val : ℕ) : ℝ) *
        (coefficient.denominator.val : ℝ)) * (coefficient.numerator.val : ℝ) := by ring
    _ = 5040 * (coefficient.numerator.val : ℝ) := by rw [product]

theorem coefficient_integral_successful (index power : Usize)
    (coefficient : basis.RationalCoefficient)
    (actual : basis.poloidal_coefficient index power = ok (some coefficient)) :
    ∃ i : Fin 8, i.val = index.val ∧ power.val ≤ 9 ∧
      0 < coefficient.denominator.val ∧ coefficient.denominator.val ∣ 5040 ∧
      ((5040 / coefficient.denominator.val : ℕ) : ℝ) * (coefficient.numerator.val : ℝ) =
        5040 * ((poloidal i).polynomial.coeff power.val : ℝ) := by
  obtain ⟨i, same, bounded, _, _⟩ :=
    FreeSurfaceResponseSource.Basis.poloidal_successful index power coefficient actual
  let p : Fin 10 := ⟨power.val, by omega⟩
  have indexSame : FreeSurfaceResponseSource.Basis.argument i (by decide) = index :=
    UScalar.eq_imp _ _ same
  have powerSame : FreeSurfaceResponseSource.Basis.argument p (by decide) = power :=
    UScalar.eq_imp _ _ rfl
  have integral := coefficient_integral i p coefficient (by simpa only [indexSame, powerSame] using actual)
  exact ⟨i, same, bounded, integral⟩

end
end Navier.FreeSurfaceResponseDetailBoundSource.ScaledShape
