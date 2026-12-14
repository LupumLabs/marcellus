import Navier.FreeSurfaceResponseSource.Funs
import Navier.FreeSurfaceResponseSource.Capture
import Navier.FreeSurfaceResponse.Enrichment

/-! The actual emitted rational-coefficient lookups denote the qualified finite
polynomial family. These theorems do not certify the numerical proposal solve. -/

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceResponseSource.Basis

open NavierFreeSurfaceResponseSource free_surface.response
open Polynomial
open scoped BigOperators

def argument {n : ℕ} (i : Fin n) (bounded : n ≤ 10) : Usize :=
  Usize.ofNatCore i.val (by have := i.isLt; scalar_tac)

@[simp] theorem argument_val {n : ℕ} (i : Fin n) (bounded : n ≤ 10) :
    (argument i bounded).val = i.val := rfl

def rationalValue (coefficient : basis.RationalCoefficient) : ℚ :=
  (coefficient.numerator.val : ℚ) / (coefficient.denominator.val : ℚ)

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

theorem poloidal_call (index : Fin 8) (power : Fin 10) :
    ∃ coefficient,
      basis.poloidal_coefficient (argument index (by decide)) (argument power (by decide)) =
        ok (some coefficient) ∧
      0 < coefficient.denominator.val ∧
      rationalValue coefficient = (Navier.FreeSurfaceResponse.poloidal index).polynomial.coeff power.val := by
  fin_cases index <;> fin_cases power
  all_goals norm_num [basis.poloidal_coefficient, MAX_VERTICAL, basis.LEGENDRE, argument,
    add_small, sub_small, mul_small, smallWord, UScalar.eq_equiv,
    Capture.read_array, Capture.arrayAt, Array.make, lift, rationalValue,
    UScalar.cast_val_mod_pow_of_inBounds_eq,
    Navier.FreeSurfaceResponse.poloidal, Navier.FreeSurfaceResponse.beta0,
    Navier.FreeSurfaceResponse.beta1, Navier.FreeSurfaceResponse.doublePrimitiveProfile,
    Navier.FreeSurfaceResponse.doublePrimitive, Navier.FreeSurfaceResponse.legendreCoefficients,
    Fin.sum_univ_succ, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]

theorem transverse_call (index : Fin 8) (power : Fin 9) :
    ∃ coefficient,
      basis.transverse_coefficient (argument index (by decide)) (argument power (by decide)) =
        ok (some coefficient) ∧
      0 < coefficient.denominator.val ∧
      rationalValue coefficient =
        (Navier.FreeSurfaceResponse.transversePotential index).polynomial.derivative.coeff power.val := by
  fin_cases index <;> fin_cases power
  all_goals norm_num [basis.transverse_coefficient, MAX_VERTICAL, basis.LEGENDRE, argument,
    sub_small, smallWord, UScalar.eq_equiv,
    Capture.read_array, Capture.arrayAt, Array.make, lift, rationalValue,
    UScalar.cast_val_mod_pow_of_inBounds_eq,
    Navier.FreeSurfaceResponse.transversePotential,
    Navier.FreeSurfaceResponse.doublePrimitiveProfile, Navier.FreeSurfaceResponse.doublePrimitive,
    Navier.FreeSurfaceResponse.legendreCoefficients, Fin.sum_univ_succ,
    Polynomial.coeff_derivative, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]

theorem poloidal_none (index power : Usize) (outside : 8 ≤ index.val ∨ 9 < power.val) :
    basis.poloidal_coefficient index power = ok none := by
  by_cases badIndex : 8 ≤ index.val
  · simp [basis.poloidal_coefficient, MAX_VERTICAL, badIndex]
  · have badPower : 9 < power.val := by omega
    simp [basis.poloidal_coefficient, MAX_VERTICAL, badIndex, badPower,
      add_small, smallWord]

theorem transverse_none (index power : Usize) (outside : 8 ≤ index.val ∨ 8 < power.val) :
    basis.transverse_coefficient index power = ok none := by
  by_cases badIndex : 8 ≤ index.val
  · simp [basis.transverse_coefficient, MAX_VERTICAL, badIndex]
  · have badPower : 8 < power.val := by omega
    simp [basis.transverse_coefficient, MAX_VERTICAL, badIndex, badPower]

theorem poloidal_none_iff (index power : Usize) :
    basis.poloidal_coefficient index power = ok none ↔ 8 ≤ index.val ∨ 9 < power.val := by
  constructor
  · intro refused
    by_contra inside
    have indexBound : index.val < 8 := by omega
    have powerBound : power.val < 10 := by omega
    obtain ⟨coefficient, called, _⟩ := poloidal_call ⟨index.val, indexBound⟩ ⟨power.val, powerBound⟩
    have indexSame : argument ⟨index.val, indexBound⟩ (by decide) = index := UScalar.eq_imp _ _ rfl
    have powerSame : argument ⟨power.val, powerBound⟩ (by decide) = power := UScalar.eq_imp _ _ rfl
    rw [indexSame, powerSame, refused] at called
    cases called
  · exact poloidal_none index power

theorem transverse_none_iff (index power : Usize) :
    basis.transverse_coefficient index power = ok none ↔ 8 ≤ index.val ∨ 8 < power.val := by
  constructor
  · intro refused
    by_contra inside
    have indexBound : index.val < 8 := by omega
    have powerBound : power.val < 9 := by omega
    obtain ⟨coefficient, called, _⟩ := transverse_call ⟨index.val, indexBound⟩ ⟨power.val, powerBound⟩
    have indexSame : argument ⟨index.val, indexBound⟩ (by decide) = index := UScalar.eq_imp _ _ rfl
    have powerSame : argument ⟨power.val, powerBound⟩ (by decide) = power := UScalar.eq_imp _ _ rfl
    rw [indexSame, powerSame, refused] at called
    cases called
  · exact transverse_none index power

theorem poloidal_successful (index power : Usize) (coefficient : basis.RationalCoefficient)
    (actual : basis.poloidal_coefficient index power = ok (some coefficient)) :
    ∃ i : Fin 8, i.val = index.val ∧ power.val ≤ 9 ∧
      0 < coefficient.denominator.val ∧
      rationalValue coefficient = (Navier.FreeSurfaceResponse.poloidal i).polynomial.coeff power.val := by
  have inside : ¬ (8 ≤ index.val ∨ 9 < power.val) := by
    intro outside
    have refused := poloidal_none index power outside
    rw [actual] at refused
    cases refused
  have indexBound : index.val < 8 := by omega
  have powerBound : power.val < 10 := by omega
  obtain ⟨returned, called, positive, meaning⟩ := poloidal_call ⟨index.val, indexBound⟩ ⟨power.val, powerBound⟩
  have indexSame : argument ⟨index.val, indexBound⟩ (by decide) = index := UScalar.eq_imp _ _ rfl
  have powerSame : argument ⟨power.val, powerBound⟩ (by decide) = power := UScalar.eq_imp _ _ rfl
  rw [indexSame, powerSame, actual] at called
  have same : returned = coefficient := (Option.some.inj (Result.ok.inj called)).symm
  subst returned
  exact ⟨⟨index.val, indexBound⟩, rfl, by omega, positive, meaning⟩

theorem transverse_successful (index power : Usize) (coefficient : basis.RationalCoefficient)
    (actual : basis.transverse_coefficient index power = ok (some coefficient)) :
    ∃ i : Fin 8, i.val = index.val ∧ power.val ≤ 8 ∧
      0 < coefficient.denominator.val ∧
      rationalValue coefficient =
        (Navier.FreeSurfaceResponse.transversePotential i).polynomial.derivative.coeff power.val := by
  have inside : ¬ (8 ≤ index.val ∨ 8 < power.val) := by
    intro outside
    have refused := transverse_none index power outside
    rw [actual] at refused
    cases refused
  have indexBound : index.val < 8 := by omega
  have powerBound : power.val < 9 := by omega
  obtain ⟨returned, called, positive, meaning⟩ := transverse_call ⟨index.val, indexBound⟩ ⟨power.val, powerBound⟩
  have indexSame : argument ⟨index.val, indexBound⟩ (by decide) = index := UScalar.eq_imp _ _ rfl
  have powerSame : argument ⟨power.val, powerBound⟩ (by decide) = power := UScalar.eq_imp _ _ rfl
  rw [indexSame, powerSame, actual] at called
  have same : returned = coefficient := (Option.some.inj (Result.ok.inj called)).symm
  subst returned
  exact ⟨⟨index.val, indexBound⟩, rfl, by omega, positive, meaning⟩

theorem poloidal_denominator_positive (index power : Usize) (coefficient : basis.RationalCoefficient)
    (actual : basis.poloidal_coefficient index power = ok (some coefficient)) :
    0 < coefficient.denominator.val := by
  obtain ⟨_, _, _, positive, _⟩ := poloidal_successful index power coefficient actual
  exact positive

theorem transverse_denominator_positive (index power : Usize) (coefficient : basis.RationalCoefficient)
    (actual : basis.transverse_coefficient index power = ok (some coefficient)) :
    0 < coefficient.denominator.val := by
  obtain ⟨_, _, _, positive, _⟩ := transverse_successful index power coefficient actual
  exact positive

end Navier.FreeSurfaceResponseSource.Basis
