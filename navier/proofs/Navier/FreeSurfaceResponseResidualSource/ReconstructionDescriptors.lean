import Navier.FreeSurfaceResponseResidualSource.FunsParts.Reconstruction
import Navier.FreeSurfaceResponse.Enrichment

/-! Direct qualification of the residual descriptor table against the accepted
pure polynomial family. This avoids importing a second historical source model. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.ReconstructionDescriptors

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response

def argument {n : Nat} (index : Fin n) (bound : n ≤ 10) : Usize :=
  Usize.ofNatCore index.val (by have := index.isLt; scalar_tac)

private def arrayAt {α : Type} {N : Usize} (words : Array α N) (index : Fin N.val) : α :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

private theorem read_array {α : Type} {N : Usize} (words : Array α N) (index : Usize) (bound : index.val < N.val) :
    Array.index_usize words index = ok (arrayAt words ⟨index.val, bound⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Array.index_usize_spec words index (by simpa using bound))
  have exact_value : value = arrayAt words ⟨index.val, bound⟩ := same
  simpa only [exact_value] using called

def rationalValue (coefficient : basis.RationalCoefficient) : ℚ :=
  (coefficient.numerator.val : ℚ) / coefficient.denominator.val

def Bounded (coefficient : basis.RationalCoefficient) : Prop :=
  -20000 ≤ coefficient.numerator.val ∧ coefficient.numerator.val ≤ 20000 ∧
    0 < coefficient.denominator.val ∧ coefficient.denominator.val ≤ 72 ∧ coefficient.denominator.val ∣ 2520

private def small (value : Nat) (bounded : value ≤ 72) : Usize :=
  Usize.ofNatCore value (by scalar_tac)

private theorem add_small (left right : Usize) (bounded : left.val + right.val ≤ 72) :
    left + right = ok (small (left.val + right.val) bounded) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Usize.add_spec (x := left) (y := right) (by scalar_tac))
  have equal : value = small (left.val + right.val) bounded := UScalar.eq_imp _ _ same
  simpa only [equal] using called

private theorem sub_small (left right : Usize) (bounded : left.val ≤ 72) (ordered : right.val ≤ left.val) :
    left - right = ok (small (left.val - right.val) (by omega)) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Usize.sub_spec (x := left) (y := right) ordered)
  have equal : value = small (left.val - right.val) (by omega) := UScalar.eq_imp _ _ same.1
  simpa only [equal] using called

private theorem mul_small (left right : Usize) (bounded : left.val * right.val ≤ 72) :
    left * right = ok (small (left.val * right.val) bounded) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Usize.mul_spec (x := left) (y := right) (by scalar_tac))
  have equal : value = small (left.val * right.val) bounded := UScalar.eq_imp _ _ same
  simpa only [equal] using called


private theorem poloidal_exists (index : Fin 8) (depth : Fin 10) :
    ∃ coefficient, basis.poloidal_coefficient (argument index (by decide)) (argument depth (by decide)) =
      ok (some coefficient) ∧ Bounded coefficient ∧
        rationalValue coefficient = (Navier.FreeSurfaceResponse.poloidal index).polynomial.coeff depth.val := by
  fin_cases index <;> fin_cases depth
  all_goals norm_num [basis.poloidal_coefficient, MAX_VERTICAL, basis.LEGENDRE, argument,
    add_small, sub_small, mul_small, small, UScalar.eq_equiv, read_array, arrayAt, Array.make, lift,
    rationalValue, Bounded, UScalar.cast_val_mod_pow_of_inBounds_eq,
    Navier.FreeSurfaceResponse.poloidal, Navier.FreeSurfaceResponse.beta0,
    Navier.FreeSurfaceResponse.beta1, Navier.FreeSurfaceResponse.doublePrimitiveProfile,
    Navier.FreeSurfaceResponse.doublePrimitive, Navier.FreeSurfaceResponse.legendreCoefficients,
    Fin.sum_univ_succ, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]

private theorem transverse_exists (index : Fin 8) (depth : Fin 9) :
    ∃ coefficient, basis.transverse_coefficient (argument index (by decide)) (argument depth (by decide)) =
      ok (some coefficient) ∧ Bounded coefficient ∧
        rationalValue coefficient =
          (Navier.FreeSurfaceResponse.transversePotential index).polynomial.derivative.coeff depth.val := by
  fin_cases index <;> fin_cases depth
  all_goals norm_num [basis.transverse_coefficient, MAX_VERTICAL, basis.LEGENDRE, argument,
    sub_small, small, UScalar.eq_equiv, read_array, arrayAt, Array.make, lift,
    rationalValue, Bounded, UScalar.cast_val_mod_pow_of_inBounds_eq,
    Navier.FreeSurfaceResponse.transversePotential, Navier.FreeSurfaceResponse.doublePrimitiveProfile,
    Navier.FreeSurfaceResponse.doublePrimitive, Navier.FreeSurfaceResponse.legendreCoefficients,
    Fin.sum_univ_succ, Polynomial.coeff_derivative, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]

def poloidalDescriptor (index : Fin 8) (depth : Fin 10) : basis.RationalCoefficient :=
  Classical.choose (poloidal_exists index depth)

def transverseDescriptor (index : Fin 8) (depth : Fin 9) : basis.RationalCoefficient :=
  Classical.choose (transverse_exists index depth)

theorem poloidal_call (index depth : Usize) (inside : index.val < 8) (bound : depth.val < 10) :
    basis.poloidal_coefficient index depth = ok (some (poloidalDescriptor ⟨index.val, inside⟩ ⟨depth.val, bound⟩)) := by
  have called := (Classical.choose_spec (poloidal_exists ⟨index.val, inside⟩ ⟨depth.val, bound⟩)).1
  have i : argument ⟨index.val, inside⟩ (by decide) = index := UScalar.eq_imp _ _ rfl
  have d : argument ⟨depth.val, bound⟩ (by decide) = depth := UScalar.eq_imp _ _ rfl
  simpa only [i, d, poloidalDescriptor] using called

theorem transverse_call (index depth : Usize) (inside : index.val < 8) (bound : depth.val < 9) :
    basis.transverse_coefficient index depth = ok (some (transverseDescriptor ⟨index.val, inside⟩ ⟨depth.val, bound⟩)) := by
  have called := (Classical.choose_spec (transverse_exists ⟨index.val, inside⟩ ⟨depth.val, bound⟩)).1
  have i : argument ⟨index.val, inside⟩ (by decide) = index := UScalar.eq_imp _ _ rfl
  have d : argument ⟨depth.val, bound⟩ (by decide) = depth := UScalar.eq_imp _ _ rfl
  simpa only [i, d, transverseDescriptor] using called

theorem poloidal_bounds (index : Fin 8) (depth : Fin 10) : Bounded (poloidalDescriptor index depth) :=
  (Classical.choose_spec (poloidal_exists index depth)).2.1

theorem transverse_bounds (index : Fin 8) (depth : Fin 9) : Bounded (transverseDescriptor index depth) :=
  (Classical.choose_spec (transverse_exists index depth)).2.1

theorem poloidal_value (index : Fin 8) (depth : Fin 10) :
    rationalValue (poloidalDescriptor index depth) = (Navier.FreeSurfaceResponse.poloidal index).polynomial.coeff depth.val :=
  (Classical.choose_spec (poloidal_exists index depth)).2.2

theorem transverse_value (index : Fin 8) (depth : Fin 9) :
    rationalValue (transverseDescriptor index depth) =
      (Navier.FreeSurfaceResponse.transversePotential index).polynomial.derivative.coeff depth.val :=
  (Classical.choose_spec (transverse_exists index depth)).2.2

end
end Navier.FreeSurfaceResponseResidualSource.ReconstructionDescriptors
