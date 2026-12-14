import Navier.FreeSurfaceResponseResidualSource.PoloidalAssembly
import Navier.FreeSurfaceResponseResidualSource.TransverseAssembly
import Navier.FreeSurfaceResponseResidualSource.KinematicAssembly
import Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyPolynomial
import Navier.FreeSurfaceResponse.ResidualScaling

/-! Actual successful residual calls denote coefficients of the complete
cleared rational residual polynomials. Stored factors and reconstructed arrays
still require the owner's physical identification; no coefficient result is
supplied as a premise of these source-call statements. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyDenotation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ResidualAssemblyCore ResidualAssemblyPolynomial
open LoadAssembly
open Navier.FreeSurfaceResponse ResidualPolynomial
open Navier.Semantics FreeSurfacePolynomialDenotation

noncomputable section

theorem primitiveScale_compat (twice : Bool) :
    (PrimitiveAssembly.primitiveScale twice : ℚ) =
      (ResidualScaling.primitiveScale : ℚ) ^ (if twice then 2 else 1) := by
  cases twice <;> norm_num [PrimitiveAssembly.primitiveScale, ResidualScaling.primitiveScale]

theorem loadValue_basisScale (receipt : Receipt) (inputs : assembly.Inputs)
    (mode : Fin 3) (phase : Fin 2) (time : Nat) (component : Fin 3) :
    loadValue receipt inputs mode phase time component =
      (ResidualScaling.basisScale : ℚ) * 2^inputs.fractional_bits.val *
        affineLoad receipt mode phase time component := rfl

theorem loadValue_rescaled (receipt : Receipt) (inputs : assembly.Inputs)
    (mode : Fin 3) (phase : Fin 2) (time : Nat) (component : Fin 3) :
    loadValue receipt inputs mode phase time component /
        ((ResidualScaling.basisScale : ℚ) * 2^inputs.fractional_bits.val) =
      affineLoad receipt mode phase time component := by
  rw [loadValue_basisScale]
  have nonzero : (ResidualScaling.basisScale : ℚ) * 2^inputs.fractional_bits.val ≠ 0 :=
    mul_ne_zero (by norm_num [ResidualScaling.basisScale]) (pow_ne_zero _ (by norm_num))
  rw [div_eq_iff nonzero]
  ring

def primitivePolynomial {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time derivative : Nat) (timeDerivative twice : Bool) : Polynomial ℚ :=
  (PrimitiveAssembly.primitiveScale twice : ℚ) •
    if twice then backwardRat (backwardRat (coefficientPolynomial polynomial time derivative timeDerivative))
    else backwardRat (coefficientPolynomial polynomial time derivative timeDerivative)

theorem primitivePolynomial_coeff {N : Usize} (polynomial : PrimitiveAssembly.Polynomial N)
    (time depth derivative : Nat) (timeDerivative twice : Bool)
    (width : N.val ≤ 10) (depth_bound : depth ≤ 11) :
    (primitivePolynomial polynomial time derivative timeDerivative twice).coeff depth =
      (PrimitiveAssembly.primitiveValue polynomial time depth derivative timeDerivative twice : ℚ) := by
  rw [primitivePolynomial, Polynomial.coeff_smul, smul_eq_mul]
  exact (primitiveValue_polynomial polynomial time depth derivative timeDerivative twice width depth_bound).symm

def poloidalInteriorPolynomial (workspace : Workspace) (time : Nat) : Polynomial ℚ :=
  (pFactor workspace.factors 0 : ℚ) • primitivePolynomial workspace.w time 0 true true +
  (pFactor workspace.factors 1 : ℚ) • primitivePolynomial workspace.w time 1 true false +
  (pFactor workspace.factors 2 : ℚ) • primitivePolynomial workspace.w time 1 false false +
  (pFactor workspace.factors 3 : ℚ) •
    ((natural workspace.factors.s4 : ℚ) • coefficientPolynomial workspace.w time 2 false +
      (natural workspace.factors.a : ℚ) • coefficientPolynomial workspace.w time 0 false) +
  (pFactor workspace.factors 4 : ℚ) •
    ((natural workspace.factors.s4 : ℚ) • primitivePolynomial workspace.w time 2 false true +
      (natural workspace.factors.a : ℚ) • primitivePolynomial workspace.w time 0 false true)

theorem poloidalInteriorPolynomial_coeff (workspace : Workspace) (time depth : Nat)
    (depth_bound : depth ≤ 11) :
    (poloidalInteriorPolynomial workspace time).coeff depth =
      (PoloidalInteriorAssembly.interiorValue workspace time depth : ℚ) := by
  have primitives (derivative : Nat) (timeDerivative twice : Bool) :=
    primitivePolynomial_coeff workspace.w time depth derivative timeDerivative twice (by decide) depth_bound
  simp only [poloidalInteriorPolynomial, Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
    primitives, coefficientPolynomial_coeff, PoloidalInteriorAssembly.interiorValue,
    Int.cast_add, Int.cast_mul]
  ring

private theorem normalProfile_coeff (depth : Nat) :
    (backwardRat (1 : Polynomial ℚ)).coeff depth =
      if depth = 0 then 1 else if depth = 1 then -1 else 0 := by
  cases depth with
  | zero => simp [backward_constant, moment_one]
  | succ depth =>
    rw [backward_coefficient]
    by_cases zero : depth = 0
    · subst depth
      norm_num
    · simp [Polynomial.coeff_one, zero]

def poloidalPolynomial (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode : Fin 3) (phase : Fin 2) (time : Nat) : Polynomial ℚ :=
  poloidalInteriorPolynomial workspace time +
    PoloidalAssembly.normalValue receipt inputs workspace mode phase time • backwardRat 1 +
    Polynomial.C (PoloidalAssembly.shearCorrection receipt inputs workspace mode phase time 0)

theorem poloidalPolynomial_coeff (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode : Fin 3) (phase : Fin 2) (time depth : Nat) (depth_bound : depth ≤ 11) :
    (poloidalPolynomial receipt inputs workspace mode phase time).coeff depth =
      PoloidalAssembly.poloidalValue receipt inputs workspace mode phase time depth := by
  simp only [poloidalPolynomial, Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
    poloidalInteriorPolynomial_coeff workspace time depth depth_bound, normalProfile_coeff,
    Polynomial.coeff_C]
  by_cases zero : depth = 0
  · subst depth
    simp [PoloidalAssembly.poloidalValue]
  · by_cases one : depth = 1
    · subst depth
      simp [PoloidalAssembly.poloidalValue, PoloidalAssembly.shearCorrection]
    · have outside : ¬depth < 2 := by omega
      simp [PoloidalAssembly.poloidalValue, PoloidalAssembly.shearCorrection, zero, one, outside]

def transversePolynomial (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode : Fin 3) (phase : Fin 2) (time : Nat) : Polynomial ℚ :=
  (tFactor workspace.factors 0 : ℚ) • primitivePolynomial workspace.chi time 0 true false +
  (tFactor workspace.factors 1 : ℚ) • coefficientPolynomial workspace.chi time 1 false +
  (tFactor workspace.factors 2 : ℚ) • primitivePolynomial workspace.chi time 0 false false -
  Polynomial.C (projectedLoadValue receipt inputs mode phase time true * (tFactor workspace.factors 3 : ℚ))

theorem transversePolynomial_coeff (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode : Fin 3) (phase : Fin 2) (time depth : Nat) (depth_bound : depth ≤ 9) :
    (transversePolynomial receipt inputs workspace mode phase time).coeff depth =
      TransverseAssembly.transverseValue receipt inputs workspace mode phase time depth := by
  have primitives (derivative : Nat) (timeDerivative twice : Bool) :=
    primitivePolynomial_coeff workspace.chi time depth derivative timeDerivative twice (by decide) (by omega)
  simp only [transversePolynomial, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_smul,
    smul_eq_mul, primitives, coefficientPolynomial_coeff, Polynomial.coeff_C,
    TransverseAssembly.transverseValue, TransverseAssembly.interiorValue, Int.cast_add, Int.cast_mul]
  split_ifs <;> ring

theorem polynomial_top (workspace : Workspace) (time : Nat) :
    (coefficientPolynomial workspace.w time 0 false).eval 1 =
      (KinematicAssembly.topPrefix workspace.w time 10 : ℚ) := by
  simp only [coefficientPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    one_pow, mul_one, KinematicAssembly.topPrefix, Int.cast_sum]
  rfl

theorem kinematicValue_polynomial (inputs : assembly.Inputs) (workspace : Workspace) (time : Nat) :
    (KinematicAssembly.kinematicValue inputs workspace time : ℚ) =
      ResidualPolynomial.kinematic
        ((KinematicAssembly.rateValue workspace time : ℚ) * (inputValue inputs 7 : ℚ))
        ((inputValue inputs 6 : ℚ) • coefficientPolynomial workspace.w time 0 false) := by
  simp only [KinematicAssembly.kinematicValue, Int.cast_sub, Int.cast_mul,
    ResidualPolynomial.kinematic, Polynomial.eval_smul, smul_eq_mul, polynomial_top]
  ring

theorem poloidal_denotation (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode phase time depth : Usize) (bits_bound : inputs.fractional_bits.val < 256)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2)
    (time_bound : time.val ≤ 2) (depth_bound : depth.val ≤ 11) (output : Integer64)
    (called : assembly.poloidal receipt inputs workspace mode phase time depth = ok (.Ok output)) :
    rational output = (poloidalPolynomial receipt inputs workspace ⟨mode.val, mode_bound⟩
      ⟨phase.val, phase_bound⟩ time.val).coeff depth.val := by
  rw [poloidalPolynomial_coeff _ _ _ _ _ _ _ depth_bound]
  exact PoloidalAssembly.poloidal_successful receipt inputs workspace mode phase time depth bits_bound mode_bound phase_bound time_bound depth_bound output called

theorem transverse_denotation (receipt : Receipt) (inputs : assembly.Inputs) (workspace : Workspace)
    (mode phase time depth : Usize) (bits_bound : inputs.fractional_bits.val < 256)
    (mode_bound : mode.val < 3) (phase_bound : phase.val < 2)
    (time_bound : time.val ≤ 2) (depth_bound : depth.val ≤ 9) (output : Integer64)
    (called : assembly.transverse receipt inputs workspace mode phase time depth = ok (.Ok output)) :
    rational output = (transversePolynomial receipt inputs workspace ⟨mode.val, mode_bound⟩
      ⟨phase.val, phase_bound⟩ time.val).coeff depth.val := by
  rw [transversePolynomial_coeff _ _ _ _ _ _ _ depth_bound]
  exact TransverseAssembly.transverse_successful receipt inputs workspace mode phase time depth bits_bound mode_bound phase_bound time_bound depth_bound output called

theorem kinematic_denotation (inputs : assembly.Inputs) (workspace : Workspace) (time : Usize)
    (time_bound : time.val ≤ 2) (output : Integer64)
    (called : assembly.kinematic inputs workspace time = ok (.Ok output)) :
    rational output = ResidualPolynomial.kinematic
      ((KinematicAssembly.rateValue workspace time.val : ℚ) * (inputValue inputs 7 : ℚ))
      ((inputValue inputs 6 : ℚ) • coefficientPolynomial workspace.w time.val 0 false) := by
  have integer := KinematicAssembly.kinematic_successful inputs workspace time time_bound output called
  have value : rational output = (KinematicAssembly.kinematicValue inputs workspace time.val : ℚ) := by
    change (SignedArithmetic.denote output : ℚ) = _
    exact_mod_cast integer
  rw [value]
  exact kinematicValue_polynomial inputs workspace time.val

end
end Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyDenotation
