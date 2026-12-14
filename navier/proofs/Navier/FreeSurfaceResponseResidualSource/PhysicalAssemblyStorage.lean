import Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyPolynomial

/-! Every completed residual column denotes the complete original physical
polynomial. Only completed prefixes are consumed; old unwritten storage has
no role in the field being identified. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyStorage

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual
open TraversalContext ResidualAssemblyCore ResidualAssemblyPolynomial
open PhysicalAssemblyPolynomial

theorem fp_slot {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base)
    (complete : ResidualPrefix.Completed receipt inputs visit base current 0) (power : Fin 3) (depth : Fin 12) :
    rational (readAt (readAt current.fp power) depth) =
      ChargeNormalization.poloidalDivisor inputs (ResidualPrefix.catalogueWord visit) *
        (poloidal receipt inputs context.setup visit power).coeff depth.val := by
  let index : Fin (ResidualPrefix.count 0) := ⟨12*power.val+depth.val, by
    change 12*power.val+depth.val < 36
    have := power.isLt
    have := depth.isLt
    omega⟩
  have value := complete.values index index.isLt
  have quotient : (12*power.val+depth.val)/12 = power.val := by have := depth.isLt; omega
  have remainder : (12*power.val+depth.val)%12 = depth.val := by have := depth.isLt; omega
  have actual : rational (readAt (readAt current.fp power) depth) =
      PoloidalAssembly.poloidalValue receipt inputs base (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power.val depth.val := by
    simpa [index, ResidualPrefix.stored, ResidualPrefix.target, quotient, remainder] using value
  rw [← ResidualAssemblyDenotation.poloidalPolynomial_coeff _ _ _ _ _ _ _ (by have := depth.isLt; omega),
    poloidal_cleared context, Polynomial.coeff_smul, smul_eq_mul] at actual
  exact actual

theorem ft_slot {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base)
    (complete : ResidualPrefix.Completed receipt inputs visit base current 1) (power : Fin 3) (depth : Fin 10) :
    rational (readAt (readAt current.ft power) depth) = ChargeNormalization.transverseDivisor inputs *
      (transverse receipt inputs context.setup visit power).coeff depth.val := by
  let index : Fin (ResidualPrefix.count 1) := ⟨10*power.val+depth.val, by
    change 10*power.val+depth.val < 30
    have := power.isLt
    have := depth.isLt
    omega⟩
  have value := complete.values index index.isLt
  have quotient : (10*power.val+depth.val)/10 = power.val := by have := depth.isLt; omega
  have remainder : (10*power.val+depth.val)%10 = depth.val := by have := depth.isLt; omega
  have actual : rational (readAt (readAt current.ft power) depth) =
      TransverseAssembly.transverseValue receipt inputs base (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power.val depth.val := by
    simpa [index, ResidualPrefix.stored, ResidualPrefix.target, quotient, remainder] using value
  rw [← ResidualAssemblyDenotation.transversePolynomial_coeff _ _ _ _ _ _ _ (by have := depth.isLt; omega),
    transverse_cleared context, Polynomial.coeff_smul, smul_eq_mul] at actual
  exact actual

theorem kappa_slot {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base)
    (complete : ResidualPrefix.Completed receipt inputs visit base current 2) (power : Fin 3) :
    rational (readAt current.kappa power) = ChargeNormalization.kinematicDivisor inputs * kinematic receipt visit power := by
  let index : Fin (ResidualPrefix.count 2) := ⟨power.val, power.isLt⟩
  have value := complete.values index index.isLt
  have actual : rational (readAt current.kappa power) = (KinematicAssembly.kinematicValue inputs base power.val : ℚ) := by
    simpa [index, ResidualPrefix.stored, ResidualPrefix.target] using value
  exact actual.trans (kinematic_cleared context power)

private theorem stored_polynomial {N : Usize} (array : PrimitiveAssembly.Polynomial N) (power : Fin 3)
    (scale : ℚ) (polynomial : Polynomial ℚ) (width : N.val ≤ 12)
    (entries : ∀ depth : Fin N.val, rational (readAt (readAt array power) depth) = scale*polynomial.coeff depth.val)
    (support : ∀ depth, N.val ≤ depth → polynomial.coeff depth = 0) :
    coefficientPolynomial array power.val 0 false = scale • polynomial := by
  ext depth
  rw [coefficientPolynomial_coeff, Polynomial.coeff_smul, smul_eq_mul]
  by_cases inside : depth < N.val
  · have stored := stored_coefficient array (word power.val (by have := power.isLt; omega))
      (word depth (by omega)) power.isLt inside
    have same : SignedArithmetic.denote (readAt (readAt array power) ⟨depth, inside⟩) =
        PrimitiveAssembly.coefficientValue array power.val depth 0 false := by
      simpa only [word_val, Fin.eta] using stored
    rw [← same]
    exact entries ⟨depth, inside⟩
  · rw [coefficientValue_outside array power.val depth 0 false (by omega), Int.cast_zero,
      support depth (by omega), mul_zero]

theorem fp_polynomial {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base)
    (complete : ResidualPrefix.Completed receipt inputs visit base current 0) (power : Fin 3) :
    coefficientPolynomial current.fp power.val 0 false =
      ChargeNormalization.poloidalDivisor inputs (ResidualPrefix.catalogueWord visit) • poloidal receipt inputs context.setup visit power :=
  stored_polynomial _ _ _ _ (by decide) (fp_slot context complete power) (poloidal_support _ _ _ _ _)

theorem ft_polynomial {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base)
    (complete : ResidualPrefix.Completed receipt inputs visit base current 1) (power : Fin 3) :
    coefficientPolynomial current.ft power.val 0 false =
      ChargeNormalization.transverseDivisor inputs • transverse receipt inputs context.setup visit power :=
  stored_polynomial _ _ _ _ (by decide) (ft_slot context complete power) (transverse_support _ _ _ _ _)

theorem fp_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base)
    (complete : ResidualPrefix.Completed receipt inputs visit base current 0) (power : Fin 3) :
    (ChargeNormalization.poloidalDivisor inputs (ResidualPrefix.catalogueWord visit))⁻¹ • coefficientPolynomial current.fp power.val 0 false =
      poloidal receipt inputs context.setup visit power := by
  rw [fp_polynomial context complete, smul_smul, inv_mul_cancel₀ (PhysicalAssemblyInputs.poloidal_divisor_nonzero context.setup visit), one_smul]

theorem ft_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base)
    (complete : ResidualPrefix.Completed receipt inputs visit base current 1) (power : Fin 3) :
    (ChargeNormalization.transverseDivisor inputs)⁻¹ • coefficientPolynomial current.ft power.val 0 false =
      transverse receipt inputs context.setup visit power := by
  rw [ft_polynomial context complete, smul_smul, inv_mul_cancel₀ (PhysicalAssemblyInputs.transverse_divisor_nonzero context.setup), one_smul]

theorem kappa_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base current : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base)
    (complete : ResidualPrefix.Completed receipt inputs visit base current 2) (power : Fin 3) :
    rational (readAt current.kappa power)/ChargeNormalization.kinematicDivisor inputs = kinematic receipt visit power := by
  rw [kappa_slot context complete, mul_div_cancel_left₀ _ (PhysicalAssemblyInputs.kinematic_divisor_nonzero context.setup)]

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyStorage
