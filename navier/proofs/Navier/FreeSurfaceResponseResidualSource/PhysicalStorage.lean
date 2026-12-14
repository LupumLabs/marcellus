import Navier.FreeSurfaceResponseResidualSource.PhysicalInputs
import Navier.FreeSurfaceResponseResidualSource.PhysicalCoefficients
import Navier.FreeSurfaceResponseResidualSource.ReconstructionPrefix
import Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyPolynomial

/-! Completed actual reconstruction identifies every stored coefficient with
the original polynomial, with no constraint on storage before its visit. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalStorage

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual
open ResidualAssemblyCore ResidualAssemblyPolynomial
open PhysicalInputs TraversalContext

theorem w_slot {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (complete : ReconstructionPrefix.Completed receipt inputs visit base) (power : Fin 3) (depth : Fin 10) :
    rational (readAt (readAt base.w power) depth) = basisScaleQ inputs *
      ReconstructionAssembly.reconstructionValue receipt (ReconstructionPrefix.mode visit)
        (ReconstructionPrefix.phase visit) 0 power depth.val := by
  let index : Fin 60 := ⟨10*power.val+depth.val, by have := power.isLt; have := depth.isLt; omega⟩
  have value := ReconstructionPrefix.completed_values complete index
  have low : 10*power.val+depth.val < 30 := by have := power.isLt; have := depth.isLt; omega
  have quotient : (10*power.val+depth.val)/10 = power.val := by have := depth.isLt; omega
  have remainder : (10*power.val+depth.val)%10 = depth.val := by have := depth.isLt; omega
  simpa only [index, ReconstructionPrefix.stored, ReconstructionPrefix.target,
    ReconstructionPrefix.component, ReconstructionPrefix.time, ReconstructionPrefix.depth,
    dif_pos low, if_pos low, quotient, remainder, Fin.eta, basisScaleQ, scaleQ] using value

theorem chi_slot {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (complete : ReconstructionPrefix.Completed receipt inputs visit base) (power : Fin 3) (depth : Fin 9) :
    rational (readAt (readAt base.chi power) depth) = basisScaleQ inputs *
      ReconstructionAssembly.reconstructionValue receipt (ReconstructionPrefix.mode visit)
        (ReconstructionPrefix.phase visit) 1 power depth.val := by
  let index : Fin 60 := ⟨30+9*power.val+depth.val, by have := power.isLt; have := depth.isLt; omega⟩
  have value := ReconstructionPrefix.completed_values complete index
  have low : ¬30+9*power.val+depth.val < 30 := by omega
  have middle : 30+9*power.val+depth.val < 57 := by have := power.isLt; have := depth.isLt; omega
  have subtract : 30+9*power.val+depth.val-30 = 9*power.val+depth.val := by omega
  have quotient : (9*power.val+depth.val)/9 = power.val := by have := depth.isLt; omega
  have remainder : (9*power.val+depth.val)%9 = depth.val := by have := depth.isLt; omega
  simpa only [index, ReconstructionPrefix.stored, ReconstructionPrefix.target,
    ReconstructionPrefix.component, ReconstructionPrefix.time, ReconstructionPrefix.depth,
    dif_neg low, if_neg low, dif_pos middle, if_pos middle, subtract, quotient, remainder,
    Fin.eta, basisScaleQ, scaleQ] using value

theorem eta_slot {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (complete : ReconstructionPrefix.Completed receipt inputs visit base) (power : Fin 3) :
    rational (readAt base.eta power) = basisScaleQ inputs *
      PhysicalCoefficients.eta receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power := by
  let index : Fin 60 := ⟨57+power.val, by have := power.isLt; omega⟩
  have value := ReconstructionPrefix.completed_values complete index
  have low : ¬57+power.val < 30 := by omega
  have middle : ¬57+power.val < 57 := by omega
  have subtract : 57+power.val-57 = power.val := by omega
  have exact_value : rational (readAt base.eta power) = basisScaleQ inputs *
      ReconstructionAssembly.reconstructionValue receipt (ReconstructionPrefix.mode visit)
        (ReconstructionPrefix.phase visit) 2 power 0 := by
    simpa only [index, ReconstructionPrefix.stored, ReconstructionPrefix.target,
      ReconstructionPrefix.component, ReconstructionPrefix.time, ReconstructionPrefix.depth,
      dif_neg low, if_neg low, dif_neg middle, if_neg middle, subtract, Fin.eta,
      basisScaleQ, scaleQ] using value
  rw [PhysicalCoefficients.reconstruction_eta] at exact_value
  exact exact_value

private theorem stored_polynomial {N : Usize} (array : PrimitiveAssembly.Polynomial N) (power : Fin 3)
    (scale : ℚ) (polynomial : Polynomial ℚ) (width : N.val ≤ 10)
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

theorem w_polynomial {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    coefficientPolynomial base.w power.val 0 false = basisScaleQ inputs •
      (PhysicalCoefficients.w receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power).polynomial := by
  apply stored_polynomial _ _ _ _ (by decide)
  · intro depth
    rw [w_slot complete power depth, PhysicalCoefficients.reconstruction_w _ _ _ _ _ context.order.poloidal_upper]
  · exact PhysicalBasis.w_support _

theorem chi_polynomial {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    coefficientPolynomial base.chi power.val 0 false = basisScaleQ inputs •
      (PhysicalCoefficients.zeta receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power).polynomial.derivative := by
  apply stored_polynomial _ _ _ _ (by decide)
  · intro depth
    rw [chi_slot complete power depth, PhysicalCoefficients.reconstruction_chi _ _ _ _ _ context.order.transverse_upper]
  · exact PhysicalBasis.chi_support _

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalStorage
