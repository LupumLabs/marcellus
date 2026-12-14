import Navier.FreeSurfaceResponseResidualSource.PhysicalLoad
import Navier.FreeSurfaceResponseResidualSource.ResidualAssemblyDenotation

/-! Complete source residual polynomials at the original physical parameter
point. The identities use actual reconstruction and factor meanings and retain
the boundary constants of every backward primitive. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyPolynomial

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfacePolynomialDenotation
open TraversalContext PhysicalInputs FactorNormalization
open ResidualAssemblyCore ResidualAssemblyPolynomial

def poloidal (receipt : Receipt) (inputs : Inputs) (setup : SetupContext receipt inputs) (visit : Fin 6) (power : Fin 3) : Polynomial ℚ :=
  let r := rationalParameters receipt inputs setup
  let k := responseBand.frequency (ReconstructionPrefix.mode visit)
  ResidualPolynomial.poloidal r k (PhysicalReconstruction.w receipt visit power).polynomial
    (PhysicalReconstruction.wRate receipt visit power).polynomial
    (r.restoring k*PhysicalReconstruction.eta receipt visit power -
      LoadAssembly.affineLoad receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power.val 0)
    (r.fundamental*PhysicalLoad.turned receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power)

def transverse (receipt : Receipt) (inputs : Inputs) (setup : SetupContext receipt inputs) (visit : Fin 6) (power : Fin 3) : Polynomial ℚ :=
  let r := rationalParameters receipt inputs setup
  ResidualPolynomial.transverse r (responseBand.frequency (ReconstructionPrefix.mode visit))
    (PhysicalReconstruction.zeta receipt visit power).polynomial
    (PhysicalReconstruction.zetaRate receipt visit power).polynomial
    (r.fundamental*PhysicalLoad.projected receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power true)

def kinematic (receipt : Receipt) (visit : Fin 6) (power : Fin 3) : ℚ :=
  ResidualPolynomial.kinematic (PhysicalReconstruction.etaRate receipt visit power)
    (PhysicalReconstruction.w receipt visit power).polynomial

theorem backward_smul (a : ℚ) (p : Polynomial ℚ) : backwardRat (a • p) = a • backwardRat p := by
  ext index
  simp only [backwardRat, forwardRat_smul, Polynomial.coeff_sub,
    Polynomial.coeff_C, Polynomial.coeff_smul, Polynomial.eval_smul, smul_eq_mul]
  split_ifs <;> ring

private theorem w_source {receipt : Receipt} {inputs : Inputs} {visit : Fin 6} {base : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base) (power : Fin 3) (derivative : Nat) (timeDerivative : Bool) :
    coefficientPolynomial base.w power.val derivative timeDerivative =
      (if timeDerivative then basisScaleQ inputs*durationQ receipt else basisScaleQ inputs) •
        Polynomial.derivative^[derivative]
          (if timeDerivative then PhysicalReconstruction.wRate receipt visit power else PhysicalReconstruction.w receipt visit power).polynomial := by
  rw [coefficientPolynomial_derivative]
  cases timeDerivative
  · rw [PhysicalStorage.w_polynomial context.setup context.reconstructed, Polynomial.iterate_derivative_smul]
    rfl
  · rw [PhysicalReconstruction.w_theta context.setup context.reconstructed, Polynomial.iterate_derivative_smul]
    rfl

private theorem chi_source {receipt : Receipt} {inputs : Inputs} {visit : Fin 6} {base : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base) (power : Fin 3) (derivative : Nat) (timeDerivative : Bool) :
    coefficientPolynomial base.chi power.val derivative timeDerivative =
      (if timeDerivative then basisScaleQ inputs*durationQ receipt else basisScaleQ inputs) •
        Polynomial.derivative^[derivative]
          (if timeDerivative then PhysicalReconstruction.zetaRate receipt visit power else PhysicalReconstruction.zeta receipt visit power).polynomial.derivative := by
  rw [coefficientPolynomial_derivative]
  cases timeDerivative
  · rw [PhysicalStorage.chi_polynomial context.setup context.reconstructed, Polynomial.iterate_derivative_smul]
    rfl
  · rw [PhysicalReconstruction.chi_theta context.setup context.reconstructed, Polynomial.iterate_derivative_smul]
    rfl

private theorem height_source {receipt : Receipt} {inputs : Inputs} {visit : Fin 6} {base : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base) (power : Fin 3) :
    (PoloidalAssembly.heightValue base power.val : ℚ) = basisScaleQ inputs*PhysicalReconstruction.eta receipt visit power := by
  simpa [PoloidalAssembly.heightValue, power.isLt, ResidualAssemblyCore.rational, PhysicalReconstruction.eta] using
    PhysicalStorage.eta_slot context.reconstructed power

private theorem shear_source (receipt : Receipt) (inputs : Inputs) (base : Workspace) (visit : Fin 6) (power : Fin 3) :
    PoloidalAssembly.shearCorrection receipt inputs base (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power.val 0 =
      basisScaleQ inputs*PhysicalLoad.turned receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power *
        (pFactor base.factors 6 : ℚ) := by
  simp only [PoloidalAssembly.shearCorrection, ↓reduceIte, PhysicalLoad.projected_value, PhysicalLoad.turned]
  split_ifs <;> ring

theorem poloidal_cleared {receipt : Receipt} {inputs : Inputs} {visit : Fin 6} {base : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base) (power : Fin 3) :
    ResidualAssemblyDenotation.poloidalPolynomial receipt inputs base (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power.val =
      ChargeNormalization.poloidalDivisor inputs (ResidualPrefix.catalogueWord visit) • poloidal receipt inputs context.setup visit power := by
  have factors := factors_meaning inputs (ResidualPrefix.catalogueWord visit) base.factors context.factors
  have pf (index : Fin 7) : (pFactor base.factors index : ℚ) = poloidalMonomial inputs (ResidualPrefix.catalogueWord visit) index := by
    simpa [pFactor, natural] using factors.p index
  have s4 : (natural base.factors.s4 : ℚ) = S inputs^4 := by simpa [natural] using factors.s4
  have a : (natural base.factors.a : ℚ) = modeValue (ResidualPrefix.catalogueWord visit)*H inputs^2*Z inputs^2 := by simpa [natural] using factors.a
  have k : (natural base.factors.k : ℚ) = R inputs*G inputs*S inputs+C inputs*modeValue (ResidualPrefix.catalogueWord visit)*Z inputs^2 := by simpa [natural] using factors.k
  have s3 : (natural base.factors.s3 : ℚ) = S inputs^3 := by simpa [natural] using factors.s3
  have nz := PhysicalAssemblyInputs.nonzero context.setup
  have mode_nonzero := PhysicalAssemblyInputs.catalogue_nonzero visit
  have scale_value : (2 : ℚ)^inputs.fractional_bits.val = S inputs := (PhysicalAssemblyInputs.scale context.setup).symm
  simp only [ResidualAssemblyDenotation.poloidalPolynomial, ResidualAssemblyDenotation.poloidalInteriorPolynomial,
    ResidualAssemblyDenotation.primitivePolynomial, w_source context, PrimitiveAssembly.primitiveScale,
    Bool.false_eq_true, ↓reduceIte, Function.iterate_zero_apply, Function.iterate_succ_apply',
    backward_smul, shear_source, PoloidalAssembly.normalValue, height_source context,
    ResidualAssemblyDenotation.loadValue_basisScale, pf, s4, a, k, s3]
  dsimp only [poloidal, ResidualPolynomial.poloidal, ResidualPolynomial.RationalParameters.restoring]
  rw [PhysicalAssemblyInputs.depth context.setup, PhysicalAssemblyInputs.density context.setup,
    PhysicalAssemblyInputs.viscosity context.setup, PhysicalAssemblyInputs.gravity context.setup,
    PhysicalAssemblyInputs.tension context.setup, PhysicalAssemblyInputs.fundamental context.setup,
    PhysicalAssemblyInputs.lambda context.setup]
  simp only [ResidualPolynomial.backward_add, backward_smul, smul_add, smul_smul]
  ext depth
  simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_C, smul_eq_mul]
  simp [poloidalMonomial, ChargeNormalization.poloidalDivisor, ResidualScaling.poloidalDenominator,
    PhysicalAssemblyInputs.basis context.setup, PhysicalAssemblyInputs.duration context.setup,
    L, P, ResidualScaling.basisScale, ResidualScaling.primitiveScale, scale_value]
  split_ifs
  all_goals field_simp [nz.scale, nz.height, nz.wavenumber, mode_nonzero]
  all_goals ring

theorem transverse_cleared {receipt : Receipt} {inputs : Inputs} {visit : Fin 6} {base : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base) (power : Fin 3) :
    ResidualAssemblyDenotation.transversePolynomial receipt inputs base (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit) power.val =
      ChargeNormalization.transverseDivisor inputs • transverse receipt inputs context.setup visit power := by
  have factors := factors_meaning inputs (ResidualPrefix.catalogueWord visit) base.factors context.factors
  have tf (index : Fin 4) : (tFactor base.factors index : ℚ) = transverseMonomial inputs (ResidualPrefix.catalogueWord visit) index := by
    simpa [tFactor, natural] using factors.t index
  have nz := PhysicalAssemblyInputs.nonzero context.setup
  simp only [ResidualAssemblyDenotation.transversePolynomial, ResidualAssemblyDenotation.primitivePolynomial,
    chi_source context, PrimitiveAssembly.primitiveScale, Bool.false_eq_true, ↓reduceIte,
    Function.iterate_zero_apply, Function.iterate_one, backward_smul, PhysicalLoad.projected_value, tf]
  dsimp only [transverse, ResidualPolynomial.transverse]
  rw [PhysicalAssemblyInputs.depth context.setup, PhysicalAssemblyInputs.density context.setup,
    PhysicalAssemblyInputs.viscosity context.setup, PhysicalAssemblyInputs.fundamental context.setup,
    PhysicalAssemblyInputs.lambda context.setup]
  ext depth
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_C, smul_eq_mul]
  simp [transverseMonomial, ChargeNormalization.transverseDivisor, ResidualScaling.transverseDenominator,
    PhysicalAssemblyInputs.basis context.setup, PhysicalAssemblyInputs.duration context.setup,
    L, P, ResidualScaling.basisScale, ResidualScaling.primitiveScale]
  split_ifs
  all_goals field_simp [nz.scale, nz.height]
  all_goals ring

theorem kinematic_cleared {receipt : Receipt} {inputs : Inputs} {visit : Fin 6} {base : Workspace}
    (context : ResidualPrefix.Context receipt inputs visit base) (power : Fin 3) :
    (KinematicAssembly.kinematicValue inputs base power.val : ℚ) =
      ChargeNormalization.kinematicDivisor inputs*kinematic receipt visit power := by
  rw [ResidualAssemblyDenotation.kinematicValue_polynomial,
    PhysicalReconstruction.eta_theta context.setup context.reconstructed,
    PhysicalStorage.w_polynomial context.setup context.reconstructed]
  simp only [ResidualPolynomial.kinematic, Polynomial.eval_smul, smul_eq_mul]
  dsimp only [kinematic, ResidualPolynomial.kinematic, inputValue, PhysicalReconstruction.w]
  push_cast
  rw [PhysicalAssemblyInputs.basis context.setup, PhysicalAssemblyInputs.duration context.setup]
  change _ = (L*D inputs*S inputs)*_
  have nz := PhysicalAssemblyInputs.nonzero context.setup
  dsimp only [S, D, scalar] at *
  field_simp [nz.scale]

theorem poloidal_support (receipt : Receipt) (inputs : Inputs) (setup : SetupContext receipt inputs)
    (visit : Fin 6) (power : Fin 3) (depth : Nat) (outside : 12 ≤ depth) :
    (poloidal receipt inputs setup visit power).coeff depth = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  dsimp only [poloidal]
  apply lt_of_le_of_lt (ResidualPolynomial.poloidal_degree _ _ _ _ _ _
    (PhysicalBasis.w_degree _) (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (by
      intro index above
      exact (PhysicalReconstruction.rate_support receipt visit power index (by omega)).1))) (by omega)

theorem transverse_support (receipt : Receipt) (inputs : Inputs) (setup : SetupContext receipt inputs)
    (visit : Fin 6) (power : Fin 3) (depth : Nat) (outside : 10 ≤ depth) :
    (transverse receipt inputs setup visit power).coeff depth = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  dsimp only [transverse, ResidualPolynomial.transverse]
  apply lt_of_le_of_lt (ResidualPolynomial.transverseVelocity_degree _ _
    (PhysicalReconstruction.zeta receipt visit power).polynomial.derivative
    (PhysicalReconstruction.zetaRate receipt visit power).polynomial.derivative _ (PhysicalBasis.chi_degree _)
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (by
      intro index above
      exact PhysicalReconstruction.chi_rate_support receipt visit power index (by omega)))) (by omega)

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyPolynomial
