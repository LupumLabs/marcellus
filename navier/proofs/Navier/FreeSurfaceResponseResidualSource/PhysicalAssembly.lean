import Navier.FreeSurfaceResponseResidualSource.PhysicalAssemblyFields

/-! Complete original physical field identification for actual residual columns.
Tensor coefficients use the actual MomentGram layout; both phases retain the
existing metric and every temporal and spatial cross term. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceVertical FreeSurfaceCellCertificate FreeSurfacePolynomialDenotation
open TraversalContext FactorNormalization ResidualAssemblyPolynomial PhysicalAssemblyFields
open ResidualPath (PhaseL2)

def catalogue (mode : Fin 3) : U64 := ResidualPrefix.catalogueWord (visit mode 0)

theorem catalogue_visit (mode : Fin 3) (phase : Fin 2) : ResidualPrefix.catalogueWord (visit mode phase) = catalogue mode := by
  simp only [ResidualPrefix.catalogueWord, mode_visit, catalogue]

theorem stored_fp (current : Workspace) (power : Fin 3) (depth : Fin 12) :
    MomentGram.storedCoefficients current 0#usize power depth =
      SignedArithmetic.denote (ResidualAssemblyCore.readAt (ResidualAssemblyCore.readAt current.fp power) depth) := by
  have quotient : (MomentGram.flatten 0#usize power depth).val/12 = power.val := by
    simpa [MomentContraction.spatialSize] using MomentGram.flatten_div 0#usize power depth
  have remainder : (MomentGram.flatten 0#usize power depth).val%12 = depth.val := by
    simpa [MomentContraction.spatialSize] using MomentGram.flatten_mod 0#usize power depth
  simp only [MomentGram.storedCoefficients, MomentContraction.coefficient, ↓reduceDIte, quotient, remainder]
  rfl

theorem stored_ft (current : Workspace) (power : Fin 3) (depth : Fin 10) :
    MomentGram.storedCoefficients current 1#usize power depth =
      SignedArithmetic.denote (ResidualAssemblyCore.readAt (ResidualAssemblyCore.readAt current.ft power) depth) := by
  have quotient : (MomentGram.flatten 1#usize power depth).val/10 = power.val := by
    simpa [MomentContraction.spatialSize] using MomentGram.flatten_div 1#usize power depth
  have remainder : (MomentGram.flatten 1#usize power depth).val%10 = depth.val := by
    simpa [MomentContraction.spatialSize] using MomentGram.flatten_mod 1#usize power depth
  simp only [MomentGram.storedCoefficients, MomentContraction.coefficient,
    show (1#usize : Usize) ≠ 0#usize by decide, ↓reduceDIte, quotient, remainder]
  rfl

theorem stored_kappa (current : Workspace) (power : Fin 3) :
    MomentGram.storedCoefficients current 2#usize power (0 : Fin 1) =
      SignedArithmetic.denote (ResidualAssemblyCore.readAt current.kappa power) := by
  have flat : (MomentGram.flatten 2#usize power (0 : Fin 1)).val = power.val := by
    simp [MomentGram.flatten_value, MomentContraction.spatialSize]
  simp only [MomentGram.storedCoefficients, MomentContraction.coefficient,
    show (2#usize : Usize) ≠ 0#usize by decide, show (2#usize : Usize) ≠ 1#usize by decide, ↓reduceDIte, flat]
  rfl

private theorem coefficient_read {N : Usize} (array : PrimitiveAssembly.Polynomial N)
    (width : N.val ≤ 12) (power : Fin 3) (depth : Fin N.val) :
    SignedArithmetic.denote (ResidualAssemblyCore.readAt (ResidualAssemblyCore.readAt array power) depth) =
      PrimitiveAssembly.coefficientValue array power.val depth.val 0 false := by
  have stored := ResidualAssemblyCore.stored_coefficient array
    (word power.val (by have := power.isLt; omega)) (word depth.val (by have := depth.isLt; omega)) power.isLt depth.isLt
  simpa only [word_val, Fin.eta] using stored

private theorem spatial_array {N : Usize} (array : PrimitiveAssembly.Polynomial N) (power : Fin 3) (divisor : ℚ) :
    ResidualMoments.spatial (fun depth : Fin N.val => (PrimitiveAssembly.coefficientValue array power.val depth.val 0 false : ℚ)/divisor) =
      divisor⁻¹ • coefficientPolynomial array power.val 0 false := by
  rw [ResidualMoments.spatial, coefficientPolynomial, Finset.sum_range, Finset.smul_sum]
  simp only [Polynomial.smul_monomial, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro depth _
  rw [div_eq_mul_inv, mul_comm]

theorem fp_spatial (current : Workspace) (power : Fin 3) (divisor : ℚ) :
    ResidualMoments.spatial (fun depth => (MomentGram.storedCoefficients current 0#usize power depth : ℚ)/divisor) =
      divisor⁻¹ • coefficientPolynomial current.fp power.val 0 false := by
  have rows : (fun depth : Fin 12 => (MomentGram.storedCoefficients current 0#usize power depth : ℚ)/divisor) =
      (fun depth : Fin 12 => (PrimitiveAssembly.coefficientValue current.fp power.val depth.val 0 false : ℚ)/divisor) := by
    funext depth
    rw [stored_fp, coefficient_read current.fp (by decide)]
  rw [rows]
  exact spatial_array current.fp power divisor

theorem ft_spatial (current : Workspace) (power : Fin 3) (divisor : ℚ) :
    ResidualMoments.spatial (fun depth => (MomentGram.storedCoefficients current 1#usize power depth : ℚ)/divisor) =
      divisor⁻¹ • coefficientPolynomial current.ft power.val 0 false := by
  have rows : (fun depth : Fin 10 => (MomentGram.storedCoefficients current 1#usize power depth : ℚ)/divisor) =
      (fun depth : Fin 10 => (PrimitiveAssembly.coefficientValue current.ft power.val depth.val 0 false : ℚ)/divisor) := by
    funext depth
    rw [stored_ft, coefficient_read current.ft (by decide)]
  rw [rows]
  exact spatial_array current.ft power divisor

def poloidalCoefficients (inputs : Inputs) (mode : Fin 3) (current : Fin 2 → Workspace) : Fin 3 → PhaseL2 :=
  ResidualPhaseGram.phaseL2Coefficients (fun phase power depth =>
    (MomentGram.storedCoefficients (current phase) 0#usize power depth : ℚ)/ChargeNormalization.poloidalDivisor inputs (catalogue mode))

def transverseCoefficients (inputs : Inputs) (current : Fin 2 → Workspace) : Fin 3 → PhaseL2 :=
  ResidualPhaseGram.phaseL2Coefficients (fun phase power depth =>
    (MomentGram.storedCoefficients (current phase) 1#usize power depth : ℚ)/ChargeNormalization.transverseDivisor inputs)

def kinematicCoefficients (inputs : Inputs) (current : Fin 2 → Workspace) : Fin 3 → PhaseVector :=
  ResidualPhaseGram.phaseVectorCoefficients (fun phase power =>
    (MomentGram.storedCoefficients (current phase) 2#usize power (0 : Fin 1) : ℚ)/ChargeNormalization.kinematicDivisor inputs)

theorem poloidal_phase {receipt : Receipt} {inputs : Inputs} (mode : Fin 3) (base current : Fin 2 → Workspace)
    (context : ∀ phase, ResidualPrefix.Context receipt inputs (visit mode phase) (base phase))
    (complete : ∀ phase, ResidualPrefix.Completed receipt inputs (visit mode phase) (base phase) (current phase) 0) :
    poloidalCoefficients inputs mode current = fun power =>
      ResidualPath.poloidalFields (parameters receipt inputs (context 0).setup) (responseBand.frequency mode)
        (w receipt mode power) (rate receipt mode power) (height receipt mode power) (PhysicalLoad.coefficient receipt mode power) := by
  funext power
  apply PiLp.ext
  intro phase
  simp only [poloidalCoefficients, ResidualPhaseGram.phaseL2Coefficients, PiLp.toLp_apply, fp_spatial]
  have contact := fp_denotes (context phase) (complete phase) power
  simpa only [mode_visit, phase_visit, catalogue_visit] using contact

theorem transverse_phase {receipt : Receipt} {inputs : Inputs} (mode : Fin 3) (base current : Fin 2 → Workspace)
    (context : ∀ phase, ResidualPrefix.Context receipt inputs (visit mode phase) (base phase))
    (complete : ∀ phase, ResidualPrefix.Completed receipt inputs (visit mode phase) (base phase) (current phase) 1) :
    transverseCoefficients inputs current = fun power =>
      ResidualPath.transverseFields (parameters receipt inputs (context 0).setup) (responseBand.frequency mode)
        (potential receipt mode power) (potentialRate receipt mode power) (PhysicalLoad.coefficient receipt mode power) := by
  funext power
  apply PiLp.ext
  intro phase
  simp only [transverseCoefficients, ResidualPhaseGram.phaseL2Coefficients, PiLp.toLp_apply, ft_spatial]
  have contact := ft_denotes (context phase) (complete phase) power
  simpa only [mode_visit, phase_visit] using contact

theorem kinematic_phase {receipt : Receipt} {inputs : Inputs} (mode : Fin 3) (base current : Fin 2 → Workspace)
    (context : ∀ phase, ResidualPrefix.Context receipt inputs (visit mode phase) (base phase))
    (complete : ∀ phase, ResidualPrefix.Completed receipt inputs (visit mode phase) (base phase) (current phase) 2) :
    kinematicCoefficients inputs current = fun power => ResidualPath.kinematic (w receipt mode power) (heightRate receipt mode power) := by
  funext power
  apply PiLp.ext
  intro phase
  simp only [kinematicCoefficients, ResidualPhaseGram.phaseVectorCoefficients, PiLp.toLp_apply, stored_kappa]
  have contact := kappa_denotes (context phase) (complete phase) power
  simpa only [mode_visit, phase_visit, ResidualAssemblyCore.rational] using contact

theorem physical_catalogue_integral_bound {receipt : Receipt} {inputs : Inputs} (base current : Fin 6 → Workspace)
    (context : ∀ index, ResidualPrefix.Context receipt inputs index (base index))
    (complete : ∀ index kind, ResidualPrefix.Completed receipt inputs index (base index) (current index) kind) :
    (∫ time in (0 : ℝ)..(PhysicalInputs.durationQ receipt : ℝ), ∑ mode : Fin 3,
      ‖ResidualMoments.path (fun power => ResidualCharge.physicalResidual
        (parameters receipt inputs (context 0).setup) (responseBand.frequency mode)
        (w receipt mode power) (potential receipt mode power) (rate receipt mode power) (potentialRate receipt mode power)
        (heightRate receipt mode power) (height receipt mode power) (PhysicalLoad.coefficient receipt mode power))
          (time/(PhysicalInputs.durationQ receipt : ℝ))‖^2) ≤
      ∑ mode : Fin 3, ResidualCharge.charge (parameters receipt inputs (context 0).setup) (responseBand.frequency mode)
        (PhysicalInputs.durationQ receipt : ℝ)
        (poloidalCoefficients inputs mode (fun phase => current (visit mode phase)))
        (transverseCoefficients inputs (fun phase => current (visit mode phase)))
        (kinematicCoefficients inputs (fun phase => current (visit mode phase))) := by
  have fp (mode : Fin 3) := poloidal_phase mode (fun phase => base (visit mode phase))
    (fun phase => current (visit mode phase)) (fun phase => context (visit mode phase)) (fun phase => complete (visit mode phase) 0)
  have ft (mode : Fin 3) := transverse_phase mode (fun phase => base (visit mode phase))
    (fun phase => current (visit mode phase)) (fun phase => context (visit mode phase)) (fun phase => complete (visit mode phase) 1)
  have kap (mode : Fin 3) := kinematic_phase mode (fun phase => base (visit mode phase))
    (fun phase => current (visit mode phase)) (fun phase => context (visit mode phase)) (fun phase => complete (visit mode phase) 2)
  simp_rw [fp, ft, kap]
  have positive : (0 : ℝ) < (PhysicalInputs.durationQ receipt : ℝ) := by
    exact_mod_cast PhysicalInputs.duration_positive (context 0).setup
  exact ResidualCharge.physical_catalogue_integral_bound (parameters receipt inputs (context 0).setup)
    _ positive (w receipt) (potential receipt) (rate receipt) (potentialRate receipt)
      (heightRate receipt) (height receipt) (PhysicalLoad.coefficient receipt)

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalAssembly
