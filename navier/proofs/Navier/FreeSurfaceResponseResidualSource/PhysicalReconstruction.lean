import Navier.FreeSurfaceResponseResidualSource.PhysicalStorage
import Navier.FreeSurfaceResponseResidualSource.PhysicalWords
import Navier.FreeSurfaceResponseResidualSource.PhysicalRates
import Navier.FreeSurfaceResponseResidualSource.KinematicAssembly

/-! Original physical reconstruction for one completed actual mode/phase visit.
All polynomials are determined by the admitted receipt. The stored transverse
velocity is the derivative of a separate clamped potential. Rates use the
original stored duration, and are exact physical-time derivatives on its chart.
This contact does not assert the continuous kinematic equation. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.PhysicalReconstruction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual
open Navier.FreeSurfaceResponse
open PhysicalInputs TraversalContext ResidualAssemblyCore ResidualAssemblyPolynomial

def w (receipt : Receipt) (visit : Fin 6) : Fin 3 → ClampedPolynomial :=
  PhysicalCoefficients.w receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit)

def zeta (receipt : Receipt) (visit : Fin 6) : Fin 3 → ClampedPolynomial :=
  PhysicalCoefficients.zeta receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit)

def eta (receipt : Receipt) (visit : Fin 6) : Fin 3 → ℚ :=
  PhysicalCoefficients.eta receipt (ReconstructionPrefix.mode visit) (ReconstructionPrefix.phase visit)

def wRate (receipt : Receipt) (visit : Fin 6) : Fin 3 → ClampedPolynomial :=
  PhysicalRates.rate (durationQ receipt) (w receipt visit)

def zetaRate (receipt : Receipt) (visit : Fin 6) : Fin 3 → ClampedPolynomial :=
  PhysicalRates.rate (durationQ receipt) (zeta receipt visit)

def etaRate (receipt : Receipt) (visit : Fin 6) : Fin 3 → ℚ :=
  PhysicalRates.rateScalar (durationQ receipt) (eta receipt visit)

theorem parameters_normalized {receipt : Receipt} {inputs : assembly.Inputs}
    (context : SetupContext receipt inputs) :
    (fun index : Fin 6 => (FactorAssembly.inputValue inputs ⟨index.val, by have := index.isLt; omega⟩ : ℚ) / scaleQ inputs) =
      ![(rationalParameters receipt inputs context).depth, (rationalParameters receipt inputs context).density,
        (rationalParameters receipt inputs context).viscosity, (rationalParameters receipt inputs context).gravity,
        (rationalParameters receipt inputs context).surfaceTension, (rationalParameters receipt inputs context).fundamental] := by
  funext index
  have value := parameter_normalization receipt inputs context index
  fin_cases index
  all_goals simpa [rationalParameters, ResidualWords.rationalParameters] using value

theorem original_euler (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (component : Fin 3)
    (index : Fin 8) (power : Fin 3) (method : receipt.method = .BackwardEuler) :
    (PhysicalCoefficients.amplitude receipt mode phase component index power : ℝ) =
      ResidualMoments.eulerCoefficients
        (wordValue (OriginalWords.originalWord receipt (PhysicalWords.address mode phase component index 0)).val)
        (wordValue (OriginalWords.originalWord receipt (PhysicalWords.address mode phase component index 1)).val) power := by
  rw [PhysicalCoefficients.euler_amplitude _ _ _ _ _ _ method]
  fin_cases power <;> simp [ResidualMoments.eulerCoefficients, PhysicalWords.wordQ_cast]

theorem original_radau (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) (component : Fin 3)
    (index : Fin 8) (power : Fin 3) (method : receipt.method = .RadauIIA) :
    (PhysicalCoefficients.amplitude receipt mode phase component index power : ℝ) =
      ResidualMoments.radauCoefficients
        (wordValue (OriginalWords.originalWord receipt (PhysicalWords.address mode phase component index 0)).val)
        (wordValue (OriginalWords.originalWord receipt (PhysicalWords.address mode phase component index 1)).val)
        (wordValue (OriginalWords.originalWord receipt (PhysicalWords.address mode phase component index 2)).val) power := by
  simpa only [PhysicalWords.wordQ_cast] using
    PhysicalCoefficients.radau_amplitude receipt mode phase component index power method

theorem w_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    (basisScaleQ inputs)⁻¹ • coefficientPolynomial base.w power.val 0 false = (w receipt visit power).polynomial := by
  rw [PhysicalStorage.w_polynomial context complete, smul_smul,
    inv_mul_cancel₀ (basisScaleQ_positive inputs).ne', one_smul]
  rfl

theorem chi_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    (basisScaleQ inputs)⁻¹ • coefficientPolynomial base.chi power.val 0 false =
      (zeta receipt visit power).polynomial.derivative := by
  rw [PhysicalStorage.chi_polynomial context complete, smul_smul,
    inv_mul_cancel₀ (basisScaleQ_positive inputs).ne', one_smul]
  rfl

theorem eta_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (complete : ReconstructionPrefix.Completed receipt inputs visit base) (power : Fin 3) :
    rational (readAt base.eta power) / basisScaleQ inputs = eta receipt visit power := by
  rw [PhysicalStorage.eta_slot complete, mul_div_cancel_left₀ _ (basisScaleQ_positive inputs).ne']
  rfl

theorem w_spatial_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) (derivative : Nat) :
    (basisScaleQ inputs)⁻¹ • coefficientPolynomial base.w power.val derivative false =
      Polynomial.derivative^[derivative] (w receipt visit power).polynomial := by
  rw [coefficientPolynomial_derivative, PhysicalStorage.w_polynomial context complete,
    Polynomial.iterate_derivative_smul, smul_smul, inv_mul_cancel₀ (basisScaleQ_positive inputs).ne', one_smul]
  rfl

theorem chi_spatial_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) (derivative : Nat) :
    (basisScaleQ inputs)⁻¹ • coefficientPolynomial base.chi power.val derivative false =
      Polynomial.derivative^[derivative] (zeta receipt visit power).polynomial.derivative := by
  rw [coefficientPolynomial_derivative, PhysicalStorage.chi_polynomial context complete,
    Polynomial.iterate_derivative_smul, smul_smul, inv_mul_cancel₀ (basisScaleQ_positive inputs).ne', one_smul]
  rfl

private theorem source_rate {N : Usize} (array : PrimitiveAssembly.Polynomial N)
    (scale duration : ℚ) (nonzero : duration ≠ 0) (original : Fin 3 → Polynomial ℚ)
    (rows : ∀ power, coefficientPolynomial array power.val 0 false = scale • original power) (power : Fin 3) :
    coefficientPolynomial array power.val 0 true =
      (scale*duration) • PhysicalRates.ratePolynomial duration original power := by
  rw [PhysicalRates.source_theta, funext rows, PhysicalRates.theta_scale scale duration nonzero]

theorem w_theta {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    coefficientPolynomial base.w power.val 0 true =
      (basisScaleQ inputs*durationQ receipt) • (wRate receipt visit power).polynomial := by
  rw [wRate, PhysicalRates.rate_polynomial]
  exact source_rate base.w _ _ (duration_positive context).ne' _
    (fun index => PhysicalStorage.w_polynomial context complete index) power

theorem chi_theta {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    coefficientPolynomial base.chi power.val 0 true =
      (basisScaleQ inputs*durationQ receipt) • (zetaRate receipt visit power).polynomial.derivative := by
  rw [zetaRate, PhysicalRates.rate_polynomial, PhysicalRates.rate_spatial_derivative]
  exact source_rate base.chi _ _ (duration_positive context).ne' _
    (fun index => PhysicalStorage.chi_polynomial context complete index) power

theorem eta_theta {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    (KinematicAssembly.rateValue base power.val : ℚ) =
      basisScaleQ inputs*durationQ receipt*etaRate receipt visit power := by
  have first := PhysicalStorage.eta_slot complete (1 : Fin 3)
  have second := PhysicalStorage.eta_slot complete (2 : Fin 3)
  have nonzero := (duration_positive context).ne'
  fin_cases power
  all_goals norm_num [KinematicAssembly.rateValue, etaRate, PhysicalRates.rateScalar]
  · change rational (readAt base.eta (1 : Fin 3)) = _
    rw [first]
    dsimp only [eta]
    field_simp
  · change rational (readAt base.eta (2 : Fin 3))*2 = _
    rw [second]
    dsimp only [eta]
    field_simp

theorem w_rate_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) (derivative : Nat) :
    (basisScaleQ inputs*durationQ receipt)⁻¹ • coefficientPolynomial base.w power.val derivative true =
      Polynomial.derivative^[derivative] (wRate receipt visit power).polynomial := by
  rw [coefficientPolynomial_derivative, w_theta context complete, Polynomial.iterate_derivative_smul,
    smul_smul, inv_mul_cancel₀ (mul_pos (basisScaleQ_positive inputs) (duration_positive context)).ne', one_smul]

theorem chi_rate_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) (derivative : Nat) :
    (basisScaleQ inputs*durationQ receipt)⁻¹ • coefficientPolynomial base.chi power.val derivative true =
      Polynomial.derivative^[derivative] (zetaRate receipt visit power).polynomial.derivative := by
  rw [coefficientPolynomial_derivative, chi_theta context complete, Polynomial.iterate_derivative_smul,
    smul_smul, inv_mul_cancel₀ (mul_pos (basisScaleQ_positive inputs) (duration_positive context)).ne', one_smul]

theorem eta_rate_normalized {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    (KinematicAssembly.rateValue base power.val : ℚ)/(basisScaleQ inputs*durationQ receipt) =
      etaRate receipt visit power := by
  rw [eta_theta context complete, mul_div_cancel_left₀ _
    (mul_pos (basisScaleQ_positive inputs) (duration_positive context)).ne']

theorem w_denotes {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    Navier.Semantics.FreeSurfacePolynomialDenotation.rational
      ((basisScaleQ inputs)⁻¹ • coefficientPolynomial base.w power.val 0 false) =
      (w receipt visit power).profile.valueL2 := by
  rw [w_normalized context complete]
  exact (ClampedPolynomial.valueL2 _).symm

theorem chi_denotes {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {base : Workspace}
    (context : SetupContext receipt inputs) (complete : ReconstructionPrefix.Completed receipt inputs visit base)
    (power : Fin 3) :
    Navier.Semantics.FreeSurfacePolynomialDenotation.rational
      ((basisScaleQ inputs)⁻¹ • coefficientPolynomial base.chi power.val 0 false) =
      (zeta receipt visit power).profile.slopeL2 := by
  rw [chi_normalized context complete]
  exact (ClampedPolynomial.slopeL2 _).symm

theorem support (receipt : Receipt) (visit : Fin 6) (power : Fin 3) (depth : Nat) :
    (10 ≤ depth → (w receipt visit power).polynomial.coeff depth = 0) ∧
    (10 ≤ depth → (zeta receipt visit power).polynomial.coeff depth = 0) ∧
    (9 ≤ depth → (zeta receipt visit power).polynomial.derivative.coeff depth = 0) :=
  ⟨PhysicalBasis.w_support _ depth, PhysicalBasis.potential_support _ depth, PhysicalBasis.chi_support _ depth⟩

theorem rate_support (receipt : Receipt) (visit : Fin 6) (power : Fin 3) (depth : Nat) (outside : 10 ≤ depth) :
    (wRate receipt visit power).polynomial.coeff depth = 0 ∧
      (zetaRate receipt visit power).polynomial.coeff depth = 0 := by
  constructor
  · exact PhysicalRates.rate_support _ _ _ _ (fun index _ => (support receipt visit index depth).1 outside) outside power
  · exact PhysicalRates.rate_support _ _ _ _ (fun index _ => (support receipt visit index depth).2.1 outside) outside power

theorem chi_rate_support (receipt : Receipt) (visit : Fin 6) (power : Fin 3) (depth : Nat) (outside : 9 ≤ depth) :
    (zetaRate receipt visit power).polynomial.derivative.coeff depth = 0 := by
  rw [Polynomial.coeff_derivative, (rate_support receipt visit power (depth+1) (by omega)).2]
  simp

theorem clamped (receipt : Receipt) (visit : Fin 6) (power : Fin 3) :
    (w receipt visit power).polynomial.eval 0 = 0 ∧ (w receipt visit power).polynomial.derivative.eval 0 = 0 ∧
    (zeta receipt visit power).polynomial.eval 0 = 0 ∧ (zeta receipt visit power).polynomial.derivative.eval 0 = 0 ∧
    (wRate receipt visit power).polynomial.eval 0 = 0 ∧ (wRate receipt visit power).polynomial.derivative.eval 0 = 0 ∧
    (zetaRate receipt visit power).polynomial.eval 0 = 0 ∧ (zetaRate receipt visit power).polynomial.derivative.eval 0 = 0 :=
  ⟨(w _ _ _).bottom, (w _ _ _).bottom_slope, (zeta _ _ _).bottom, (zeta _ _ _).bottom_slope,
    (wRate _ _ _).bottom, (wRate _ _ _).bottom_slope, (zetaRate _ _ _).bottom, (zetaRate _ _ _).bottom_slope⟩

theorem w_physical_rate {receipt : Receipt} {inputs : assembly.Inputs} (context : SetupContext receipt inputs)
    (visit : Fin 6) (time : ℝ) :
    HasDerivAt (fun t => ResidualMoments.path (fun power => (w receipt visit power).profile.valueL2) (t/(durationQ receipt : ℝ)))
      (ResidualMoments.path (fun power => (wRate receipt visit power).profile.valueL2) (time/(durationQ receipt : ℝ))) time := by
  have nonzero : (durationQ receipt : ℝ) ≠ 0 := by exact_mod_cast (duration_positive context).ne'
  have rates := funext (PhysicalRates.valueL2_rate (durationQ receipt) (w receipt visit))
  rw [show (fun power => (wRate receipt visit power).profile.valueL2) = _ from rates]
  exact PhysicalRates.physical_path_derivative _ nonzero _ time

theorem chi_physical_rate {receipt : Receipt} {inputs : assembly.Inputs} (context : SetupContext receipt inputs)
    (visit : Fin 6) (time : ℝ) :
    HasDerivAt (fun t => ResidualMoments.path (fun power => (zeta receipt visit power).profile.slopeL2) (t/(durationQ receipt : ℝ)))
      (ResidualMoments.path (fun power => (zetaRate receipt visit power).profile.slopeL2) (time/(durationQ receipt : ℝ))) time := by
  have nonzero : (durationQ receipt : ℝ) ≠ 0 := by exact_mod_cast (duration_positive context).ne'
  have rates := funext (PhysicalRates.slopeL2_rate (durationQ receipt) (zeta receipt visit))
  rw [show (fun power => (zetaRate receipt visit power).profile.slopeL2) = _ from rates]
  exact PhysicalRates.physical_path_derivative _ nonzero _ time

theorem eta_physical_rate {receipt : Receipt} {inputs : assembly.Inputs} (context : SetupContext receipt inputs)
    (visit : Fin 6) (time : ℝ) :
    HasDerivAt (fun t => ResidualMoments.path (fun power => (eta receipt visit power : ℝ)) (t/(durationQ receipt : ℝ)))
      (ResidualMoments.path (fun power => (etaRate receipt visit power : ℝ)) (time/(durationQ receipt : ℝ))) time := by
  have nonzero : (durationQ receipt : ℝ) ≠ 0 := by exact_mod_cast (duration_positive context).ne'
  have rates := funext (PhysicalRates.scalar_rate_cast (durationQ receipt) (eta receipt visit))
  rw [show (fun power => (etaRate receipt visit power : ℝ)) = _ from rates]
  exact PhysicalRates.physical_path_derivative _ nonzero _ time

theorem base_independent {receipt : Receipt} {inputs : assembly.Inputs} {visit : Fin 6} {left right : Workspace}
    (context : SetupContext receipt inputs) (first : ReconstructionPrefix.Completed receipt inputs visit left)
    (second : ReconstructionPrefix.Completed receipt inputs visit right) (power : Fin 3) :
    coefficientPolynomial left.w power.val 0 false = coefficientPolynomial right.w power.val 0 false ∧
      coefficientPolynomial left.chi power.val 0 false = coefficientPolynomial right.chi power.val 0 false ∧
      rational (readAt left.eta power) = rational (readAt right.eta power) := by
  exact ⟨(PhysicalStorage.w_polynomial context first power).trans (PhysicalStorage.w_polynomial context second power).symm,
    (PhysicalStorage.chi_polynomial context first power).trans (PhysicalStorage.chi_polynomial context second power).symm,
    (PhysicalStorage.eta_slot first power).trans (PhysicalStorage.eta_slot second power).symm⟩

end
end Navier.FreeSurfaceResponseResidualSource.PhysicalReconstruction
