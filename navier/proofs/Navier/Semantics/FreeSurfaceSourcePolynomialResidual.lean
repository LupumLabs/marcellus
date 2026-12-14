import Navier.Semantics.FreeSurfacePolynomialDenotation
import Navier.Semantics.FreeSurfaceResidualCompletion
import Navier.Semantics.FreeSurfaceModalCandidateResidual

/-! The combined polynomial residual of the actual affine source reconstruction.
This is source-connected semantics, not a theorem about a finite Rust checker.
Only the announced normal load is represented here; external traction mismatch,
the kinematic defect and chart-start jumps retain their separate contracts. -/

namespace Navier.Semantics.FreeSurfaceSourcePolynomialResidual

open Polynomial MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive
  FreeSurfaceModeFamily FreeSurfaceResidualCoercivity FreeSurfaceResidualCompletion
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceModalCandidateLift
  FreeSurfaceModalCandidateResidual FreeSurfaceModeTraction FreeSurfaceCellCertificate
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

namespace Poly
open FreeSurfacePolynomialDenotation

def curvatureOperator (Q2 : ℝ) (c : Polynomial ℝ) : Polynomial ℝ :=
  let b := c + Q2 • forward (forward c)
  b + Q2 • backward (backward b) + (4 * Q2) • backward (forward c)

def massOperator (p : Point) (k : Frequency) (c : Polynomial ℝ) : Polynomial ℝ :=
  (p.1.density * p.1.depth) • backward (backward (forward (forward c))) +
    (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • backward (forward c)

def top : Polynomial ℝ := backward (C 1)

theorem curvatureOperator_denotes (Q : ℝ) (c : Polynomial ℝ) :
    toL2 (curvatureOperator (Q ^ 2) c) =
      FreeSurfaceResidualCoercivity.curvatureOperator Q (toL2 c) := by
  simp only [curvatureOperator, toL2_add, toL2_smul, ← K_toL2, ← Kstar_toL2,
    FreeSurfaceResidualCoercivity.curvatureOperator, curvatureMap_apply,
    add_apply, smul_apply,
    ContinuousLinearMap.comp_apply]

theorem top_denotes : toL2 top = Kstar one := by
  rw [top, ← Kstar_toL2, toL2_C, one_smul]

end Poly

def massOperator (p : Point) (k : Frequency) (c : L2) : L2 :=
  (p.1.density * p.1.depth) • Kstar (Kstar (K (K c))) +
    (p.1.density / (waveNumber k ^ 2 * p.1.depth)) • Kstar (K c)

theorem massOperator_smul (p : Point) (k : Frequency) (a : ℝ) (c : L2) :
    massOperator p k (a • c) = a • massOperator p k c := by
  simp only [massOperator, map_smul]
  module

theorem massOperator_denotes (p : Point) (k : Frequency) (c : Polynomial ℝ) :
    FreeSurfacePolynomialDenotation.toL2 (Poly.massOperator p k c) =
      massOperator p k (FreeSurfacePolynomialDenotation.toL2 c) := by
  simp only [Poly.massOperator, FreeSurfacePolynomialDenotation.toL2_add,
    FreeSurfacePolynomialDenotation.toL2_smul, ← FreeSurfacePolynomialDenotation.K_toL2,
    ← FreeSurfacePolynomialDenotation.Kstar_toL2, massOperator]

/-- The second test coordinate is arbitrary and its contribution vanishes exactly. -/
theorem scalar_mass_pairing (p : Point) (k : Frequency) (c : L2) (v : ScalarV p k) :
    inner ℝ (scalarInclusion p k (scalarAuxiliary p k c)) (scalarInclusion p k v) =
      inner ℝ (massOperator p k c) (scalarCurvature p k v) := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarAuxiliary, scalarInclusion_coordinates, scalarInclusion_coordinates,
    scalarCurvature_coordinates]
  change inner ℝ (massMap p k (FreeSurfaceHilbert.primitiveData (WithLp.toLp 2 ![c, 0])))
    (massMap p k (FreeSurfaceHilbert.primitiveData d)) = _
  rw [massMap_inner]
  simp only [FreeSurfaceHilbert.primitiveData_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, inner_zero_left, mul_zero, add_zero,
    massOperator, inner_add_left, real_inner_smul_left, Kstar_inner]

theorem scalar_normal_pairing (p : Point) (k : Frequency) (v : ScalarV p k) :
    scalarTrace p k (scalarInclusion p k v) = inner ℝ (Kstar one) (scalarCurvature p k v) := by
  obtain ⟨d, rfl⟩ := (strainCoordinates p k).surjective v
  rw [scalarInclusion_coordinates, scalarTrace_coordinates, scalarCurvature_coordinates,
    Kstar_inner]
  rfl

def chartCurvature (chart : free_surface.Chart) : Polynomial ℝ :=
  (FreeSurfacePolynomial.realPolynomial (Navier.FreeSurface.Meaning.semanticWords chart)).derivative.derivative

theorem chartCurvature_denotes (chart : free_surface.Chart) :
    FreeSurfacePolynomialDenotation.toL2 (chartCurvature chart) =
      (FreeSurfacePolynomial.profile (Navier.FreeSurface.Meaning.semanticWords chart)).secondL2 := rfl

def phaseChartCurvature (chart : free_surface.Chart) (a : PhaseVector) : PhaseCurvature :=
  WithLp.toLp 2 (fun i => a i • FreeSurfacePolynomialDenotation.toL2 (chartCurvature chart))

theorem chartLift_auxiliary (p : Point) (k : Frequency) (chart : free_surface.Chart) (a : PhaseVector) :
    chartLift p k chart a = phaseAuxiliary p k (phaseChartCurvature chart a) := by
  apply PiLp.ext
  intro i
  change a i • strainCoordinates p k (WithLp.toLp 2 ![_, 0]) =
    strainCoordinates p k (WithLp.toLp 2 ![a i • _, 0])
  rw [← map_smul]
  congr 1
  apply PiLp.ext
  intro j
  fin_cases j
  · change a i • (FreeSurfacePolynomial.profile (Navier.FreeSurface.Meaning.semanticWords chart)).secondL2 =
      a i • FreeSurfacePolynomialDenotation.toL2 (chartCurvature chart)
    rfl
  · change a i • (0 : L2) = 0
    exact smul_zero _

def densityPolynomial (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (start t : ℝ) (i : Fin 2) : Polynomial ℝ :=
  let p := actualPositivePoint r parameters
  targetQ r parameters k start t i • Poly.top -
    (physicalScale p k * q r start t i) • Poly.curvatureOperator ((modeDepth p k) ^ 2) (chartCurvature r.chart) -
    qDot r i • Poly.massOperator p k (chartCurvature r.chart)

def density (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (start t : ℝ) : PhaseCurvature :=
  WithLp.toLp 2 (fun i => FreeSurfacePolynomialDenotation.toL2 (densityPolynomial r parameters k start t i))

theorem density_apply (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (start t : ℝ) (i : Fin 2) :
    density r parameters k start t i =
      targetQ r parameters k start t i • Kstar one -
        (physicalScale (actualPositivePoint r parameters) k * q r start t i) •
          curvatureOperator (modeDepth (actualPositivePoint r parameters) k)
            (FreeSurfacePolynomialDenotation.toL2 (chartCurvature r.chart)) -
        qDot r i • massOperator (actualPositivePoint r parameters) k
          (FreeSurfacePolynomialDenotation.toL2 (chartCurvature r.chart)) := by
  simp only [density, densityPolynomial, PiLp.toLp_apply, FreeSurfacePolynomialDenotation.toL2_sub,
    FreeSurfacePolynomialDenotation.toL2_smul, Poly.top_denotes, Poly.curvatureOperator_denotes,
    massOperator_denotes]

theorem represents_density (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters)
    (k : Frequency) (start t : ℝ) :
    RepresentsPhaseResidual (actualPositivePoint r parameters) k
      (residual r parameters k start t) (density r parameters k start t) := by
  intro v
  rw [residual_apply, chartLift_auxiliary,
    phaseAuxiliary_pairing _ _ (actualPositivePoint r parameters).2.depth]
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [density_apply, inner_sub_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]
  rw [real_inner_comm]
  change targetQ r parameters k start t i * scalarTrace _ k (scalarInclusion _ k (v i)) -
    _ - inner ℝ (scalarInclusion _ k (chartLift _ k r.chart (qDot r) i))
      (scalarInclusion _ k (v i)) = _
  rw [scalar_normal_pairing, chartLift_auxiliary]
  change _ - _ - inner ℝ (scalarInclusion _ k (scalarAuxiliary _ k
    (qDot r i • FreeSurfacePolynomialDenotation.toL2 (chartCurvature r.chart)))) _ = _
  rw [scalar_mass_pairing]
  simp only [phaseOperator, phaseChartCurvature, phaseCurvature_apply, PiLp.toLp_apply,
    map_smul, real_inner_smul_left, massOperator_smul]
  ring

theorem source_completion_bounds (receipt : free_surface.CellReceipt)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters)
    (k : Frequency) (start t : ℝ) (auxiliary : Fin 2 → Polynomial ℝ) :
    let r := receipt.reconstruction
    let p := actualPositivePoint r parameters
    let g := density r parameters k start t
    let y : PhaseCurvature := WithLp.toLp 2 (fun i => FreeSurfacePolynomialDenotation.toL2 (auxiliary i))
    max 0 (2 * inner ℝ g y - physicalScale p k * phaseEnergy (modeDepth p k) y) ≤
      ‖residual r parameters k start t‖ ^ 2 ∧
    ‖residual r parameters k start t‖ ^ 2 ≤
      2 * inner ℝ g y - physicalScale p k * phaseEnergy (modeDepth p k) y +
        ‖g - physicalScale p k • phaseOperator (modeDepth p k) y‖ ^ 2 /
          (physicalScale p k * lower) :=
  phase_completion_of_action _ _ (actualPositivePoint _ parameters).2.depth
    (actualPositivePoint _ parameters).2.viscosity _ _ _ (represents_density _ parameters k start t)

/-- Actual source receipt meaning transports the owner's admission without a new physical tuple. -/
theorem receipt_parameters (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Navier.FreeSurface.Success.OwnerInvariant owner)
    (meaning : Navier.FreeSurface.Success.ReceiptMeaning owner bytes receipt) :
    Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters := by
  obtain ⟨_, _, _, _, parameters, _, _, _, _, _, _, _, _, _, _, _, _⟩ := meaning
  rw [parameters]
  exact invariant.1

theorem actual_receipt_represents_density (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Navier.FreeSurface.Success.OwnerInvariant owner)
    (meaning : Navier.FreeSurface.Success.ReceiptMeaning owner bytes receipt)
    (k : Frequency) (start t : ℝ) :
    let parameters := receipt_parameters owner bytes receipt invariant meaning
    RepresentsPhaseResidual (actualPositivePoint receipt.reconstruction parameters) k
      (residual receipt.reconstruction parameters k start t)
      (density receipt.reconstruction parameters k start t) :=
  represents_density _ _ k start t

end
end Navier.Semantics.FreeSurfaceSourcePolynomialResidual
