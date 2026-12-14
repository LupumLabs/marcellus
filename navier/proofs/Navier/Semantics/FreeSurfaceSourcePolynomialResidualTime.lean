import Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab

/-! Closed affine-time integrals for source-connected complete-space completion.
The signed center is integrated before lower clipping. -/

namespace Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily
  FreeSurfaceCellCertificate FreeSurfaceSourceCell FreeSurfaceSourceDual
  FreeSurfaceModalCandidateResidual FreeSurfaceSourcePolynomialResidual
  FreeSurfaceSourcePolynomialResidualSlab FreeSurfaceResidualCompletion FreeSurfaceResidualCoercivity
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

theorem quadratic_integral (A B C start : ℝ) :
    (∫ t in start..start + step,
      A + B * ((t - start) / step) + C * ((t - start) / step) ^ 2) =
      step * (A + B / 2 + C / 3) := by
  let f := fun t : ℝ => A + B * ((t - start) / step) + C * ((t - start) / step) ^ 2
  have normalized (s : ℝ) : f (step * s + start) = A + B * s + C * s ^ 2 := by
    dsimp [f]
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (show step ≠ 0 by norm_num [step])]
  have scaled := intervalIntegral.smul_integral_comp_mul_add
    (f := f) (a := (0 : ℝ)) (b := 1) step start
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at scaled
  rw [add_comm step start] at scaled
  change (∫ t in start..start + step, f t) = _
  rw [← scaled]
  simp_rw [normalized]
  congr 1
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pairIntegral (a0 a1 b0 b1 : E) : ℝ :=
  step * (inner ℝ a0 b0 + (inner ℝ a0 b1 + inner ℝ a1 b0) / 2 + inner ℝ a1 b1 / 3)

def squareIntegral (a0 a1 : E) : ℝ := step * (‖a0‖ ^ 2 + inner ℝ a0 a1 + ‖a1‖ ^ 2 / 3)

theorem pair_integral (a0 a1 b0 b1 : E) (start : ℝ) :
    (∫ t in start..start + step,
      inner ℝ (a0 + ((t - start) / step) • a1) (b0 + ((t - start) / step) • b1)) =
      pairIntegral a0 a1 b0 b1 := by
  have expanded (t : ℝ) :
      inner ℝ (a0 + ((t - start) / step) • a1) (b0 + ((t - start) / step) • b1) =
        inner ℝ a0 b0 + (inner ℝ a0 b1 + inner ℝ a1 b0) * ((t - start) / step) +
          inner ℝ a1 b1 * ((t - start) / step) ^ 2 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right]
    ring
  simp_rw [expanded]
  exact quadratic_integral _ _ _ start

theorem square_integral (a0 a1 : E) (start : ℝ) :
    (∫ t in start..start + step, ‖a0 + ((t - start) / step) • a1‖ ^ 2) =
      squareIntegral a0 a1 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [pair_integral]
  simp only [pairIntegral, squareIntegral, real_inner_self_eq_norm_sq, real_inner_comm a1 a0]
  ring

end Hilbert

theorem phaseOperator_add (Q : ℝ) (a b : PhaseCurvature) :
    phaseOperator Q (a + b) = phaseOperator Q a + phaseOperator Q b := by
  apply PiLp.ext
  intro i
  exact map_add _ _ _

theorem phaseOperator_smul (Q a : ℝ) (b : PhaseCurvature) :
    phaseOperator Q (a • b) = a • phaseOperator Q b := by
  apply PiLp.ext
  intro i
  exact map_smul (curvatureOperator Q) a (b i)

theorem phaseEnergy_inner (Q : ℝ) (y : PhaseCurvature) :
    phaseEnergy Q y = inner ℝ (phaseOperator Q y) y := by
  rw [phaseEnergy, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (curvatureOperator_pairing Q (y i) (y i)).trans (curvatureForm_self Q (y i)) |>.symm

/-- Integrating the full-space bound does not turn a finite residual lower bound into an output lower bound. -/
theorem affine_completion_integral (p : Point) (k : Frequency)
    (R : ℝ → StrongDual ℝ (V p k)) (g0 g1 y0 y1 : PhaseCurvature) (start : ℝ)
    (represented : ∀ t, RepresentsPhaseResidual p k (R t) (g0 + ((t - start) / step) • g1))
    (continuousR : Continuous R) :
    let Q := modeDepth p k
    let α := physicalScale p k
    let center := 2 * pairIntegral g0 g1 y0 y1 -
      α * pairIntegral (phaseOperator Q y0) (phaseOperator Q y1) y0 y1
    let d0 := g0 - α • phaseOperator Q y0
    let d1 := g1 - α • phaseOperator Q y1
    max 0 center ≤ (∫ t in start..start + step, ‖R t‖ ^ 2) ∧
      (∫ t in start..start + step, ‖R t‖ ^ 2) ≤ center + squareIntegral d0 d1 / (α * lower) := by
  dsimp only
  let g := fun t => g0 + ((t - start) / step) • g1
  let y := fun t => y0 + ((t - start) / step) • y1
  let oy := fun t => phaseOperator (modeDepth p k) y0 + ((t - start) / step) • phaseOperator (modeDepth p k) y1
  let c := fun t => 2 * inner ℝ (g t) (y t) - physicalScale p k * inner ℝ (oy t) (y t)
  let d := fun t => g0 - physicalScale p k • phaseOperator (modeDepth p k) y0 +
    ((t - start) / step) • (g1 - physicalScale p k • phaseOperator (modeDepth p k) y1)
  have op (t : ℝ) : phaseOperator (modeDepth p k) (y t) = oy t := by
    exact (phaseOperator_add _ _ _).trans (by rw [phaseOperator_smul])
  have defect (t : ℝ) : g t - physicalScale p k • phaseOperator (modeDepth p k) (y t) = d t := by
    rw [op]
    dsimp [g, oy, d]
    module
  have hc : Continuous c := by dsimp [c, g, y, oy]; fun_prop
  have hd : Continuous d := by dsimp [d]; fun_prop
  have centerIntegral : (∫ t in start..start + step, c t) =
      2 * pairIntegral g0 g1 y0 y1 - physicalScale p k *
        pairIntegral (phaseOperator (modeDepth p k) y0) (phaseOperator (modeDepth p k) y1) y0 y1 := by
    dsimp [c]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, pair_integral, pair_integral]
    all_goals exact Continuous.intervalIntegrable (by dsimp [g, y, oy]; fun_prop) _ _
  have defectIntegral : (∫ t in start..start + step, ‖d t‖ ^ 2 / (physicalScale p k * lower)) =
      squareIntegral (g0 - physicalScale p k • phaseOperator (modeDepth p k) y0)
        (g1 - physicalScale p k • phaseOperator (modeDepth p k) y1) / (physicalScale p k * lower) := by
    rw [intervalIntegral.integral_div, square_integral]
  have bounds (t : ℝ) : c t ≤ ‖R t‖ ^ 2 ∧
      ‖R t‖ ^ 2 ≤ c t + ‖d t‖ ^ 2 / (physicalScale p k * lower) := by
    have h := phase_completion_of_action p k p.2.depth p.2.viscosity (R t) (g t) (y t) (represented t)
    rw [phaseEnergy_inner, defect, op] at h
    exact ⟨(le_max_right 0 _).trans h.1, h.2⟩
  have hab : start ≤ start + step := by norm_num [step]
  have low := intervalIntegral.integral_mono_ae_restrict (μ := volume) hab
    (hc.intervalIntegrable _ _) ((continuousR.norm.pow 2).intervalIntegrable _ _)
    (ae_of_all _ (fun t => (bounds t).1))
  have high := intervalIntegral.integral_mono_ae_restrict (μ := volume) hab
    ((continuousR.norm.pow 2).intervalIntegrable _ _)
    ((hc.add ((hd.norm.pow 2).div_const _)).intervalIntegrable _ _)
    (ae_of_all _ (fun t => (bounds t).2))
  rw [centerIntegral] at low
  simp only [Pi.add_apply] at high
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (((hd.norm.pow 2).div_const _).intervalIntegrable _ _), centerIntegral, defectIntegral] at high
  exact ⟨max_le (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)) low, high⟩

theorem source_affine_completion_integral (receipt : free_surface.CellReceipt)
    (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters) (k : Frequency)
    (start : ℝ) (poly0 poly1 : Fin 2 → Polynomial ℝ) :
    let r := receipt.reconstruction
    let p := actualPositivePoint r parameters
    let g0 := density r parameters k start start
    let g1 := density r parameters k start (start + step) - g0
    let y0 : PhaseCurvature := WithLp.toLp 2 (fun i => FreeSurfacePolynomialDenotation.toL2 (poly0 i))
    let y1 : PhaseCurvature := WithLp.toLp 2 (fun i => FreeSurfacePolynomialDenotation.toL2 (poly1 i))
    let Q := modeDepth p k
    let α := physicalScale p k
    let center := 2 * pairIntegral g0 g1 y0 y1 -
      α * pairIntegral (phaseOperator Q y0) (phaseOperator Q y1) y0 y1
    let d0 := g0 - α • phaseOperator Q y0
    let d1 := g1 - α • phaseOperator Q y1
    max 0 center ≤ (∫ t in start..start + step, ‖residual r parameters k start t‖ ^ 2) ∧
      (∫ t in start..start + step, ‖residual r parameters k start t‖ ^ 2) ≤
        center + squareIntegral d0 d1 / (α * lower) := by
  apply affine_completion_integral _ _ _ _ _ _ _ start
  · intro t
    rw [← density_affine]
    exact represents_density _ parameters k start t
  · exact residual_continuous _ parameters k start

theorem kinematic_affine (r : free_surface.CellReconstruction) (start t : ℝ) :
    FreeSurfaceSourceCharges.kinematicDiscrepancy r start t =
      FreeSurfaceSourceCharges.kinematicDiscrepancy r start start + ((t - start) / step) •
        (FreeSurfaceSourceCharges.kinematicDiscrepancy r start (start + step) -
          FreeSurfaceSourceCharges.kinematicDiscrepancy r start start) := by
  simp only [FreeSurfaceSourceCharges.kinematicDiscrepancy, q, forcing, height, affine,
    sub_self, zero_div, zero_smul, add_zero, add_sub_cancel_left,
    div_self (show step ≠ 0 by norm_num [step]), one_smul]
  module

/-- This separately paid time-shape term is not part of the momentum density. -/
theorem source_kinematic_square_integral (receipt : free_surface.CellReceipt) (start : ℝ) :
    (∫ t in start..start + step,
      ‖FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start t‖ ^ 2) =
      squareIntegral (FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start)
        (FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start (start + step) -
          FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start) := by
  conv_lhs => arg 1; ext t; rw [kinematic_affine]
  exact square_integral _ _ start

end
end Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime
