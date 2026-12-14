import Navier.Semantics.FreeSurfaceModalCandidateBounds
import Navier.Semantics.FreeSurfaceModalCandidateStability
import Navier.Semantics.FreeSurfaceSourceStateCertificate
import Navier.FreeSurface.ObservationExecution
import Navier.Semantics.FreeSurfaceModeTractionContinuous

/-! Compatible weak references compared to actual emitted modal candidates. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateComparison

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceModalCandidateLift
  FreeSurfaceModalCandidateResidual FreeSurfaceModalCandidateBounds
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModalCandidateStability
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

theorem classical_weak_identity (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    (u du : ℝ → W p k) (derivative : ∀ t, HasDerivAt u (du t) t) (continuousDu : Continuous du) :
    HasWeakTimeDerivative p k a b u (fun t => formPivot p k (du t)) := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro theta smooth _ support
  have atA : theta a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : theta b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have continuousU : Continuous u :=
    continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  have first : Continuous (fun t => deriv theta t • formPivot p k (u t)) :=
    (smooth.continuous_deriv (by norm_num)).smul ((formPivot p k).continuous.comp continuousU)
  have second : Continuous (fun t => theta t • formPivot p k (du t)) :=
    smooth.continuous.smul ((formPivot p k).continuous.comp continuousDu)
  have productDerivative (t : ℝ) : HasDerivAt (fun s => theta s • formPivot p k (u s))
      (deriv theta t • formPivot p k (u t) + theta t • formPivot p k (du t)) t := by
    have d := ((smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).smul
      ((formPivot p k).hasFDerivAt.comp_hasDerivAt t (derivative t))
    change HasDerivAt (fun s => theta s • formPivot p k (u s))
      (theta t • formPivot p k (du t) + deriv theta t • formPivot p k (u t)) t at d
    simpa only [add_comm] using d
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc a b) => productDerivative t)
    ((first.add second).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (first.intervalIntegrable a b) (second.intervalIntegrable a b)] at ftc
  simp only [atA, atB, zero_smul, sub_self] at ftc
  apply eq_neg_iff_add_eq_zero.mpr
  change (∫ t in Icc a b, deriv theta t • formPivot p k (u t)) +
    (∫ t in Icc a b, theta t • formPivot p k (du t)) = 0
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le] using ftc

theorem candidate_weak_time_derivative (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    HasWeakTimeDerivative _ k start (start + step) (candidateForm r parameters k start)
      (fun _ => formPivot _ k (candidateRate r parameters k)) :=
  classical_weak_identity _ k (by norm_num [step]) _ _
    (candidateForm_deriv r parameters k start) continuous_const

def announced (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency)
    (start t : ℝ) : StrongDual ℝ (V (actualPositivePoint r parameters) k) :=
  FreeSurfaceModeTraction.normalLoad _ k (forcing r start t)

def loadDefect (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k)) (t : ℝ) :
    StrongDual ℝ (V (actualPositivePoint r parameters) k) := external t - announced r parameters k start t

def combinedResidual (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k)) (t : ℝ) :
    StrongDual ℝ (V (actualPositivePoint r parameters) k) :=
  residual r parameters k start t + loadDefect r parameters k start external t

theorem announced_memLp (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    MemLp (announced r parameters k start) 2 (timeMeasure start (start + step)) :=
  (FreeSurfaceModeTraction.normalLoad _ k).comp_memLp'
    (continuous_memLp _ (affine_continuous _ _ _) _ _)

theorem reference_subtraction (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k))
    (reference : ℝ → W (actualPositivePoint r parameters) k)
    (hf : MemLp external 2 (timeMeasure start (start + step)))
    (hu : MemLp reference 2 (timeMeasure start (start + step)))
    (weak : HasWeakTimeDerivative _ k start (start + step) reference
      (FreeSurfaceModeWeakEnergy.evolutionRhs _ k external reference)) :
    HasWeakTimeDerivative _ k start (start + step) (reference - candidateForm r parameters k start)
      (coupledDerivative _ k (reference - candidateForm r parameters k start)
        (combinedResidual r parameters k start external) (FreeSurfaceSourceCharges.kinematicDiscrepancy r start)) := by
  let p := actualPositivePoint r parameters
  have difference := FreeSurfaceModeWeakUniqueness.weak_derivative_sub p k start (start + step)
    hu (continuous_memLp _ (candidateForm_continuous r parameters k start) _ _)
    (FreeSurfaceModeWeakEnergy.evolutionRhs_memL2 p k hf hu) (memLp_const _)
    weak (candidate_weak_time_derivative r parameters k start)
  have same : FreeSurfaceModeWeakEnergy.evolutionRhs p k external reference -
      (fun _ => formPivot p k (candidateRate r parameters k)) =
      coupledDerivative p k (reference - candidateForm r parameters k start)
        (combinedResidual r parameters k start external) (FreeSurfaceSourceCharges.kinematicDiscrepancy r start) := by
    funext t
    have rate := eq_sub_of_add_eq (reconstruction_balance r parameters k start t)
    simp only [Pi.sub_apply, FreeSurfaceModeWeakEnergy.evolutionRhs]
    rw [rate]
    simp only [coupledDerivative, Pi.sub_apply, map_sub, map_add, combinedResidual, loadDefect, announced]
    abel
  rwa [same] at difference

theorem cell_comparison (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k))
    (reference : ℝ → W (actualPositivePoint r parameters) k)
    (U : ℝ → X (actualPositivePoint r parameters) k)
    (hf : MemLp external 2 (timeMeasure start (start + step)))
    (hu : MemLp reference 2 (timeMeasure start (start + step)))
    (weak : HasWeakTimeDerivative _ k start (start + step) reference
      (FreeSurfaceModeWeakEnergy.evolutionRhs _ k external reference))
    (continuousU : ContinuousOn U (Icc start (start + step)))
    (aeU : U =ᵐ[timeMeasure start (start + step)] fun t => stateInclusion _ k (reference t)) :
    ∀ t ∈ Icc start (start + step), ‖U t - candidateState r parameters k start t‖ ≤
      Real.sqrt (‖U start - candidateState r parameters k start start‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ s in start..t, ‖combinedResidual r parameters k start external s‖ ^ 2) +
      ∫ s in start..t, ‖physicalKinematicInsert (actualPositivePoint r parameters) k
        (FreeSurfaceSourceCharges.kinematicDiscrepancy r start s)‖ := by
  let p := actualPositivePoint r parameters
  have hatLp := continuous_memLp _ (candidateForm_continuous r parameters k start) start (start + step)
  have residualLp := continuous_memLp _ (residual_continuous r parameters k start) start (start + step)
  have mismatchLp := hf.sub (announced_memLp r parameters k start)
  have kinematicLp := continuous_memLp _
    (FreeSurfaceSourceReconstruction.kinematicDiscrepancy_continuous r start) start (start + step)
  obtain ⟨E, _, _, bound, unique⟩ := weak_stability p k (by norm_num [step])
    (reference - candidateForm r parameters k start) (combinedResidual r parameters k start external)
    (FreeSurfaceSourceCharges.kinematicDiscrepancy r start) (hu.sub hatLp)
    (residualLp.add mismatchLp) kinematicLp (reference_subtraction r parameters k start external reference hf hu weak)
  have represents : (U - candidateState r parameters k start) =ᵐ[timeMeasure start (start + step)]
      fun t => stateInclusion p k ((reference - candidateForm r parameters k start) t) := by
    filter_upwards [aeU] with t ht
    simp only [Pi.sub_apply, ht, candidateState, map_sub]
    rfl
  have same := unique (U - candidateState r parameters k start)
    (continuousU.sub (candidateState_continuous r parameters k start).continuousOn) represents
  intro t ht
  simpa only [← same ht, ← same ⟨le_rfl, by norm_num [step]⟩, Pi.sub_apply] using
    bound start ⟨le_rfl, by norm_num [step]⟩ t ht ht.1

theorem norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have bound := norm_add_le x y
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

def loadCharge (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k)) : ℝ :=
  ∫ t, ‖loadDefect r parameters k start external t‖ ^ 2 ∂FreeSurfaceTimeCertificate.cellMeasure start

theorem loadCharge_nonneg (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k)) :
    0 ≤ loadCharge r parameters k start external := integral_nonneg (fun _ => sq_nonneg _)

theorem combined_integral_bound (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k))
    (hf : MemLp external 2 (timeMeasure start (start + step))) :
    (∫ t, ‖combinedResidual r parameters k start external t‖ ^ 2 ∂FreeSurfaceTimeCertificate.cellMeasure start) ≤
      2 * (step * residualCap r parameters k ^ 2) + 2 * loadCharge r parameters k start external := by
  have hr := continuous_memLp _ (residual_continuous r parameters k start) start (start + step)
  have hd : MemLp (loadDefect r parameters k start external) 2 (timeMeasure start (start + step)) :=
    hf.sub (announced_memLp r parameters k start)
  have hc := integral_mono_ae (hr.add hd).norm.integrable_sq
    ((hr.norm.integrable_sq.const_mul 2).add (hd.norm.integrable_sq.const_mul 2))
    (ae_of_all _ (fun t => norm_add_sq_le (residual r parameters k start t) (loadDefect r parameters k start external t)))
  simp only [Pi.add_apply] at hc
  rw [integral_add (hr.norm.integrable_sq.const_mul 2) (hd.norm.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hc
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left (residual_squared_integral r parameters k start) (by norm_num)) le_rfl)

theorem kinematic_integral_bound (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    (∫ t, ‖physicalKinematicInsert (actualPositivePoint r parameters) k
      (FreeSurfaceSourceCharges.kinematicDiscrepancy r start t)‖ ∂FreeSurfaceTimeCertificate.cellMeasure start) ≤
      step * kinematicCap r parameters k := by
  have hz := continuous_memLp _
    (FreeSurfaceSourceReconstruction.kinematicDiscrepancy_continuous r start) start (start + step)
  have hi := (((physicalKinematicInsert (actualPositivePoint r parameters) k).comp_memLp' hz).norm).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have bound := integral_mono_ae hi (integrable_const (kinematicCap r parameters k))
    (show (fun t => ‖physicalKinematicInsert (actualPositivePoint r parameters) k
      (FreeSurfaceSourceCharges.kinematicDiscrepancy r start t)‖) ≤ᵐ[FreeSurfaceTimeCertificate.cellMeasure start]
      fun _ => kinematicCap r parameters k from by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact kinematic_bound r parameters k start t ht)
  simp only [integral_const, smul_eq_mul] at bound
  change (∫ t, ‖physicalKinematicInsert (actualPositivePoint r parameters) k
      (FreeSurfaceSourceCharges.kinematicDiscrepancy r start t)‖ ∂FreeSurfaceTimeCertificate.cellMeasure start) ≤
    (FreeSurfaceTimeCertificate.cellMeasure start).real univ * kinematicCap r parameters k at bound
  rwa [FreeSurfaceTimeCertificate.cellMeasure_real] at bound

theorem cell_conservative_comparison (r : free_surface.CellReconstruction)
    (parameters : Navier.FreeSurface.Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k))
    (reference : ℝ → W (actualPositivePoint r parameters) k)
    (U : ℝ → X (actualPositivePoint r parameters) k)
    (hf : MemLp external 2 (timeMeasure start (start + step)))
    (hu : MemLp reference 2 (timeMeasure start (start + step)))
    (weak : HasWeakTimeDerivative _ k start (start + step) reference
      (FreeSurfaceModeWeakEnergy.evolutionRhs _ k external reference))
    (continuousU : ContinuousOn U (Icc start (start + step)))
    (aeU : U =ᵐ[timeMeasure start (start + step)] fun t => stateInclusion _ k (reference t)) :
    ∀ t ∈ Icc start (start + step), ‖U t - candidateState r parameters k start t‖ ≤
      Real.sqrt (‖U start - candidateState r parameters k start start‖ ^ 2 +
        step * residualCap r parameters k ^ 2 + loadCharge r parameters k start external) +
        step * kinematicCap r parameters k := by
  have hr := continuous_memLp _ (residual_continuous r parameters k start) start (start + step)
  have hc := hr.add (hf.sub (announced_memLp r parameters k start))
  have hz := continuous_memLp _
    (FreeSurfaceSourceReconstruction.kinematicDiscrepancy_continuous r start) start (start + step)
  have hi := (((physicalKinematicInsert (actualPositivePoint r parameters) k).comp_memLp' hz).norm).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  intro t ht
  have residualPrefix := (FreeSurfaceSourceStateCertificate.nonnegative_prefix_le_cell start _
    hc.norm.integrable_sq (fun _ => sq_nonneg _) ht).trans (combined_integral_bound r parameters k start external hf)
  change (∫ s in start..t, ‖combinedResidual r parameters k start external s‖ ^ 2) ≤
    2 * (step * residualCap r parameters k ^ 2) + 2 * loadCharge r parameters k start external at residualPrefix
  have kinematicPrefix := (FreeSurfaceSourceStateCertificate.nonnegative_prefix_le_cell start _
    hi (fun _ => norm_nonneg _) ht).trans (kinematic_integral_bound r parameters k start)
  have half : (1 / 2 : ℝ) * (∫ s in start..t, ‖combinedResidual r parameters k start external s‖ ^ 2) ≤
      step * residualCap r parameters k ^ 2 + loadCharge r parameters k start external := by linarith
  exact (cell_comparison r parameters k start external reference U hf hu weak continuousU aeU t ht).trans
    (add_le_add (Real.sqrt_le_sqrt (by linarith)) kinematicPrefix)

end
end Navier.Semantics.FreeSurfaceModalCandidateComparison
