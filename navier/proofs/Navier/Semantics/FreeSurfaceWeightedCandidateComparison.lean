import Navier.Semantics.FreeSurfaceModalCandidatePrefix
import Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime
import Navier.Semantics.FreeSurfaceWeightedEvolution

/-! Whole-cell residual accounting for the actual modal candidate. -/

namespace Navier.Semantics.FreeSurfaceWeightedCandidateComparison

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceModalCandidateLift
  FreeSurfaceModalCandidateResidual FreeSurfaceModalCandidateComparison
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceSourcePolynomialResidualTime FreeSurfaceResidualCompletion
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

abbrev Mixing := { c : ℝ // 0 < c }

/-- A vanishing mismatch retains the sharp half coefficient. -/
def combinedEnergy (mix : Mixing) (momentum mismatch : ℝ) : ℝ :=
  if mismatch = 0 then momentum / 2 else
    ((1 + mix.1) * momentum + (1 + mix.1⁻¹) * mismatch) / 2

theorem combinedEnergy_nonneg (mix : Mixing) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    0 ≤ combinedEnergy mix R L := by
  have positive := mix.2
  unfold combinedEnergy
  split_ifs <;> positivity

theorem combinedEnergy_matched (mix : Mixing) (R : ℝ) : combinedEnergy mix R 0 = R / 2 := by
  simp [combinedEnergy]

theorem combinedEnergy_mono (mix : Mixing) {R S L : ℝ} (bound : R ≤ S) :
    combinedEnergy mix R L ≤ combinedEnergy mix S L := by
  unfold combinedEnergy
  split_ifs
  · linarith
  · exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left bound (show 0 ≤ 1 + mix.1 by linarith [mix.2])) le_rfl) (by norm_num)

theorem norm_add_sq_young {E : Type*} [SeminormedAddCommGroup E]
    (mix : Mixing) (x y : E) :
    ‖x + y‖ ^ 2 ≤ (1 + mix.1) * ‖x‖ ^ 2 + (1 + mix.1⁻¹) * ‖y‖ ^ 2 := by
  have triangle := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have inv : mix.1 * mix.1⁻¹ = 1 := mul_inv_cancel₀ mix.2.ne'
  have cross : 2 * ‖x‖ * ‖y‖ ≤ mix.1 * ‖x‖ ^ 2 + mix.1⁻¹ * ‖y‖ ^ 2 := by
    have cancel := congrArg (fun z : ℝ => z * ‖y‖ ^ 2) inv
    have scaled : mix.1 * (2 * ‖x‖ * ‖y‖) ≤
        mix.1 * (mix.1 * ‖x‖ ^ 2 + mix.1⁻¹ * ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg (mix.1 * ‖x‖ - ‖y‖)]
    exact le_of_mul_le_mul_left scaled mix.2
  nlinarith

def residualEnergy (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) : ℝ :=
  ∫ t, ‖residual r parameters k start t‖ ^ 2 ∂FreeSurfaceTimeCertificate.cellMeasure start

/-- The two inputs remain separately inspectable before Young's inequality. -/
theorem combined_integral_le (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k))
    (hf : MemLp external 2 (timeMeasure start (start + step))) (mix : Mixing) :
    (1 / 2 : ℝ) * (∫ t, ‖combinedResidual r parameters k start external t‖ ^ 2
      ∂FreeSurfaceTimeCertificate.cellMeasure start) ≤
        combinedEnergy mix (residualEnergy r parameters k start) (loadCharge r parameters k start external) := by
  have hr := continuous_memLp _ (residual_continuous r parameters k start) start (start + step)
  have hd := hf.sub (announced_memLp r parameters k start)
  change MemLp (loadDefect r parameters k start external) 2
    (FreeSurfaceTimeCertificate.cellMeasure start) at hd
  change MemLp (residual r parameters k start) 2
    (FreeSurfaceTimeCertificate.cellMeasure start) at hr
  by_cases matched : loadCharge r parameters k start external = 0
  · have zero := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg
        ‖loadDefect r parameters k start external t‖) hd.norm.integrable_sq).mp matched
    have same : (fun t => ‖combinedResidual r parameters k start external t‖ ^ 2) =ᵐ[
        FreeSurfaceTimeCertificate.cellMeasure start]
        fun t => ‖residual r parameters k start t‖ ^ 2 := by
      filter_upwards [zero] with t ht
      have h : loadDefect r parameters k start external t = 0 := by
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
      simp only [combinedResidual, h, add_zero]
    rw [integral_congr_ae same, matched, combinedEnergy_matched]
    unfold residualEnergy
    ring_nf
    exact le_rfl
  · have bound := integral_mono_ae (hr.add hd).norm.integrable_sq
      ((hr.norm.integrable_sq.const_mul (1 + mix.1)).add
        (hd.norm.integrable_sq.const_mul (1 + mix.1⁻¹)))
      (ae_of_all _ (fun t => norm_add_sq_young mix (residual r parameters k start t)
        (loadDefect r parameters k start external t)))
    simp only [Pi.add_apply] at bound
    rw [integral_add (hr.norm.integrable_sq.const_mul _) (hd.norm.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul] at bound
    rw [combinedEnergy, if_neg matched]
    change (1 / 2 : ℝ) * _ ≤ ((1 + mix.1) * _ + (1 + mix.1⁻¹) * _) / 2
    change (1 / 2 : ℝ) * (∫ t, ‖residual r parameters k start t + loadDefect r parameters k start external t‖ ^ 2
      ∂FreeSurfaceTimeCertificate.cellMeasure start) ≤ _
    unfold residualEnergy loadCharge
    linarith only [bound]

def kinematicEnergy (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) : ℝ :=
  ∫ t, ‖physicalKinematicInsert (actualPositivePoint r parameters) k
    (FreeSurfaceSourceCharges.kinematicDiscrepancy r start t)‖
      ∂FreeSurfaceTimeCertificate.cellMeasure start

/-- The source kinematic square is evaluated independently of momentum completion. -/
def kinematicSquareUpper (receipt : free_surface.CellReceipt)
    (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters) (k : Frequency) (start : ℝ) : ℝ :=
  heightScale (actualPositivePoint receipt.reconstruction parameters) k *
    Real.sqrt (step * squareIntegral
      (FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start)
      (FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start (start + step) -
        FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start))

theorem kinematicEnergy_le_square (receipt : free_surface.CellReceipt)
    (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters) (k : Frequency) (start : ℝ) :
    kinematicEnergy receipt.reconstruction parameters k start ≤ kinematicSquareUpper receipt parameters k start := by
  let z := FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start
  have hz := continuous_memLp _
    (FreeSurfaceSourceReconstruction.kinematicDiscrepancy_continuous receipt.reconstruction start) start (start + step)
  have square : (∫ t, ‖z t‖ ^ 2 ∂FreeSurfaceTimeCertificate.cellMeasure start) =
      squareIntegral (z start) (z (start + step) - z start) := by
    rw [show FreeSurfaceTimeCertificate.cellMeasure start = volume.restrict (Icc start (start + step)) from rfl,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num [step] : start ≤ start + step)]
    exact source_kinematic_square_integral receipt start
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : ℝ => zero_le_one))
    (Eventually.of_forall (fun t => norm_nonneg (z t)))
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (1 : ℝ) : MemLp _ 2 (FreeSurfaceTimeCertificate.cellMeasure start)))
    (by simpa only [ENNReal.ofReal_ofNat, z, FreeSurfaceTimeCertificate.cellMeasure, timeMeasure] using hz.norm)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow] at holder
  rw [FreeSurfaceTimeCertificate.cellMeasure_real, square, ← Real.sqrt_mul (by norm_num [step] : 0 ≤ step)] at holder
  unfold kinematicEnergy kinematicSquareUpper
  simp_rw [physicalKinematicInsert_norm]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left holder (heightScale_pos _ k).le

/-- Whole-cell integrals dominate every covered time and retain separate kinematics. -/
theorem cell_integral_comparison (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint r parameters) k))
    (reference : ℝ → W (actualPositivePoint r parameters) k)
    (U : ℝ → X (actualPositivePoint r parameters) k)
    (hf : MemLp external 2 (timeMeasure start (start + step)))
    (hu : MemLp reference 2 (timeMeasure start (start + step)))
    (weak : HasWeakTimeDerivative _ k start (start + step) reference
      (FreeSurfaceModeWeakEnergy.evolutionRhs _ k external reference))
    (continuousU : ContinuousOn U (Icc start (start + step)))
    (aeU : U =ᵐ[timeMeasure start (start + step)] fun t => stateInclusion _ k (reference t))
    (mix : Mixing) :
    ∀ t ∈ Icc start (start + step), ‖U t - candidateState r parameters k start t‖ ≤
      Real.sqrt (‖U start - candidateState r parameters k start start‖ ^ 2 +
        combinedEnergy mix (residualEnergy r parameters k start) (loadCharge r parameters k start external)) +
      kinematicEnergy r parameters k start := by
  have hr := continuous_memLp _ (residual_continuous r parameters k start) start (start + step)
  have hc := hr.add (hf.sub (announced_memLp r parameters k start))
  have hz := continuous_memLp _
    (FreeSurfaceSourceReconstruction.kinematicDiscrepancy_continuous r start) start (start + step)
  have hi := (((physicalKinematicInsert (actualPositivePoint r parameters) k).comp_memLp' hz).norm).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  intro t ht
  have momentum := mul_le_mul_of_nonneg_left
    (FreeSurfaceSourceStateCertificate.nonnegative_prefix_le_cell start _ hc.norm.integrable_sq
      (fun _ => sq_nonneg _) ht) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have charge := momentum.trans (combined_integral_le r parameters k start external hf mix)
  have kin := FreeSurfaceSourceStateCertificate.nonnegative_prefix_le_cell start _ hi
    (fun _ => norm_nonneg _) ht
  exact (cell_comparison r parameters k start external reference U hf hu weak continuousU aeU t ht).trans
    (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl charge)) kin)

/-- This is the existing exact completion expression, with no residual-cap fallback. -/
def completionUpper (receipt : free_surface.CellReceipt)
    (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters) (k : Frequency)
    (start : ℝ) (poly0 poly1 : Fin 2 → Polynomial ℝ) : ℝ :=
  let r := receipt.reconstruction
  let p := actualPositivePoint r parameters
  let g0 := FreeSurfaceSourcePolynomialResidual.density r parameters k start start
  let g1 := FreeSurfaceSourcePolynomialResidual.density r parameters k start (start + step) - g0
  let y0 : FreeSurfaceResidualCompletion.PhaseCurvature := WithLp.toLp 2
    (fun i => FreeSurfacePolynomialDenotation.toL2 (poly0 i))
  let y1 : FreeSurfaceResidualCompletion.PhaseCurvature := WithLp.toLp 2
    (fun i => FreeSurfacePolynomialDenotation.toL2 (poly1 i))
  let Q := modeDepth p k
  let α := physicalScale p k
  let center := 2 * pairIntegral g0 g1 y0 y1 -
    α * pairIntegral (phaseOperator Q y0) (phaseOperator Q y1) y0 y1
  center + squareIntegral (g0 - α • phaseOperator Q y0) (g1 - α • phaseOperator Q y1) /
    (α * FreeSurfaceResidualCoercivity.lower)

theorem residualEnergy_le_completion (receipt : free_surface.CellReceipt)
    (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters) (k : Frequency)
    (start : ℝ) (poly0 poly1 : Fin 2 → Polynomial ℝ) :
    residualEnergy receipt.reconstruction parameters k start ≤ completionUpper receipt parameters k start poly0 poly1 := by
  have bound := (source_affine_completion_integral receipt parameters k start poly0 poly1).2
  change (∫ t in Icc start (start + step), ‖residual _ parameters k start t‖ ^ 2) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num [step] : start ≤ start + step)]
  exact bound

theorem cell_completion_comparison (receipt : free_surface.CellReceipt)
    (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters) (k : Frequency) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (actualPositivePoint receipt.reconstruction parameters) k))
    (reference : ℝ → W (actualPositivePoint receipt.reconstruction parameters) k)
    (U : ℝ → X (actualPositivePoint receipt.reconstruction parameters) k)
    (hf : MemLp external 2 (timeMeasure start (start + step)))
    (hu : MemLp reference 2 (timeMeasure start (start + step)))
    (weak : HasWeakTimeDerivative _ k start (start + step) reference
      (FreeSurfaceModeWeakEnergy.evolutionRhs _ k external reference))
    (continuousU : ContinuousOn U (Icc start (start + step)))
    (aeU : U =ᵐ[timeMeasure start (start + step)] fun t => stateInclusion _ k (reference t))
    (mix : Mixing) (poly0 poly1 : Fin 2 → Polynomial ℝ) :
    ∀ t ∈ Icc start (start + step), ‖U t - candidateState receipt.reconstruction parameters k start t‖ ≤
      Real.sqrt (‖U start - candidateState receipt.reconstruction parameters k start start‖ ^ 2 +
        combinedEnergy mix (completionUpper receipt parameters k start poly0 poly1)
          (loadCharge receipt.reconstruction parameters k start external)) +
      kinematicEnergy receipt.reconstruction parameters k start := by
  intro t ht
  exact (cell_integral_comparison _ parameters k start external reference U hf hu weak continuousU aeU mix t ht).trans
    (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl
      (combinedEnergy_mono mix (residualEnergy_le_completion receipt parameters k start poly0 poly1)))) le_rfl)

end
end Navier.Semantics.FreeSurfaceWeightedCandidateComparison
