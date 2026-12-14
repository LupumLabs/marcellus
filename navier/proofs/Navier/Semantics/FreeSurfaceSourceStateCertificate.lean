import Navier.Semantics.FreeSurfaceSourceReconstruction
import Navier.Semantics.FreeSurfaceWeakStability

/-! Conditional state-error bounds at the actual source receipt charges. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceStateCertificate

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceCellCertificate
open FreeSurfaceTimeCertificate FreeSurfaceTimeRegularization FreeSurfaceWeakEnergy FreeSurfaceWeakStability
open FreeSurfaceSourceCell FreeSurfaceSourceCharges FreeSurfaceSourceDual FreeSurfaceSourceReconstruction
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem half_q80 (word : ℕ) :
    (1 / 2 : ℝ) * ((word : ℝ) / 2 ^ 80) = (word : ℝ) / 2 ^ 81 := by
  norm_num
  ring

theorem nonnegative_prefix_le_cell (start : ℝ) (f : ℝ → ℝ)
    (integrable : Integrable f (cellMeasure start)) (nonnegative : ∀ t, 0 ≤ f t)
    {t : ℝ} (inside : t ∈ Icc start (start + step)) :
    (∫ x in start..t, f x) ≤ ∫ x, f x ∂cellMeasure start := by
  rw [intervalIntegral.integral_of_le inside.1]
  change IntegrableOn f (Icc start (start + step)) at integrable
  exact setIntegral_mono_set integrable (ae_of_all _ nonnegative)
    (ae_of_all _ (fun _ h => ⟨h.1.le, h.2.trans inside.2⟩))

theorem radius_add_bound {initial jump residual : ℝ}
    (jump_nonnegative : 0 ≤ jump) (residual_nonnegative : 0 ≤ residual) :
    Real.sqrt ((initial + jump) ^ 2 + residual) ≤ Real.sqrt (initial ^ 2 + residual) + jump := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) jump_nonnegative, ?_⟩
  have initial_le : initial ≤ Real.sqrt (initial ^ 2 + residual) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right residual_nonnegative)
  have root := Real.sq_sqrt (add_nonneg (sq_nonneg initial) residual_nonnegative)
  nlinarith [mul_nonneg jump_nonnegative (sub_nonneg.mpr initial_le)]

theorem receipt_exact_load_state
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) :
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    let p := actualPhysicalPoint receipt.reconstruction parameters
    ∀ (reference : ℝ → W p), MemLp reference 2 (cellMeasure start) →
      HasWeakTimeDerivative p start (start + step) reference
        (fun t => -coupledForm p (reference t) +
          momentumInsert p (announcedForceDual receipt.reconstruction parameters start t)) →
      ∃ U : ℝ → X p, ContinuousOn U (Icc start (start + step)) ∧
        (U =ᵐ[cellMeasure start] fun t => stateInclusion p (reference t)) ∧
        (∀ t ∈ Icc start (start + step),
          ‖U t - sourceState receipt.reconstruction parameters start t‖ ≤
            Real.sqrt (‖U start - sourceState receipt.reconstruction parameters start start‖ ^ 2 +
              (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                (receipt.charge.kinematic.val : ℝ) / 2 ^ 64) ∧
        (∀ Q : ℝ → X p, ContinuousOn Q (Icc start (start + step)) →
          (Q =ᵐ[cellMeasure start] fun t => stateInclusion p (reference t)) →
            EqOn Q U (Icc start (start + step))) := by
  dsimp only
  intro reference referenceLp referenceWeak
  let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
  let r := receipt.reconstruction
  let p := actualPhysicalPoint r parameters
  obtain ⟨errorWeak, errorLp, residualLp, kinematicLp, residualCap, kinematicCap⟩ :=
    receipt_reference_error owner bytes receipt invariant admitted meaning start reference 0 referenceLp
      MemLp.zero (by simpa only [Pi.zero_apply, add_zero] using referenceWeak)
  simp only [Pi.zero_apply, add_zero] at errorWeak
  let error := reference - sourceForm r parameters start
  have weak : HasWeakTimeDerivative p start (start + step) error
      (coupledDerivative p error (residualDual r parameters start) (kinematicDiscrepancy r start)) :=
    errorWeak
  have ordered : start < start + step := lt_add_of_pos_right start (by norm_num [step])
  obtain ⟨E, continuousE, aeE, bound, _⟩ := weak_stability p ordered error
    (residualDual r parameters start) (kinematicDiscrepancy r start) errorLp residualLp kinematicLp weak
  let U : ℝ → X p := fun t => E t + sourceState r parameters start t
  have continuousU : ContinuousOn U (Icc start (start + step)) :=
    continuousE.add (sourceState_continuous r parameters start).continuousOn
  have represents : U =ᵐ[cellMeasure start] fun t => stateInclusion p (reference t) := by
    filter_upwards [aeE] with t ht
    change E t + stateInclusion p (sourceForm r parameters start t) = stateInclusion p (reference t)
    rw [ht]
    change stateInclusion p (reference t - sourceForm r parameters start t) +
      stateInclusion p (sourceForm r parameters start t) = stateInclusion p (reference t)
    rw [map_sub]
    abel
  have difference : ∀ t, U t - sourceState r parameters start t = E t := by
    intro t
    dsimp only [U]
    abel
  refine ⟨U, continuousU, represents, ?_, ?_⟩
  · intro t inside
    change ‖U t - sourceState r parameters start t‖ ≤ _
    rw [difference t, difference start]
    have residualPrefix := (nonnegative_prefix_le_cell start _ residualLp.norm.integrable_sq
      (fun _ => sq_nonneg _) inside).trans residualCap
    have kinematicIntegrable := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (((physicalKinematicInsert p).comp_memLp' kinematicLp).norm)
    have kinematicPrefix := (nonnegative_prefix_le_cell start _ kinematicIntegrable
      (fun _ => norm_nonneg _) inside).trans kinematicCap
    have halfPrefix : (1 / 2 : ℝ) * (∫ x in start..t, ‖residualDual r parameters start x‖ ^ 2) ≤
        (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81 := by
      calc
        _ ≤ (1 / 2 : ℝ) * ((receipt.charge.residual_squared.val : ℝ) / 2 ^ 80) :=
          mul_le_mul_of_nonneg_left residualPrefix (by norm_num)
        _ = _ := half_q80 _
    exact (bound start ⟨le_rfl, ordered.le⟩ t inside inside.1).trans
      (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl halfPrefix)) kinematicPrefix)
  · intro Q continuousQ aeQ
    exact continuous_representative_unique p ordered reference Q U continuousQ continuousU aeQ represents

theorem receipt_pre_remap_state
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) :
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    let p := actualPhysicalPoint receipt.reconstruction parameters
    ∀ (reference : ℝ → W p), MemLp reference 2 (cellMeasure start) →
      HasWeakTimeDerivative p start (start + step) reference
        (fun t => -coupledForm p (reference t) +
          momentumInsert p (announcedForceDual receipt.reconstruction parameters start t)) →
      ∃ U : ℝ → X p, ContinuousOn U (Icc start (start + step)) ∧
        (U =ᵐ[cellMeasure start] fun t => stateInclusion p (reference t)) ∧
        (∀ t ∈ Icc start (start + step),
          ‖U t - sourceState receipt.reconstruction parameters start t‖ ≤
            Real.sqrt (‖U start - boundaryX receipt.reconstruction parameters receipt.reconstruction.old_chart‖ ^ 2 +
              (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) +
                ((receipt.charge.kinematic.val : ℝ) + (receipt.charge.jump.val : ℝ)) / 2 ^ 64) ∧
        (∀ Q : ℝ → X p, ContinuousOn Q (Icc start (start + step)) →
          (Q =ᵐ[cellMeasure start] fun t => stateInclusion p (reference t)) →
            EqOn Q U (Icc start (start + step))) := by
  dsimp only
  intro reference referenceLp referenceWeak
  let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
  let r := receipt.reconstruction
  let p := actualPhysicalPoint r parameters
  obtain ⟨U, continuousU, represents, bound, unique⟩ :=
    receipt_exact_load_state owner bytes receipt invariant admitted meaning start reference referenceLp referenceWeak
  refine ⟨U, continuousU, represents, ?_, unique⟩
  intro t inside
  have jumpCap := receipt_boundaryX_jump_bound owner bytes receipt invariant admitted meaning
  have startBound : ‖U start - sourceState r parameters start start‖ ≤
      ‖U start - boundaryX r parameters r.old_chart‖ + (receipt.charge.jump.val : ℝ) / 2 ^ 64 := by
    rw [sourceState_cell_start]
    exact (same_reference_jump_bound p (U start) (boundaryX r parameters r.old_chart)
      (boundaryX r parameters r.chart)).trans (add_le_add le_rfl jumpCap)
  have jumpNonnegative : 0 ≤ (receipt.charge.jump.val : ℝ) / 2 ^ 64 := by positivity
  have residualNonnegative : 0 ≤ (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81 := by positivity
  have squares := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) jumpNonnegative)).2 startBound
  have radius := (Real.sqrt_le_sqrt (add_le_add squares le_rfl)).trans
      (radius_add_bound jumpNonnegative residualNonnegative)
  calc
    _ ≤ _ := bound t inside
    _ ≤ (Real.sqrt (‖U start - boundaryX r parameters r.old_chart‖ ^ 2 +
          (receipt.charge.residual_squared.val : ℝ) / 2 ^ 81) + (receipt.charge.jump.val : ℝ) / 2 ^ 64) +
            (receipt.charge.kinematic.val : ℝ) / 2 ^ 64 := add_le_add radius le_rfl
    _ = _ := by ring

end
end Navier.Semantics.FreeSurfaceSourceStateCertificate
