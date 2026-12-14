import Navier.FreeSurface.ResidualCompletionIntegral
import Navier.FreeSurface.ResidualFinishRegressions

/-! Public call boundaries and explicitly conditional source-prefix controls.
Arbitrary private-helper fixtures do not assert public reachability. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
open Navier.FreeSurface.ResidualCompletion

namespace Navier.FreeSurface.ResidualCompletionRegressions

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def zeroMode : Mode := Array.make 2#usize [0#i32, 0#i32]
def minimumMode : Mode := Array.make 2#usize [(-2147483648)#i32, (-2147483648)#i32]
def mixedMode : Mode := Array.make 2#usize [(-2147483648)#i32, 1#i32]

theorem zero_mode_source (receipt : free_surface.CellReceipt) (auxiliary : Auxiliary) :
    free_surface.residual.check_completion receipt zeroMode auxiliary = ok (.Err .ZeroMode) := by
  apply zero_mode_refusal
  norm_num [ResidualContext.modeSquare_formula, zeroMode, arrayEntry, Array.make]

theorem zero_mode_precedes_invalid_cached_parameters (receipt : free_surface.CellReceipt) (auxiliary : Auxiliary)
    (invalid : ¬ Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters) :
    free_surface.residual.check_completion receipt zeroMode auxiliary = ok (.Err .ZeroMode) ∧
      ∀ squared, free_surface.residual.Context.new receipt squared = ok (.Err .ParameterAdmission) :=
  ⟨zero_mode_source receipt auxiliary, fun squared => ResidualContext.context_new_admission_refusal receipt squared invalid⟩

theorem minimum_mode_square : ResidualContext.modeSquare minimumMode = 2 ^ 63 := by
  norm_num [ResidualContext.modeSquare_formula, minimumMode, arrayEntry, Array.make]

theorem mixed_mode_square : ResidualContext.modeSquare mixedMode = 2 ^ 62 + 1 := by
  norm_num [ResidualContext.modeSquare_formula, mixedMode, arrayEntry, Array.make]

/-- Eligibility of both MIN coordinates is an actual mode_square success, before admission. -/
theorem minimum_mode_source : ∃ squared,
    free_surface.residual.mode_square minimumMode = ok (.Ok squared) ∧ squared.val = 2 ^ 63 := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (ResidualContext.mode_square_spec minimumMode)
  cases reply with
  | Ok squared => exact ⟨squared, called, meaning.1.trans minimum_mode_square⟩
  | Err error => exact False.elim (by have empty := meaning.2; rw [minimum_mode_square] at empty; norm_num at empty)

theorem every_nonzero_signed_mode_is_eligible (mode : Mode) (nonzero : 0 < ResidualContext.modeSquare mode) :
    ∃ squared, free_surface.residual.mode_square mode = ok (.Ok squared) ∧
      squared.val = ResidualContext.modeSquare mode ∧ 0 < squared.val ∧ squared.val ≤ 2 ^ 63 := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (ResidualContext.mode_square_spec mode)
  cases reply with
  | Ok squared => exact ⟨squared, called, ResidualContext.mode_square_success mode squared called⟩
  | Err error => exact False.elim (by have empty := meaning.2; omega)

theorem signed_frequency_coordinates (mode : Mode) (positive : 0 < ResidualContext.modeSquare mode) (i : Fin 2) :
    (ResidualContext.modeFrequency mode positive).wavevector i = (arrayEntry mode i).val := rfl

theorem public_outer_totality (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary) :
    ∃ reply, free_surface.residual.check_completion receipt mode auxiliary = ok reply :=
  check_total receipt mode auxiliary

theorem both_phases_and_original_inputs (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    Nonempty (SourceCalls receipt mode auxiliary out) ∧ out.receipt = receipt ∧ out.mode = mode ∧ out.auxiliary = auxiliary := by
  obtain ⟨facts⟩ := check_success receipt mode auxiliary out actual
  exact ⟨⟨facts.toSourceCalls⟩, facts.finish.receipt_exact, facts.finish.mode_exact, facts.finish.auxiliary_exact⟩

theorem successful_negative_center (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    ∃ facts : SuccessFacts receipt mode auxiliary out,
      ResidualFinish.integratedCenter facts.context (slab facts.first facts.second) < 0 →
        ResidualRational.value out.momentum_lower = 0 ∧
        ResidualRational.value out.momentum_upper =
          ResidualFinish.integratedCenter facts.context (slab facts.first facts.second) +
            ResidualFinish.correction facts.context (slab facts.first facts.second) ∧
        0 ≤ ResidualRational.value out.momentum_upper := by
  obtain ⟨facts⟩ := check_success receipt mode auxiliary out actual
  refine ⟨facts, fun negative => ⟨?_, facts.finish.upper_value, ResidualRational.value_nonnegative _⟩⟩
  rw [facts.finish.lower_value, ResidualFinish.lowerValue, max_eq_right (le_of_lt negative)]

theorem successful_zero_canonicalization (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    (ResidualRational.value out.momentum_lower = 0 → ResidualRational.ZeroNormalized out.momentum_lower) ∧
    (ResidualRational.value out.momentum_upper = 0 → ResidualRational.ZeroNormalized out.momentum_upper) ∧
    (ResidualRational.value out.kinematic_square = 0 → ResidualRational.ZeroNormalized out.kinematic_square) := by
  have facts := check_rational_results receipt mode auxiliary out actual
  exact ⟨facts.1.zero_normalized, facts.2.1.zero_normalized, facts.2.2.1.zero_normalized⟩

/-- This source helper fixture has no public Context.new or phase reachability claim. -/
theorem raw_negative_center_control (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (eta : ResidualKinematic.etaStart receipt = ResidualKinematic.etaEnd receipt) :
    ∃ one x out, natValue one = 1 ∧ signedValue x = 1 ∧
      free_surface.residual.finish_completion receipt mode auxiliary (ResidualFinishRegressions.unitContext one)
        ResidualFinishRegressions.zeroNative (ResidualFinishRegressions.negativeSlab x) = ok (.Ok out) ∧
      ResidualFinish.integratedCenter (ResidualFinishRegressions.unitContext one) (ResidualFinishRegressions.negativeSlab x) =
        -(1 / (16 * (ResidualFinish.scale : ℚ))) ∧
      ResidualRational.ZeroNormalized out.momentum_lower ∧
      ResidualRational.value out.momentum_upper = (125 / 1888 : ℚ) - 1 / (16 * (ResidualFinish.scale : ℚ)) ∧
      0 < ResidualRational.value out.momentum_upper :=
  ResidualFinishRegressions.negative_center_source receipt mode auxiliary eta

/-- Conditional phase-order control, retaining the later hypothetical refusal separately. -/
theorem conditional_first_phase_precedes_second
    (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (squared : Std.U64) (context : Context) (curvature : Stored) (first_error second_error : Refusal)
    (mode_call : free_surface.residual.mode_square mode = ok (.Ok squared))
    (context_call : free_surface.residual.Context.new receipt squared = ok (.Ok context))
    (curvature_call : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (first_failed : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 0#usize = ok (.Err first_error))
    (second_failed : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 1#usize = ok (.Err second_error)) :
    free_surface.residual.check_completion receipt mode auxiliary = ok (.Err first_error) ∧
      free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 1#usize = ok (.Err second_error) :=
  ⟨first_phase_refusal receipt mode auxiliary squared context curvature first_error
    mode_call context_call curvature_call first_failed, second_failed⟩

/-- These are actual public prefixes; the control does not assert that arbitrary helper data is reachable. -/
theorem conditional_earlier_momentum_refusal_before_cancellation
    (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (squared : Std.U64) (context : Context) (curvature : Stored) (first second : Phase)
    (mode_call : free_surface.residual.mode_square mode = ok (.Ok squared))
    (context_call : free_surface.residual.Context.new receipt squared = ok (.Ok context))
    (curvature_call : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (first_call : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 0#usize = ok (.Ok first))
    (second_call : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 1#usize = ok (.Ok second))
    (load : free_surface.residual.time_pair (slab first second).g0 (slab first second).g1
      (slab first second).y0 (slab first second).y1 = ok (.Ok ResidualPolynomialRegressions.highSigned))
    (energy : free_surface.residual.time_pair (slab first second).ay0 (slab first second).ay1
      (slab first second).y0 (slab first second).y1 = ok (.Ok ResidualPolynomialRegressions.highSigned)) :
    free_surface.residual.check_completion receipt mode auxiliary = ok (.Err (.ArithmeticCapacity .Momentum)) ∧
      (signedValue ResidualPolynomialRegressions.highSigned * 2 - signedValue ResidualPolynomialRegressions.highSigned).natAbs < capacity := by
  exact ⟨final_refusal receipt mode auxiliary squared context curvature first second _
    mode_call context_call curvature_call first_call second_call
      (ResidualFinishRegressions.doubled_refusal_preserved receipt mode auxiliary context
        (native first second) (slab first second) load energy),
    ResidualFinishRegressions.overflow_before_cancellation_source.2⟩

theorem physical_time_once (a0 a1 b0 b1 : ResidualMoment.PhaseArray) (dA dB : Denominator) :
    Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime.pairIntegral
      (ResidualMomentIntegral.phaseL2 a0 dA) (ResidualMomentIntegral.phaseL2 a1 dA)
      (ResidualMomentIntegral.phaseL2 b0 dB) (ResidualMomentIntegral.phaseL2 b1 dB) =
        (((1 / 32 : ℚ) * ResidualMomentIntegral.normalizedTime a0 a1 b0 b1 dA dB : ℚ) : ℝ) :=
  ResidualCompletionIntegral.pair_integral_normalized a0 a1 b0 b1 dA dB

theorem public_kinematic_unscaled (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion) (start : ℝ)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    (∫ t in start..start + Navier.Semantics.FreeSurfaceCellCertificate.step,
      ‖Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start t‖ ^ 2) =
        (ResidualRational.value out.kinematic_square : ℝ) :=
  ResidualCompletionIntegral.source_kinematic_integral_success receipt mode auxiliary out start actual

end
end Navier.FreeSurface.ResidualCompletionRegressions
