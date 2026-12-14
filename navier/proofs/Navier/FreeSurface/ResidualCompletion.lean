import Navier.FreeSurface.ResidualFinish
import Navier.FreeSurface.ResidualPhase

/-! The actual public finite completion pipeline, with exact source call order.
The two real phases are assembled before the unchanged final arithmetic helper. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial

namespace Navier.FreeSurface.ResidualCompletion

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

abbrev Context := free_surface.residual.Context
abbrev Auxiliary := free_surface.residual.AuxiliaryQ48
abbrev Completion := free_surface.residual.Completion
abbrev Phase := free_surface.residual.PhaseData
abbrev Mode := Array Std.I32 2#usize
abbrev Native := ResidualFinish.Native
abbrev Slab := free_surface.residual.PolynomialSlab
abbrev Check (α : Type) := Result (core.result.Result α Refusal)

def native (first second : Phase) : Native :=
  Array.make 2#usize [Array.make 2#usize [first.native0, second.native0],
    Array.make 2#usize [first.native1, second.native1]]

def slab (first second : Phase) : Slab := {
  g0 := Array.make 2#usize [first.g0, second.g0]
  g1 := Array.make 2#usize [first.g1, second.g1]
  y0 := Array.make 2#usize [first.y0, second.y0]
  y1 := Array.make 2#usize [first.y1, second.y1]
  ay0 := Array.make 2#usize [first.ay0, second.ay0]
  ay1 := Array.make 2#usize [first.ay1, second.ay1]
  d0 := Array.make 2#usize [first.d0, second.d0]
  d1 := Array.make 2#usize [first.d1, second.d1] }

private def resultBind {α β : Type} (calculation : Check α) (next : α → Check β) : Check β := do
  let reply ← calculation
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | core.ops.control_flow.ControlFlow.Continue value => next value
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      β (core.convert.FromSame Refusal) residual

private theorem resultBind_equation {α β : Type} (calculation : Check α) (next : α → Check β) :
    resultBind calculation next = match calculation with
      | .ok (.Ok value) => next value
      | .ok (.Err error) => ok (.Err error)
      | .fail error => .fail error
      | .div => .div := by
  cases calculation with
  | ok reply => cases reply <;> rfl
  | fail => rfl
  | div => rfl

private theorem resultBind_success {α β : Type} (calculation : Check α) (next : α → Check β) (out : β) :
    resultBind calculation next = ok (.Ok out) ↔
      ∃ value, calculation = ok (.Ok value) ∧ next value = ok (.Ok out) := by
  rw [resultBind_equation]
  cases calculation with
  | ok reply => cases reply <;> simp
  | fail => simp
  | div => simp

private theorem resultBind_refusal {α β : Type} (calculation : Check α) (next : α → Check β) (error : Refusal) :
    resultBind calculation next = ok (.Err error) ↔
      calculation = ok (.Err error) ∨
        ∃ value, calculation = ok (.Ok value) ∧ next value = ok (.Err error) := by
  rw [resultBind_equation]
  cases calculation with
  | ok reply => cases reply <;> simp
  | fail => simp
  | div => simp

private theorem resultBind_total {α β : Type} (calculation : Check α) (next : α → Check β)
    (total : ∃ reply, calculation = ok reply)
    (following : ∀ value, ∃ reply, next value = ok reply) :
    ∃ reply, resultBind calculation next = ok reply := by
  obtain ⟨reply, called⟩ := total
  rw [resultBind_equation, called]
  cases reply with
  | Err error => exact ⟨.Err error, rfl⟩
  | Ok value => exact following value

def SuccessfulCall {α : Type} (calculation : Check α) (following : α → Prop) : Prop :=
  ∃ value, calculation = ok (.Ok value) ∧ following value

def FailedCall {α : Type} (calculation : Check α) (following : α → Prop) (error : Refusal) : Prop :=
  calculation = ok (.Err error) ∨ SuccessfulCall calculation following

private def calculation (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary) : Check Completion :=
  resultBind (free_surface.residual.mode_square mode) fun squared =>
  resultBind (free_surface.residual.Context.new receipt squared) fun context =>
  resultBind (free_surface.residual.Context.curvature context context.chart) fun curvature =>
  resultBind (free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 0#usize) fun first =>
  resultBind (free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 1#usize) fun second =>
  free_surface.residual.finish_completion receipt mode auxiliary context (native first second) (slab first second)

private theorem source_equation (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary) :
    free_surface.residual.check_completion receipt mode auxiliary = calculation receipt mode auxiliary := by
  simp only [calculation, resultBind, free_surface.residual.check_completion,
    free_surface.CellReceipt.impl.reconstruction, bind_tc_ok, native, slab]
  congr 1
  funext raw0
  congr 1
  funext flow0
  cases flow0 with
  | Break residual => rfl
  | Continue squared =>
    dsimp only []
    congr 1
    funext raw1
    congr 1
    funext flow1
    cases flow1 with
    | Break residual => rfl
    | Continue context =>
      dsimp only []
      congr 1
      funext raw2
      congr 1
      funext flow2
      cases flow2 with
      | Break residual => rfl
      | Continue curvature =>
        dsimp only []
        congr 1
        funext raw3
        congr 1
        funext flow3
        cases flow3 with
        | Break residual => rfl
        | Continue first =>
          dsimp only []
          congr 1
          funext raw4
          congr 1
          funext flow4
          cases flow4 <;> rfl

/-- The actual values and calls from a successful public invocation. -/
structure SourceCalls (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion) where
  squared : Std.U64
  context : Context
  curvature : Stored
  first : Phase
  second : Phase
  squared_call : free_surface.residual.mode_square mode = ok (.Ok squared)
  context_call : free_surface.residual.Context.new receipt squared = ok (.Ok context)
  curvature_call : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature)
  first_call : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 0#usize = ok (.Ok first)
  second_call : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 1#usize = ok (.Ok second)
  finish_call : free_surface.residual.finish_completion receipt mode auxiliary context
    (native first second) (slab first second) = ok (.Ok out)

def SuccessPath (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion) : Prop :=
  SuccessfulCall (free_surface.residual.mode_square mode) fun squared =>
  SuccessfulCall (free_surface.residual.Context.new receipt squared) fun context =>
  SuccessfulCall (free_surface.residual.Context.curvature context context.chart) fun curvature =>
  SuccessfulCall (free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 0#usize) fun first =>
  SuccessfulCall (free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 1#usize) fun second =>
  free_surface.residual.finish_completion receipt mode auxiliary context (native first second) (slab first second) = ok (.Ok out)

/-- Each later branch carries the exact successful prefix; zero mode is the first refusal. -/
def FailurePath (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (error : Refusal) : Prop :=
  FailedCall (free_surface.residual.mode_square mode) (fun squared =>
  FailedCall (free_surface.residual.Context.new receipt squared) (fun context =>
  FailedCall (free_surface.residual.Context.curvature context context.chart) (fun curvature =>
  FailedCall (free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 0#usize) (fun first =>
  FailedCall (free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 1#usize) (fun second =>
  free_surface.residual.finish_completion receipt mode auxiliary context (native first second) (slab first second) = ok (.Err error)
    ) error) error) error) error) error

theorem success_path_iff (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion) :
    free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out) ↔
      SuccessPath receipt mode auxiliary out := by
  rw [source_equation]
  simp only [calculation, SuccessPath, SuccessfulCall, resultBind_success]

theorem refusal_path_iff (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (error : Refusal) :
    free_surface.residual.check_completion receipt mode auxiliary = ok (.Err error) ↔
      FailurePath receipt mode auxiliary error := by
  rw [source_equation]
  simp only [calculation, FailurePath, FailedCall, SuccessfulCall, resultBind_refusal]

theorem successful_source_calls (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    Nonempty (SourceCalls receipt mode auxiliary out) := by
  obtain ⟨squared, squared_call, context, context_call, curvature, curvature_call,
    first, first_call, second, second_call, finish_call⟩ :=
    (success_path_iff receipt mode auxiliary out).mp actual
  exact ⟨⟨squared, context, curvature, first, second, squared_call, context_call,
    curvature_call, first_call, second_call, finish_call⟩⟩

/-- The constructor and copied receipt fields are derived from the actual public call. -/
structure SuccessFacts (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion) extends SourceCalls receipt mode auxiliary out where
  mode_value : squared.val = ResidualContext.modeSquare mode
  mode_positive : 0 < squared.val
  mode_bound : squared.val ≤ 2 ^ 63
  context_meaning : ResidualContext.ContextMeaning receipt.reconstruction squared.val context
  finish : ResidualFinish.SuccessFacts receipt mode auxiliary context (native first second) (slab first second) out

theorem check_success (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    Nonempty (SuccessFacts receipt mode auxiliary out) := by
  obtain ⟨calls⟩ := successful_source_calls receipt mode auxiliary out actual
  have mode_facts := ResidualContext.mode_square_success mode calls.squared calls.squared_call
  exact ⟨{
    toSourceCalls := calls
    mode_value := mode_facts.1
    mode_positive := mode_facts.2.1
    mode_bound := mode_facts.2.2
    context_meaning := ResidualContext.context_new_meaning receipt calls.squared calls.context calls.context_call
    finish := ResidualFinish.finish_success receipt mode auxiliary calls.context
      (native calls.first calls.second) (slab calls.first calls.second) out calls.finish_call }⟩

/-- The plain kinematic calculation is an actual final call, not an assumed endpoint meaning. -/
theorem finish_kinematic_call (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (values : Native) (polynomials : Slab) (out : Completion)
    (actual : free_surface.residual.finish_completion receipt mode auxiliary context values polynomials = ok (.Ok out)) :
    free_surface.residual.kinematic context receipt (arrayEntry values ⟨0, by decide⟩)
      (arrayEntry values ⟨1, by decide⟩) = ok (.Ok out.kinematic_square) := by
  obtain ⟨constants, calls, _⟩ := ResidualFinish.constants_exist
  have path := (ResidualFinish.success_path_iff receipt mode auxiliary context values polynomials constants out calls).mp actual
  rcases path with ⟨load, _, energy, _, doubled, _, center, _, centerDen, _, lower, _, defect, _, _,
    defectBase, _, defectScaled, _, defect125, _, defectDen, _, upperCenter, _, upperDefect, _,
    upperNumerator, _, upperDen, _, upper, _, kinematic, kinematic_call, same⟩
  rw [same]
  exact kinematic_call

theorem phase_native_calls (context : Context) (r : free_surface.CellReconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (out : Phase)
    (actual : free_surface.residual.phase_data context r auxiliary curvature phase = ok (.Ok out)) :
    free_surface.residual.Context.endpoint context (ResidualPhase.forceWord r false phase inside)
      (ResidualPhase.etaWord r false phase inside) false = ok (.Ok out.native0) ∧
    free_surface.residual.Context.endpoint context (ResidualPhase.forceWord r true phase inside)
      (ResidualPhase.etaWord r true phase inside) false = ok (.Ok out.native1) := by
  have path := (ResidualPhase.success_path_iff context r auxiliary curvature phase inside out).mp actual
  rcases path with ⟨native0, native0_call, native1, native1_call, difference, _, rate, _, target0, _, target1, _,
    g0, _, gEnd, _, g1, _, y0, _, y1, _, curvature0, _, ay0, _, curvature1, _, ay1, _, d0, _, d1, _, same⟩
  rw [same]
  exact ⟨native0_call, native1_call⟩

structure RationalResult (out : ResidualRational.Stored) : Prop where
  denominator_positive : 0 < ResidualRational.denominatorValue out
  nonnegative : 0 ≤ ResidualRational.value out
  zero_normalized : ResidualRational.value out = 0 → ResidualRational.ZeroNormalized out

private theorem finish_rational_results (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (values : Native) (polynomials : Slab) (out : Completion)
    (facts : ResidualFinish.SuccessFacts receipt mode auxiliary context values polynomials out) :
    RationalResult out.momentum_lower ∧ RationalResult out.momentum_upper ∧ RationalResult out.kinematic_square := by
  refine ⟨⟨facts.lower_denominator_positive, ResidualRational.value_nonnegative _, ?_⟩,
    ⟨facts.upper_denominator_positive, ResidualRational.value_nonnegative _, ?_⟩,
    ⟨facts.kinematic.1, ResidualRational.value_nonnegative _, ?_⟩⟩
  · intro zero
    apply facts.lower_zero
    have center_nonpositive : ResidualFinish.integratedCenter context polynomials ≤ 0 := by
      calc
        _ ≤ max (ResidualFinish.integratedCenter context polynomials) 0 := le_max_left _ _
        _ = 0 := facts.lower_value.symm.trans zero
    have den_positive : (0 : ℚ) < ResidualFinish.centerDenominator context := by
      exact_mod_cast facts.center_denominator_positive
    have numerator_nonpositive : (ResidualFinish.centerInteger polynomials : ℚ) ≤ 0 := by
      have bound := (div_le_iff₀ den_positive).mp center_nonpositive
      simpa only [zero_mul] using bound
    exact_mod_cast numerator_nonpositive
  · intro zero
    exact facts.upper_zero (facts.upper_value.symm.trans zero)
  · intro zero
    apply facts.kinematic.2.2.2
    have denominator_positive : 0 < ResidualKinematic.denominator context := by
      have native_positive := facts.kinematic.2.1
      unfold ResidualKinematic.denominator ResidualKinematic.scale
      positivity
    have denominator_nonzero : (ResidualKinematic.denominator context : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt denominator_positive
    have numerator_zero := (div_eq_zero_iff).mp (facts.kinematic.2.2.1.symm.trans zero)
    have exact_zero := numerator_zero.resolve_right denominator_nonzero
    exact_mod_cast exact_zero

theorem check_rational_results (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (out : Completion)
    (actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)) :
    RationalResult out.momentum_lower ∧ RationalResult out.momentum_upper ∧ RationalResult out.kinematic_square ∧
      ResidualRational.value out.momentum_lower ≤ ResidualRational.value out.momentum_upper := by
  obtain ⟨facts⟩ := check_success receipt mode auxiliary out actual
  have results := finish_rational_results receipt mode auxiliary facts.context
    (native facts.first facts.second) (slab facts.first facts.second) out facts.finish
  exact ⟨results.1, results.2.1, results.2.2, facts.finish.lower_le_upper⟩

/-- The public fixed-storage checker always returns an ordinary checked reply. -/
theorem check_total (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary) :
    ∃ reply, free_surface.residual.check_completion receipt mode auxiliary = ok reply := by
  rw [source_equation]
  unfold calculation
  refine resultBind_total _ _ ?_ ?_
  · obtain ⟨reply, called, _⟩ := spec_imp_exists (ResidualContext.mode_square_spec mode)
    exact ⟨reply, called⟩
  intro squared
  refine resultBind_total _ _ ?_ ?_
  · obtain ⟨reply, called, _⟩ := ResidualContext.context_new_total receipt squared
    exact ⟨reply, called⟩
  intro context
  refine resultBind_total _ _ ?_ ?_
  · obtain ⟨reply, called, _⟩ := spec_imp_exists (ResidualDensity.curvature_spec context context.chart)
    exact ⟨reply, called⟩
  intro curvature
  refine resultBind_total _ _ (ResidualPhase.phase_zero_total context receipt.reconstruction auxiliary curvature) ?_
  intro first
  refine resultBind_total _ _ (ResidualPhase.phase_one_total context receipt.reconstruction auxiliary curvature) ?_
  intro second
  exact ResidualFinish.finish_total receipt mode auxiliary context (native first second) (slab first second)

def CompletionReply (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (reply : core.result.Result Completion Refusal) : Prop :=
  match reply with
  | .Ok out => Nonempty (SuccessFacts receipt mode auxiliary out)
  | .Err error => FailurePath receipt mode auxiliary error

theorem check_spec (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary) :
    free_surface.residual.check_completion receipt mode auxiliary ⦃ reply => CompletionReply receipt mode auxiliary reply ⦄ := by
  obtain ⟨reply, called⟩ := check_total receipt mode auxiliary
  rw [called]
  cases reply with
  | Ok out => exact check_success receipt mode auxiliary out called
  | Err error => exact (refusal_path_iff receipt mode auxiliary error).mp called

theorem zero_mode_refusal (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (zero : ResidualContext.modeSquare mode = 0) :
    free_surface.residual.check_completion receipt mode auxiliary = ok (.Err .ZeroMode) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (ResidualContext.mode_square_spec mode)
  cases reply with
  | Ok squared => exact False.elim (by have value := meaning.1; have positive := meaning.2; omega)
  | Err error =>
    apply (refusal_path_iff receipt mode auxiliary .ZeroMode).mpr
    exact Or.inl (by simpa only [meaning.1] using called)

theorem admission_refusal (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (nonzero : 0 < ResidualContext.modeSquare mode)
    (rejected : ¬ Navier.FreeSurface.Success.ParametersAdmitted receipt.reconstruction.parameters) :
    free_surface.residual.check_completion receipt mode auxiliary = ok (.Err .ParameterAdmission) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (ResidualContext.mode_square_spec mode)
  cases reply with
  | Err error => exact False.elim (by have empty := meaning.2; omega)
  | Ok squared =>
    apply (refusal_path_iff receipt mode auxiliary .ParameterAdmission).mpr
    exact Or.inr ⟨squared, called, Or.inl (ResidualContext.context_new_admission_refusal receipt squared rejected)⟩

theorem first_phase_refusal (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (squared : Std.U64) (context : Context) (curvature : Stored) (error : Refusal)
    (mode_call : free_surface.residual.mode_square mode = ok (.Ok squared))
    (context_call : free_surface.residual.Context.new receipt squared = ok (.Ok context))
    (curvature_call : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (failed : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 0#usize = ok (.Err error)) :
    free_surface.residual.check_completion receipt mode auxiliary = ok (.Err error) := by
  apply (refusal_path_iff receipt mode auxiliary error).mpr
  exact Or.inr ⟨squared, mode_call, Or.inr ⟨context, context_call,
    Or.inr ⟨curvature, curvature_call, Or.inl failed⟩⟩⟩

theorem second_phase_refusal (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (squared : Std.U64) (context : Context) (curvature : Stored) (first : Phase) (error : Refusal)
    (mode_call : free_surface.residual.mode_square mode = ok (.Ok squared))
    (context_call : free_surface.residual.Context.new receipt squared = ok (.Ok context))
    (curvature_call : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (first_call : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 0#usize = ok (.Ok first))
    (failed : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 1#usize = ok (.Err error)) :
    free_surface.residual.check_completion receipt mode auxiliary = ok (.Err error) := by
  apply (refusal_path_iff receipt mode auxiliary error).mpr
  exact Or.inr ⟨squared, mode_call, Or.inr ⟨context, context_call,
    Or.inr ⟨curvature, curvature_call, Or.inr ⟨first, first_call, Or.inl failed⟩⟩⟩⟩

theorem final_refusal (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (squared : Std.U64) (context : Context) (curvature : Stored) (first second : Phase) (error : Refusal)
    (mode_call : free_surface.residual.mode_square mode = ok (.Ok squared))
    (context_call : free_surface.residual.Context.new receipt squared = ok (.Ok context))
    (curvature_call : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (first_call : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 0#usize = ok (.Ok first))
    (second_call : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature 1#usize = ok (.Ok second))
    (failed : free_surface.residual.finish_completion receipt mode auxiliary context (native first second) (slab first second) = ok (.Err error)) :
    free_surface.residual.check_completion receipt mode auxiliary = ok (.Err error) := by
  apply (refusal_path_iff receipt mode auxiliary error).mpr
  exact Or.inr ⟨squared, mode_call, Or.inr ⟨context, context_call,
    Or.inr ⟨curvature, curvature_call, Or.inr ⟨first, first_call, Or.inr ⟨second, second_call, failed⟩⟩⟩⟩⟩

end
end Navier.FreeSurface.ResidualCompletion
