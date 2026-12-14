import Navier.FreeSurface.ResidualMomentIntegral
import Navier.FreeSurface.ResidualRational
import Navier.FreeSurface.ResidualContext
import Navier.FreeSurface.ResidualKinematic

/-! Raw checked completion arithmetic. Physical context admission is a separate obligation. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial
open Navier.FreeSurface.ResidualMoment

namespace Navier.FreeSurface.ResidualFinish

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

abbrev Context := free_surface.residual.Context
abbrev Slab := free_surface.residual.PolynomialSlab
abbrev Completion := free_surface.residual.Completion
abbrev Auxiliary := free_surface.residual.AuxiliaryQ48
abbrev Mode := Array Std.I32 2#usize
abbrev Native := Array (Array Signed 2#usize) 2#usize
abbrev Check (α : Type) := Result (core.result.Result α Refusal)

def scale : Nat := 2 ^ 48

def centerInteger (slab : Slab) : Int :=
  2 * timeNumerator slab.g0 slab.g1 slab.y0 slab.y1 -
    timeNumerator slab.ay0 slab.ay1 slab.y0 slab.y1

def defectInteger (slab : Slab) : Int := timeNumerator slab.d0 slab.d1 slab.d0 slab.d1

def centerDenominator (context : Context) : Nat :=
  natValue context.density_denominator * scale * momentLcm * 192

def defectDenominator (context : Context) : Nat :=
  natValue context.density_denominator * natValue context.density_denominator * momentLcm * 192 *
    natValue context.alpha_numerator * 118

def defectNumerator (context : Context) (slab : Slab) : Int :=
  defectInteger slab * (natValue context.alpha_denominator : Int) * 125

def integratedCenter (context : Context) (slab : Slab) : ℚ :=
  (centerInteger slab : ℚ) / centerDenominator context

def correction (context : Context) (slab : Slab) : ℚ :=
  (defectNumerator context slab : ℚ) / defectDenominator context

def lowerValue (context : Context) (slab : Slab) : ℚ := max (integratedCenter context slab) 0

def upperValue (context : Context) (slab : Slab) : ℚ :=
  integratedCenter context slab + correction context slab

def clipped (center : Signed) : Signed :=
  if center.negative then free_surface.residual.arithmetic.Signed.ZERO else center

theorem clipped_sign (center : Signed) : (clipped center).negative = false := by
  cases negative : center.negative <;> simp only [clipped, negative, Bool.false_eq_true,
    ↓reduceIte, free_surface.residual.arithmetic.Signed.ZERO]

theorem clipped_value (center : Signed) : signedValue (clipped center) = max (signedValue center) 0 := by
  cases negative : center.negative
  · simp only [clipped, negative, Bool.false_eq_true, ↓reduceIte]
    have nonnegative : 0 ≤ signedValue center := by
      simp only [signedValue, negative, Bool.false_eq_true, ↓reduceIte]
      exact Int.natCast_nonneg _
    exact (max_eq_left nonnegative).symm
  · simp only [clipped, negative, ↓reduceIte, signed_zero_value]
    have nonpositive : signedValue center ≤ 0 := by
      simp only [signedValue, negative, ↓reduceIte]
      omega
    exact (max_eq_right nonpositive).symm

theorem correction_nonnegative (context : Context) (slab : Slab)
    (defect_nonnegative : 0 ≤ defectInteger slab) : 0 ≤ correction context slab := by
  unfold correction defectNumerator
  apply div_nonneg
  · exact_mod_cast mul_nonneg (mul_nonneg defect_nonnegative (Int.natCast_nonneg _)) (by decide : (0 : Int) ≤ 125)
  · exact Nat.cast_nonneg _

theorem lower_le_upper_of_nonnegative (context : Context) (slab : Slab)
    (defect_nonnegative : 0 ≤ defectInteger slab) (upper_nonnegative : 0 ≤ upperValue context slab) :
    lowerValue context slab ≤ upperValue context slab := by
  have extra := correction_nonnegative context slab defect_nonnegative
  unfold lowerValue upperValue at *
  by_cases center_nonnegative : 0 ≤ integratedCenter context slab
  · rw [max_eq_left center_nonnegative]
    linarith
  · rw [max_eq_right (le_of_not_ge center_nonnegative)]
    exact upper_nonnegative

theorem cross_ratio (center defect : Int) (centerDen defectDen : Nat)
    (center_positive : 0 < centerDen) (defect_positive : 0 < defectDen) :
    (((center * (defectDen : Int) + defect * (centerDen : Int) : Int) : ℚ) /
        (centerDen * defectDen : Nat)) = (center : ℚ) / centerDen + (defect : ℚ) / defectDen := by
  have left_ne : (centerDen : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt center_positive
  have right_ne : (defectDen : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt defect_positive
  push_cast
  field_simp

theorem auxiliary_clone (auxiliary : Auxiliary) :
    free_surface.residual.AuxiliaryQ48.Insts.CoreCloneClone.clone auxiliary = ok auxiliary := by
  have clone_array {T : Type} {N : Std.Usize} (inst : core.clone.Clone T)
      (each : ∀ x, inst.clone x = ok x) (input : Array T N) :
      core.array.CloneArray.clone inst input = ok input := by
    obtain ⟨out, called, same⟩ := spec_imp_exists
      (core.array.CloneArray.clone_spec inst input (by intro x _; exact each x))
    rw [← same] at called
    exact called
  have words (input : Array Std.I64 8#usize) :
      core.array.CloneArray.clone core.clone.CloneI64 input = ok input :=
    clone_array _ (fun _ => rfl) input
  have phases (input : Array (Array Std.I64 8#usize) 2#usize) :
      core.array.CloneArray.clone (core.clone.CloneArray 8#usize core.clone.CloneI64) input = ok input :=
    clone_array _ words input
  have copied := clone_array (core.clone.CloneArray 2#usize
    (core.clone.CloneArray 8#usize core.clone.CloneI64)) phases auxiliary.coefficients
  simp only [free_surface.residual.AuxiliaryQ48.Insts.CoreCloneClone.clone, copied, bind_tc_ok]

theorem receipt_accessor (out : Completion) :
    free_surface.residual.Completion.impl.receipt out = ok out.receipt := rfl

theorem mode_accessor (out : Completion) :
    free_surface.residual.Completion.impl.mode out = ok out.mode := rfl

theorem auxiliary_accessor (out : Completion) :
    free_surface.residual.Completion.impl.auxiliary out = ok out.auxiliary := rfl

theorem lower_accessor (out : Completion) :
    free_surface.residual.Completion.impl.momentum_lower out = ok out.momentum_lower := rfl

theorem upper_accessor (out : Completion) :
    free_surface.residual.Completion.impl.momentum_upper out = ok out.momentum_upper := rfl

theorem kinematic_accessor (out : Completion) :
    free_surface.residual.Completion.impl.kinematic_square out = ok out.kinematic_square := rfl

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

private theorem resultBind_total {α β : Type} (calculation : Check α) (next : α → Check β)
    (total : ∃ reply, calculation = ok reply)
    (following : ∀ value, ∃ reply, next value = ok reply) :
    ∃ reply, resultBind calculation next = ok reply := by
  obtain ⟨reply, called⟩ := total
  rw [resultBind_equation, called]
  cases reply with
  | Err error => exact ⟨.Err error, rfl⟩
  | Ok value => exact following value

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

private theorem return_refusal {α : Type} (value : α) (error : Refusal) :
    (ok (.Ok value) : Check α) = ok (.Err error) ↔ False := by
  simp

private theorem total_of_spec {α : Type} (calculation : Result α) (post : α → Prop)
    (total : calculation ⦃ reply => post reply ⦄) : ∃ reply, calculation = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists total
  exact ⟨reply, called⟩

def checkedSigned (calculation : Result (core.result.Result Signed Unit)) (stage : Stage) : Check Signed := do
  let reply ← calculation
  free_surface.residual.checked reply stage

def SignedCheckReply (stage : Stage) (wanted : Int) (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Canonical out ∧ signedValue out = wanted
  | .Err error => error = .ArithmeticCapacity stage ∧ capacity ≤ wanted.natAbs

theorem checked_signed_spec (calculation : Result (core.result.Result Signed Unit)) (stage : Stage)
    (wanted : Int) (total : calculation ⦃ reply => SignedReply reply wanted ⦄) :
    checkedSigned calculation stage ⦃ reply => SignedCheckReply stage wanted reply ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Ok out =>
    change Canonical out ∧ signedValue out = wanted at meaning
    simpa only [checkedSigned, called, bind_tc_ok, free_surface.residual.checked,
      SignedCheckReply, spec_ok] using meaning
  | Err error =>
    simp only [checkedSigned, called, bind_tc_ok, free_surface.residual.checked,
      SignedCheckReply, spec_ok]
    exact ⟨True.intro, meaning⟩

structure Constants where
  q48 : Natural
  moment : Natural
  time : Natural
  coercivity : Natural

def ConstantCalls (constants : Constants) : Prop :=
  free_surface.residual.arithmetic.natural 281474976710656#u64 = ok constants.q48 ∧
  free_surface.residual.arithmetic.natural free_surface.residual.MOMENT_LCM = ok constants.moment ∧
  free_surface.residual.arithmetic.natural 192#u64 = ok constants.time ∧
  free_surface.residual.arithmetic.natural 118#u64 = ok constants.coercivity

def ConstantValues (constants : Constants) : Prop :=
  natValue constants.q48 = scale ∧ natValue constants.moment = momentLcm ∧
    natValue constants.time = 192 ∧ natValue constants.coercivity = 118

theorem constants_exist : ∃ constants, ConstantCalls constants ∧ ConstantValues constants := by
  obtain ⟨q, cq, vq⟩ := spec_imp_exists (natural_spec 281474976710656#u64)
  obtain ⟨m, cm, vm⟩ := spec_imp_exists (natural_spec free_surface.residual.MOMENT_LCM)
  obtain ⟨t, ct, vt⟩ := spec_imp_exists (natural_spec 192#u64)
  obtain ⟨a, ca, va⟩ := spec_imp_exists (natural_spec 118#u64)
  refine ⟨⟨q, m, t, a⟩, ⟨cq, cm, ct, ca⟩, ?_⟩
  change natValue q = scale ∧ natValue m = momentLcm ∧ natValue t = 192 ∧ natValue a = 118
  norm_num [scale, momentLcm, free_surface.residual.MOMENT_LCM] at vq vm vt va ⊢
  exact ⟨vq, vm, vt, va⟩


private theorem pure_if_bind {α β : Type} (flag : Bool) (first second : α) (next : α → Result β) :
    (do
      let value ← if flag then ok first else ok second
      next value) =
      next (if flag then first else second) := by
  cases flag <;> rfl

private theorem guard_success {α : Type} (flag : Bool) (next : Check α) (out : α) :
    (if flag then ok (.Err (.ArithmeticInvariant .Momentum)) else next) = ok (.Ok out) ↔
      flag = false ∧ next = ok (.Ok out) := by
  cases flag <;> simp

private theorem guard_refusal {α : Type} (flag : Bool) (next : Check α) (error : Refusal) :
    (if flag then ok (.Err (.ArithmeticInvariant .Momentum)) else next) = ok (.Err error) ↔
      (if flag then error = .ArithmeticInvariant .Momentum else next = ok (.Err error)) := by
  cases flag <;> simp [eq_comm]

/-- One successful primitive call followed by the stated continuation. -/
def SuccessfulCall {α : Type} (calculation : Check α) (following : α → Prop) : Prop :=
  ∃ value, calculation = ok (.Ok value) ∧ following value

/-- The first ordinary refusal, or a successful call and a later ordinary refusal. -/
def FailedCall {α : Type} (calculation : Check α) (following : α → Prop) (error : Refusal) : Prop :=
  calculation = ok (.Err error) ∨ SuccessfulCall calculation following

private def finishCalculation (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants) : Check Completion :=
  resultBind (free_surface.residual.time_pair slab.g0 slab.g1 slab.y0 slab.y1) fun load =>
  resultBind (free_surface.residual.time_pair slab.ay0 slab.ay1 slab.y0 slab.y1) fun energy =>
  resultBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word load 2#u64) .Momentum) fun doubled =>
  resultBind (checkedSigned (free_surface.residual.arithmetic.Signed.subtract doubled energy) .Momentum) fun center =>
  resultBind (free_surface.residual.product4 context.density_denominator constants.q48 constants.moment constants.time .Momentum) fun centerDen =>
  resultBind (free_surface.residual.NonnegativeRational.new (clipped center) centerDen .Momentum) fun lower =>
  resultBind (free_surface.residual.time_pair slab.d0 slab.d1 slab.d0 slab.d1) fun defect =>
  if defect.negative then ok (.Err (.ArithmeticInvariant .Momentum)) else
  resultBind (free_surface.residual.product4 context.density_denominator context.density_denominator constants.moment constants.time .Momentum) fun defectBase =>
  resultBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale defect context.alpha_denominator) .Momentum) fun defectScaled =>
  resultBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word defectScaled 125#u64) .Momentum) fun defect125 =>
  resultBind (free_surface.residual.product3 defectBase context.alpha_numerator constants.coercivity .Momentum) fun defectDen =>
  resultBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale center defectDen) .Momentum) fun upperCenter =>
  resultBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale defect125 centerDen) .Momentum) fun upperDefect =>
  resultBind (checkedSigned (free_surface.residual.arithmetic.Signed.add upperCenter upperDefect) .Momentum) fun upperNumerator =>
  resultBind (free_surface.residual.product2 centerDen defectDen .Momentum) fun upperDen =>
  resultBind (free_surface.residual.NonnegativeRational.new upperNumerator upperDen .Momentum) fun upper =>
  resultBind (free_surface.residual.kinematic context receipt (arrayEntry native ⟨0, by decide⟩) (arrayEntry native ⟨1, by decide⟩)) fun kinematic =>
  ok (.Ok {
    receipt := receipt
    mode := mode
    auxiliary := auxiliary
    momentum_lower := lower
    momentum_upper := upper
    kinematic_square := kinematic })

/-- All successful source calls, in their actual checked order, and exact final stored fields. -/
def SuccessPath (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants) (out : Completion) : Prop :=
  SuccessfulCall (free_surface.residual.time_pair slab.g0 slab.g1 slab.y0 slab.y1) fun load =>
  SuccessfulCall (free_surface.residual.time_pair slab.ay0 slab.ay1 slab.y0 slab.y1) fun energy =>
  SuccessfulCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word load 2#u64) .Momentum) fun doubled =>
  SuccessfulCall (checkedSigned (free_surface.residual.arithmetic.Signed.subtract doubled energy) .Momentum) fun center =>
  SuccessfulCall (free_surface.residual.product4 context.density_denominator constants.q48 constants.moment constants.time .Momentum) fun centerDen =>
  SuccessfulCall (free_surface.residual.NonnegativeRational.new (clipped center) centerDen .Momentum) fun lower =>
  SuccessfulCall (free_surface.residual.time_pair slab.d0 slab.d1 slab.d0 slab.d1) fun defect =>
  defect.negative = false ∧
  SuccessfulCall (free_surface.residual.product4 context.density_denominator context.density_denominator constants.moment constants.time .Momentum) fun defectBase =>
  SuccessfulCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale defect context.alpha_denominator) .Momentum) fun defectScaled =>
  SuccessfulCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word defectScaled 125#u64) .Momentum) fun defect125 =>
  SuccessfulCall (free_surface.residual.product3 defectBase context.alpha_numerator constants.coercivity .Momentum) fun defectDen =>
  SuccessfulCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale center defectDen) .Momentum) fun upperCenter =>
  SuccessfulCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale defect125 centerDen) .Momentum) fun upperDefect =>
  SuccessfulCall (checkedSigned (free_surface.residual.arithmetic.Signed.add upperCenter upperDefect) .Momentum) fun upperNumerator =>
  SuccessfulCall (free_surface.residual.product2 centerDen defectDen .Momentum) fun upperDen =>
  SuccessfulCall (free_surface.residual.NonnegativeRational.new upperNumerator upperDen .Momentum) fun upper =>
  SuccessfulCall (free_surface.residual.kinematic context receipt (arrayEntry native ⟨0, by decide⟩) (arrayEntry native ⟨1, by decide⟩)) fun kinematic =>
  out = {
    receipt := receipt
    mode := mode
    auxiliary := auxiliary
    momentum_lower := lower
    momentum_upper := upper
    kinematic_square := kinematic }

/-- An exact successful prefix ending at the first ordinary source refusal or raw defect guard. -/
def FailurePath (receipt : free_surface.CellReceipt) (_mode : Mode) (_auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants) (error : Refusal) : Prop :=
  FailedCall (free_surface.residual.time_pair slab.g0 slab.g1 slab.y0 slab.y1) (fun load =>
  FailedCall (free_surface.residual.time_pair slab.ay0 slab.ay1 slab.y0 slab.y1) (fun energy =>
  FailedCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word load 2#u64) .Momentum) (fun doubled =>
  FailedCall (checkedSigned (free_surface.residual.arithmetic.Signed.subtract doubled energy) .Momentum) (fun center =>
  FailedCall (free_surface.residual.product4 context.density_denominator constants.q48 constants.moment constants.time .Momentum) (fun centerDen =>
  FailedCall (free_surface.residual.NonnegativeRational.new (clipped center) centerDen .Momentum) (fun lower =>
  FailedCall (free_surface.residual.time_pair slab.d0 slab.d1 slab.d0 slab.d1) (fun defect =>
  if defect.negative then error = .ArithmeticInvariant .Momentum else
  FailedCall (free_surface.residual.product4 context.density_denominator context.density_denominator constants.moment constants.time .Momentum) (fun defectBase =>
  FailedCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale defect context.alpha_denominator) .Momentum) (fun defectScaled =>
  FailedCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word defectScaled 125#u64) .Momentum) (fun defect125 =>
  FailedCall (free_surface.residual.product3 defectBase context.alpha_numerator constants.coercivity .Momentum) (fun defectDen =>
  FailedCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale center defectDen) .Momentum) (fun upperCenter =>
  FailedCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale defect125 centerDen) .Momentum) (fun upperDefect =>
  FailedCall (checkedSigned (free_surface.residual.arithmetic.Signed.add upperCenter upperDefect) .Momentum) (fun upperNumerator =>
  FailedCall (free_surface.residual.product2 centerDen defectDen .Momentum) (fun upperDen =>
  FailedCall (free_surface.residual.NonnegativeRational.new upperNumerator upperDen .Momentum) (fun upper =>
  FailedCall (free_surface.residual.kinematic context receipt (arrayEntry native ⟨0, by decide⟩) (arrayEntry native ⟨1, by decide⟩)) (fun kinematic =>
  False) error) error) error) error) error) error) error) error) error) error) error) error) error) error) error) error) error

private theorem source_equation (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants)
    (calls : ConstantCalls constants) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab =
      finishCalculation receipt mode auxiliary context native slab constants := by
  obtain ⟨q_call, moment_call, time_call, coercivity_call⟩ := calls
  have q48_call : free_surface.residual.Q48 = ok 281474976710656#u64 :=
    ResidualKinematic.q48_equation
  have first_read : Array.index_usize native 0#usize = ok (arrayEntry native ⟨0, by decide⟩) :=
    array_read native 0#usize (by decide)
  have second_read : Array.index_usize native 1#usize = ok (arrayEntry native ⟨1, by decide⟩) :=
    array_read native 1#usize (by decide)
  simp only [free_surface.residual.finish_completion, finishCalculation, resultBind, checkedSigned,
    q48_call, q_call, moment_call, time_call, coercivity_call, is_negative_spec,
    Navier.SourceProofs.Arithmetic.clone_spec, auxiliary_clone, first_read, second_read,
    clipped, bind_assoc_eq, bind_tc_ok, pure_if_bind]
  congr 1
  funext raw0
  congr 1
  funext flow1
  cases flow1 with
  | Break residual => rfl
  | Continue load =>
    dsimp only []
    congr 1
    funext raw2
    congr 1
    funext flow3
    cases flow3 with
    | Break residual => rfl
    | Continue energy =>
      dsimp only []
      congr 1
      funext raw4
      congr 1
      funext raw5
      congr 1
      funext flow6
      cases flow6 with
      | Break residual => rfl
      | Continue doubled =>
        dsimp only []
        congr 1
        funext raw7
        congr 1
        funext raw8
        congr 1
        funext flow9
        cases flow9 with
        | Break residual => rfl
        | Continue center =>
          dsimp only []
          congr 1
          funext raw10
          congr 1
          funext flow11
          cases flow11 with
          | Break residual => rfl
          | Continue centerDen =>
            dsimp only []
            congr 1
            funext raw12
            congr 1
            funext flow13
            cases flow13 with
            | Break residual => rfl
            | Continue lower =>
              dsimp only []
              congr 1
              funext raw14
              congr 1
              funext flow15
              cases flow15 with
              | Break residual => rfl
              | Continue defect =>
                dsimp only []
                cases negative : defect.negative with
                | true => simp only [↓reduceIte]
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  congr 1
                  funext raw16
                  congr 1
                  funext flow17
                  cases flow17 with
                  | Break residual => rfl
                  | Continue defectBase =>
                    dsimp only []
                    congr 1
                    funext raw18
                    congr 1
                    funext raw19
                    congr 1
                    funext flow20
                    cases flow20 with
                    | Break residual => rfl
                    | Continue defectScaled =>
                      dsimp only []
                      congr 1
                      funext raw21
                      congr 1
                      funext raw22
                      congr 1
                      funext flow23
                      cases flow23 with
                      | Break residual => rfl
                      | Continue defect125 =>
                        dsimp only []
                        congr 1
                        funext raw24
                        congr 1
                        funext flow25
                        cases flow25 with
                        | Break residual => rfl
                        | Continue defectDen =>
                          dsimp only []
                          congr 1
                          funext raw26
                          congr 1
                          funext raw27
                          congr 1
                          funext flow28
                          cases flow28 with
                          | Break residual => rfl
                          | Continue upperCenter =>
                            dsimp only []
                            congr 1
                            funext raw29
                            congr 1
                            funext raw30
                            congr 1
                            funext flow31
                            cases flow31 with
                            | Break residual => rfl
                            | Continue upperDefect =>
                              dsimp only []
                              congr 1
                              funext raw32
                              congr 1
                              funext raw33
                              congr 1
                              funext flow34
                              cases flow34 with
                              | Break residual => rfl
                              | Continue upperNumerator =>
                                dsimp only []
                                congr 1
                                funext raw35
                                congr 1
                                funext flow36
                                cases flow36 with
                                | Break residual => rfl
                                | Continue upperDen =>
                                  dsimp only []
                                  congr 1
                                  funext raw37
                                  congr 1
                                  funext flow38
                                  cases flow38 with
                                  | Break residual => rfl
                                  | Continue upper =>
                                    dsimp only []
                                    congr 1
                                    funext raw39
                                    congr 1
                                    funext flow40
                                    cases flow40 with
                                    | Break residual => rfl
                                    | Continue kinematic =>
                                      dsimp only []

private theorem calculation_success (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants) (out : Completion) :
    finishCalculation receipt mode auxiliary context native slab constants = ok (.Ok out) ↔
      SuccessPath receipt mode auxiliary context native slab constants out := by
  simp only [finishCalculation, SuccessPath, SuccessfulCall, resultBind_success, guard_success]
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, eq_comm]

private theorem calculation_refusal (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants) (error : Refusal) :
    finishCalculation receipt mode auxiliary context native slab constants = ok (.Err error) ↔
      FailurePath receipt mode auxiliary context native slab constants error := by
  simp only [finishCalculation, FailurePath, FailedCall, SuccessfulCall,
    resultBind_refusal, guard_refusal, return_refusal, exists_false, and_false, or_false]

theorem success_path_iff (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants) (out : Completion)
    (calls : ConstantCalls constants) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Ok out) ↔
      SuccessPath receipt mode auxiliary context native slab constants out := by
  rw [source_equation receipt mode auxiliary context native slab constants calls]
  exact calculation_success receipt mode auxiliary context native slab constants out

theorem refusal_path_iff (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants) (error : Refusal)
    (calls : ConstantCalls constants) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Err error) ↔
      FailurePath receipt mode auxiliary context native slab constants error := by
  rw [source_equation receipt mode auxiliary context native slab constants calls]
  exact calculation_refusal receipt mode auxiliary context native slab constants error

private theorem calculation_total (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants) :
    ∃ reply, finishCalculation receipt mode auxiliary context native slab constants = ok reply := by
  unfold finishCalculation
  refine resultBind_total _ _ (total_of_spec _ _ (time_pair_spec slab.g0 slab.g1 slab.y0 slab.y1)) ?_
  intro load
  refine resultBind_total _ _ (total_of_spec _ _ (time_pair_spec slab.ay0 slab.ay1 slab.y0 slab.y1)) ?_
  intro energy
  refine resultBind_total _ _ (total_of_spec _ _
    (checked_signed_spec _ _ _ (signed_scale_word_spec load 2#u64))) ?_
  intro doubled
  refine resultBind_total _ _ (total_of_spec _ _
    (checked_signed_spec _ _ _ (signed_subtract_spec doubled energy))) ?_
  intro center
  refine resultBind_total _ _ (total_of_spec _ _ (ResidualContext.product4_spec
    context.density_denominator constants.q48 constants.moment constants.time .Momentum)) ?_
  intro centerDen
  refine resultBind_total _ _ (total_of_spec _ _
    (ResidualRational.new_spec (clipped center) centerDen .Momentum)) ?_
  intro lower
  refine resultBind_total _ _ (total_of_spec _ _ (time_pair_spec slab.d0 slab.d1 slab.d0 slab.d1)) ?_
  intro defect
  cases negative : defect.negative with
  | true => exact ⟨.Err (.ArithmeticInvariant .Momentum), by simp only [↓reduceIte]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine resultBind_total _ _ (total_of_spec _ _ (ResidualContext.product4_spec
      context.density_denominator context.density_denominator constants.moment constants.time .Momentum)) ?_
    intro defectBase
    refine resultBind_total _ _ (total_of_spec _ _
      (checked_signed_spec _ _ _ (signed_scale_spec defect context.alpha_denominator))) ?_
    intro defectScaled
    refine resultBind_total _ _ (total_of_spec _ _
      (checked_signed_spec _ _ _ (signed_scale_word_spec defectScaled 125#u64))) ?_
    intro defect125
    refine resultBind_total _ _ (total_of_spec _ _ (ResidualContext.product3_spec
      defectBase context.alpha_numerator constants.coercivity .Momentum)) ?_
    intro defectDen
    refine resultBind_total _ _ (total_of_spec _ _
      (checked_signed_spec _ _ _ (signed_scale_spec center defectDen))) ?_
    intro upperCenter
    refine resultBind_total _ _ (total_of_spec _ _
      (checked_signed_spec _ _ _ (signed_scale_spec defect125 centerDen))) ?_
    intro upperDefect
    refine resultBind_total _ _ (total_of_spec _ _
      (checked_signed_spec _ _ _ (signed_add_spec upperCenter upperDefect))) ?_
    intro upperNumerator
    refine resultBind_total _ _ (total_of_spec _ _
      (ResidualContext.product2_spec centerDen defectDen .Momentum)) ?_
    intro upperDen
    refine resultBind_total _ _ (total_of_spec _ _
      (ResidualRational.new_spec upperNumerator upperDen .Momentum)) ?_
    intro upper
    refine resultBind_total _ _ (ResidualKinematic.kinematic_total context receipt
      (arrayEntry native ⟨0, by decide⟩) (arrayEntry native ⟨1, by decide⟩)) ?_
    intro kinematic
    exact ⟨_, rfl⟩

/-- Arbitrary private helper inputs produce an ordinary checked reply, without a fit or context oracle. -/
theorem finish_total (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) :
    ∃ reply, free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok reply := by
  obtain ⟨constants, calls, _⟩ := constants_exist
  rw [source_equation receipt mode auxiliary context native slab constants calls]
  exact calculation_total receipt mode auxiliary context native slab constants

attribute [local irreducible] natValue signedValue coefficient timeNumerator capacity scale momentLcm

private theorem checked_success (calculation : Result (core.result.Result Signed Unit))
    (stage : Stage) (wanted : Int) (out : Signed)
    (meaning : calculation ⦃ reply => SignedReply reply wanted ⦄)
    (actual : checkedSigned calculation stage = ok (.Ok out)) :
    Canonical out ∧ signedValue out = wanted := by
  have correct := checked_signed_spec calculation stage wanted meaning
  rw [actual] at correct
  exact correct

private theorem post_of_actual {α : Type} (calculation : Result α) (post : α → Prop) (out : α)
    (actual : calculation = ok out) (correct : calculation ⦃ reply => post reply ⦄) : post out := by
  rw [actual] at correct
  exact correct

private theorem product_reply_value (factors : List Nat) (stage : Stage) (out : Natural)
    (meaning : ResidualContext.ProductReply factors stage (.Ok out)) :
    natValue out = factors.prod := meaning

private theorem nat_product2 (first second : Nat) : [first, second].prod = first * second := by
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one]

private theorem nat_product3 (first second third : Nat) :
    [first, second, third].prod = first * second * third := by
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc]

private theorem nat_product4 (first second third fourth : Nat) :
    [first, second, third, fourth].prod = first * second * third * fourth := by
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc]

private theorem product2_success (first second out : Natural) (stage : Stage)
    (actual : free_surface.residual.product2 first second stage = ok (.Ok out)) :
    natValue out = natValue first * natValue second := by
  exact (product_reply_value _ _ _
    (post_of_actual _ _ _ actual (ResidualContext.product2_spec first second stage))).trans
      (nat_product2 _ _)

private theorem product3_success (first second third out : Natural) (stage : Stage)
    (actual : free_surface.residual.product3 first second third stage = ok (.Ok out)) :
    natValue out = natValue first * natValue second * natValue third := by
  exact (product_reply_value _ _ _
    (post_of_actual _ _ _ actual (ResidualContext.product3_spec first second third stage))).trans
      (nat_product3 _ _ _)

private theorem product4_success (first second third fourth out : Natural) (stage : Stage)
    (actual : free_surface.residual.product4 first second third fourth stage = ok (.Ok out)) :
    natValue out = natValue first * natValue second * natValue third * natValue fourth := by
  exact (product_reply_value _ _ _
    (post_of_actual _ _ _ actual (ResidualContext.product4_spec first second third fourth stage))).trans
      (nat_product4 _ _ _ _)

private theorem clipped_ratio (center : Int) (denominator : Nat) (positive : 0 < denominator) :
    ((max center 0 : Int) : ℚ) / denominator = max ((center : ℚ) / denominator) 0 := by
  have denominator_positive : (0 : ℚ) < denominator := by exact_mod_cast positive
  by_cases nonnegative : 0 ≤ center
  · rw [max_eq_left nonnegative, max_eq_left (div_nonneg (by exact_mod_cast nonnegative)
      (le_of_lt denominator_positive))]
  · have nonpositive := le_of_not_ge nonnegative
    rw [max_eq_right nonpositive, max_eq_right (div_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast nonpositive) (le_of_lt denominator_positive))]
    simp only [Int.cast_zero, zero_div]

private theorem new_zero (numerator : Signed) (denominator : Natural) (stage : Stage)
    (out : ResidualRational.Stored)
    (actual : free_surface.residual.NonnegativeRational.new numerator denominator stage = ok (.Ok out))
    (zero : ResidualRational.value out = 0) : ResidualRational.ZeroNormalized out := by
  have facts := ResidualRational.new_success numerator denominator stage out actual
  have denominator_ne : (natValue denominator : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt facts.2.1
  have numerator_zero : (signedValue numerator : ℚ) = 0 := by
    exact (div_eq_zero_iff).mp (facts.2.2.2.1.symm.trans zero) |>.resolve_right denominator_ne
  have signed_zero : signedValue numerator = 0 := by exact_mod_cast numerator_zero
  apply facts.2.2.2.2.1
  rw [← signedValue_abs, signed_zero, Int.natAbs_zero]

/-- Raw successful helper facts; no physical interpretation or public reachability premise is added. -/
structure SuccessFacts (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (out : Completion) : Prop where
  receipt_exact : out.receipt = receipt
  mode_exact : out.mode = mode
  auxiliary_exact : out.auxiliary = auxiliary
  density_denominator_positive : 0 < natValue context.density_denominator
  alpha_numerator_positive : 0 < natValue context.alpha_numerator
  center_denominator_positive : 0 < centerDenominator context
  defect_denominator_positive : 0 < defectDenominator context
  defect_nonnegative : 0 ≤ defectInteger slab
  lower_denominator_positive : 0 < ResidualRational.denominatorValue out.momentum_lower
  upper_denominator_positive : 0 < ResidualRational.denominatorValue out.momentum_upper
  lower_value : ResidualRational.value out.momentum_lower = lowerValue context slab
  upper_value : ResidualRational.value out.momentum_upper = upperValue context slab
  kinematic : ResidualKinematic.KinematicReply context receipt
    (arrayEntry native ⟨0, by decide⟩) (arrayEntry native ⟨1, by decide⟩) (.Ok out.kinematic_square)
  lower_le_upper : ResidualRational.value out.momentum_lower ≤ ResidualRational.value out.momentum_upper
  lower_zero : centerInteger slab ≤ 0 → ResidualRational.ZeroNormalized out.momentum_lower
  upper_zero : upperValue context slab = 0 → ResidualRational.ZeroNormalized out.momentum_upper

private theorem path_facts (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (constants : Constants) (out : Completion)
    (values : ConstantValues constants)
    (path : SuccessPath receipt mode auxiliary context native slab constants out) :
    SuccessFacts receipt mode auxiliary context native slab out := by
  rcases values with ⟨q_value, moment_value, time_value, coercivity_value⟩
  rcases path with ⟨load, load_call, energy, energy_call, doubled, doubled_call, center, center_call,
    centerDen, centerDen_call, lower, lower_call, defect, defect_call, defect_sign,
    defectBase, defectBase_call, defectScaled, defectScaled_call, defect125, defect125_call,
    defectDen, defectDen_call, upperCenter, upperCenter_call, upperDefect, upperDefect_call,
    upperNumerator, upperNumerator_call, upperDen, upperDen_call, upper, upper_call,
    kinematic, kinematic_call, rfl⟩
  have load_value := (time_pair_success _ _ _ _ _ load_call).2
  have energy_value := (time_pair_success _ _ _ _ _ energy_call).2
  have doubled_value := (checked_success _ _ _ _ (signed_scale_word_spec load 2#u64) doubled_call).2
  have center_value := (checked_success _ _ _ _ (signed_subtract_spec doubled energy) center_call).2
  have center_exact : signedValue center = centerInteger slab := by
    rw [center_value, doubled_value, load_value, energy_value]
    change timeNumerator slab.g0 slab.g1 slab.y0 slab.y1 * 2 -
      timeNumerator slab.ay0 slab.ay1 slab.y0 slab.y1 = centerInteger slab
    unfold centerInteger
    ring
  have centerDen_value := product4_success _ _ _ _ _ _ centerDen_call
  have centerDen_exact : natValue centerDen = centerDenominator context := by
    rw [centerDen_value, q_value, moment_value, time_value]
    rfl
  have lower_facts := ResidualRational.new_success _ _ _ _ lower_call
  have center_positive : 0 < centerDenominator context := by
    rw [← centerDen_exact]
    exact lower_facts.2.1
  have lower_exact : ResidualRational.value lower = lowerValue context slab := by
    rw [lower_facts.2.2.2.1, clipped_value, center_exact, centerDen_exact,
      clipped_ratio _ _ center_positive]
    rfl
  have defect_value := (time_pair_success _ _ _ _ _ defect_call).2
  have defect_exact : signedValue defect = defectInteger slab := defect_value
  have defect_nonnegative : 0 ≤ defectInteger slab := by
    rw [← defect_exact]
    simp only [signedValue, defect_sign, Bool.false_eq_true, ↓reduceIte]
    exact Int.natCast_nonneg _
  have defectBase_value := product4_success _ _ _ _ _ _ defectBase_call
  have defectScaled_value := (checked_success _ _ _ _
    (signed_scale_spec defect context.alpha_denominator) defectScaled_call).2
  have defect125_value := (checked_success _ _ _ _
    (signed_scale_word_spec defectScaled 125#u64) defect125_call).2
  have defect125_exact : signedValue defect125 = defectNumerator context slab := by
    rw [defect125_value, defectScaled_value, defect_exact]
    rfl
  have defectDen_value := product3_success _ _ _ _ _ defectDen_call
  have defectDen_exact : natValue defectDen = defectDenominator context := by
    rw [defectDen_value, defectBase_value, moment_value, time_value, coercivity_value]
    rfl
  have upperCenter_value := (checked_success _ _ _ _
    (signed_scale_spec center defectDen) upperCenter_call).2
  have upperDefect_value := (checked_success _ _ _ _
    (signed_scale_spec defect125 centerDen) upperDefect_call).2
  have upperNumerator_value := (checked_success _ _ _ _
    (signed_add_spec upperCenter upperDefect) upperNumerator_call).2
  have upperNumerator_exact : signedValue upperNumerator =
      centerInteger slab * (defectDenominator context : Int) +
      defectNumerator context slab * (centerDenominator context : Int) := by
    rw [upperNumerator_value, upperCenter_value, upperDefect_value, center_exact,
      defect125_exact, centerDen_exact, defectDen_exact]
  have upperDen_value := product2_success _ _ _ _ upperDen_call
  have upperDen_exact : natValue upperDen = centerDenominator context * defectDenominator context := by
    rw [upperDen_value, centerDen_exact, defectDen_exact]
  have upper_facts := ResidualRational.new_success _ _ _ _ upper_call
  have pair_positive : 0 < centerDenominator context * defectDenominator context := by
    rw [← upperDen_exact]
    exact upper_facts.2.1
  have defect_positive : 0 < defectDenominator context := by
    by_contra not_positive
    have zero := Nat.eq_zero_of_not_pos not_positive
    simp only [zero, mul_zero, lt_self_iff_false] at pair_positive
  have upper_exact : ResidualRational.value upper = upperValue context slab := by
    rw [upper_facts.2.2.2.1, upperNumerator_exact, upperDen_exact,
      cross_ratio _ _ _ _ center_positive defect_positive]
    rfl
  have density_positive : 0 < natValue context.density_denominator := by
    by_contra not_positive
    have zero := Nat.eq_zero_of_not_pos not_positive
    simp only [centerDenominator, zero, zero_mul, lt_self_iff_false] at center_positive
  have alpha_positive : 0 < natValue context.alpha_numerator := by
    by_contra not_positive
    have zero := Nat.eq_zero_of_not_pos not_positive
    simp only [defectDenominator, zero, mul_zero, zero_mul, lt_self_iff_false] at defect_positive
  have kinematic_facts := ResidualKinematic.kinematic_spec context receipt
    (arrayEntry native ⟨0, by decide⟩) (arrayEntry native ⟨1, by decide⟩)
  rw [kinematic_call] at kinematic_facts
  refine ⟨rfl, rfl, rfl, density_positive, alpha_positive, center_positive, defect_positive,
    defect_nonnegative, lower_facts.2.2.1, upper_facts.2.2.1, lower_exact, upper_exact,
    kinematic_facts, ?_, ?_, ?_⟩
  · rw [lower_exact, upper_exact]
    apply lower_le_upper_of_nonnegative _ _ defect_nonnegative
    rw [← upper_exact]
    exact ResidualRational.value_nonnegative upper
  · intro center_nonpositive
    apply new_zero _ _ _ _ lower_call
    rw [lower_exact]
    have ratio_nonpositive : integratedCenter context slab ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast center_nonpositive) (Nat.cast_nonneg _)
    exact max_eq_right ratio_nonpositive
  · intro zero
    exact new_zero _ _ _ _ upper_call (upper_exact.trans zero)

theorem finish_success (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (out : Completion)
    (actual : free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Ok out)) :
    SuccessFacts receipt mode auxiliary context native slab out := by
  obtain ⟨constants, calls, values⟩ := constants_exist
  exact path_facts receipt mode auxiliary context native slab constants out values
    ((success_path_iff receipt mode auxiliary context native slab constants out calls).mp actual)

private theorem time_scale_algebra (numerator : ℚ) (first second lcm : Nat) :
    numerator / (first * second * lcm * 192 : Nat) =
      (1 / 32 : ℚ) * (numerator / (6 * (lcm * first * second) : Nat)) := by
  rcases eq_or_ne first 0 with zero | nonzero
  · simp only [zero, zero_mul, mul_zero, Nat.cast_zero, div_zero, mul_zero]
  rcases eq_or_ne second 0 with zero | second_nonzero
  · simp only [zero, zero_mul, mul_zero, Nat.cast_zero, div_zero, mul_zero]
  rcases eq_or_ne lcm 0 with zero | lcm_nonzero
  · simp only [zero, zero_mul, mul_zero, Nat.cast_zero, div_zero, mul_zero]
  have first_ne : (first : ℚ) ≠ 0 := by exact_mod_cast nonzero
  have second_ne : (second : ℚ) ≠ 0 := by exact_mod_cast second_nonzero
  have lcm_ne : (lcm : ℚ) ≠ 0 := by exact_mod_cast lcm_nonzero
  push_cast
  field_simp; ring

/-- The raw affine weights contribute six; the physical step contributes thirty-two, once. -/
theorem time_ratio_192 (a0 a1 b0 b1 : PhaseArray) (dA dB : Denominator) :
    (timeNumerator a0 a1 b0 b1 : ℚ) / (dA.val * dB.val * momentLcm * 192 : Nat) =
      (1 / 32 : ℚ) * ResidualMomentIntegral.normalizedTime a0 a1 b0 b1 dA dB := by
  calc
    _ = (1 / 32 : ℚ) * ((timeNumerator a0 a1 b0 b1 : ℚ) /
        (6 * (momentLcm * dA.val * dB.val) : Nat)) := time_scale_algebra _ _ _ _
    _ = _ := congrArg (fun value : ℚ => (1 / 32 : ℚ) * value)
      (ResidualMomentIntegral.time_numerator_rational a0 a1 b0 b1 dA dB)

theorem integrated_center_normalized (context : Context) (slab : Slab)
    (positive : 0 < natValue context.density_denominator) :
    integratedCenter context slab = (1 / 32 : ℚ) *
      (2 * ResidualMomentIntegral.normalizedTime slab.g0 slab.g1 slab.y0 slab.y1
          ⟨natValue context.density_denominator, positive⟩ ⟨scale, by unfold scale; positivity⟩ -
        ResidualMomentIntegral.normalizedTime slab.ay0 slab.ay1 slab.y0 slab.y1
          ⟨natValue context.density_denominator, positive⟩ ⟨scale, by unfold scale; positivity⟩) := by
  have load := time_ratio_192 slab.g0 slab.g1 slab.y0 slab.y1
    ⟨natValue context.density_denominator, positive⟩ ⟨scale, by unfold scale; positivity⟩
  have energy := time_ratio_192 slab.ay0 slab.ay1 slab.y0 slab.y1
    ⟨natValue context.density_denominator, positive⟩ ⟨scale, by unfold scale; positivity⟩
  change (timeNumerator slab.g0 slab.g1 slab.y0 slab.y1 : ℚ) / centerDenominator context = _ at load
  change (timeNumerator slab.ay0 slab.ay1 slab.y0 slab.y1 : ℚ) / centerDenominator context = _ at energy
  unfold integratedCenter centerInteger
  push_cast
  rw [sub_div, mul_div_assoc, load, energy]
  ring

private theorem defect_ratio_algebra (defect : Int) (base alphaDen alphaNum : Nat) :
    ((defect * (alphaDen : Int) * 125 : Int) : ℚ) / (base * alphaNum * 118 : Nat) =
      ((defect : ℚ) / base) * ((alphaDen : ℚ) * 125 / ((alphaNum : ℚ) * 118)) := by
  rcases eq_or_ne base 0 with zero | nonzero
  · simp only [zero, zero_mul, Nat.cast_zero, div_zero, zero_mul]
  rcases eq_or_ne alphaNum 0 with zero | alpha_nonzero
  · simp only [zero, mul_zero, zero_mul, Nat.cast_zero, div_zero, mul_zero]
  have base_ne : (base : ℚ) ≠ 0 := by exact_mod_cast nonzero
  have alpha_ne : (alphaNum : ℚ) ≠ 0 := by exact_mod_cast alpha_nonzero
  push_cast
  field_simp

theorem correction_normalized (context : Context) (slab : Slab)
    (positive : 0 < natValue context.density_denominator) :
    correction context slab =
      (1 / 32 : ℚ) * ResidualMomentIntegral.normalizedTime slab.d0 slab.d1 slab.d0 slab.d1
        ⟨natValue context.density_denominator, positive⟩ ⟨natValue context.density_denominator, positive⟩ *
      ((natValue context.alpha_denominator : ℚ) * 125 / ((natValue context.alpha_numerator : ℚ) * 118)) := by
  have defect := time_ratio_192 slab.d0 slab.d1 slab.d0 slab.d1
    ⟨natValue context.density_denominator, positive⟩ ⟨natValue context.density_denominator, positive⟩
  change (defectInteger slab : ℚ) /
    (natValue context.density_denominator * natValue context.density_denominator * momentLcm * 192 : Nat) = _ at defect
  unfold correction defectNumerator defectDenominator
  rw [defect_ratio_algebra, defect]

/-- The first failed checked operation, after an exact successful source prefix. -/
def RefusalProvenance (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (error : Refusal) : Prop :=
  ∃ constants, ConstantCalls constants ∧ ConstantValues constants ∧
    FailurePath receipt mode auxiliary context native slab constants error

theorem finish_refusal (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (error : Refusal)
    (actual : free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Err error)) :
    RefusalProvenance receipt mode auxiliary context native slab error := by
  obtain ⟨constants, calls, values⟩ := constants_exist
  exact ⟨constants, calls, values,
    (refusal_path_iff receipt mode auxiliary context native slab constants error calls).mp actual⟩

def CompletionReply (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab)
    (reply : core.result.Result Completion Refusal) : Prop :=
  match reply with
  | .Ok out => SuccessFacts receipt mode auxiliary context native slab out
  | .Err error => RefusalProvenance receipt mode auxiliary context native slab error

theorem finish_spec (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab ⦃ reply =>
      CompletionReply receipt mode auxiliary context native slab reply ⦄ := by
  obtain ⟨reply, called⟩ := finish_total receipt mode auxiliary context native slab
  rw [called]
  cases reply with
  | Ok out => exact finish_success receipt mode auxiliary context native slab out called
  | Err error => exact finish_refusal receipt mode auxiliary context native slab error called

/-- A first moment/time-integral refusal is returned before any momentum or kinematic operation. -/
theorem first_time_refusal (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (error : Refusal)
    (failed : free_surface.residual.time_pair slab.g0 slab.g1 slab.y0 slab.y1 = ok (.Err error)) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Err error) := by
  obtain ⟨constants, calls, _⟩ := constants_exist
  apply (refusal_path_iff receipt mode auxiliary context native slab constants error calls).mpr
  exact Or.inl failed

theorem second_time_refusal (receipt : free_surface.CellReceipt) (mode : Mode) (auxiliary : Auxiliary)
    (context : Context) (native : Native) (slab : Slab) (load : Signed) (error : Refusal)
    (prior : free_surface.residual.time_pair slab.g0 slab.g1 slab.y0 slab.y1 = ok (.Ok load))
    (failed : free_surface.residual.time_pair slab.ay0 slab.ay1 slab.y0 slab.y1 = ok (.Err error)) :
    free_surface.residual.finish_completion receipt mode auxiliary context native slab = ok (.Err error) := by
  obtain ⟨constants, calls, _⟩ := constants_exist
  apply (refusal_path_iff receipt mode auxiliary context native slab constants error calls).mpr
  exact Or.inr ⟨load, prior, Or.inl failed⟩

end
end Navier.FreeSurface.ResidualFinish
