import Navier.FreeSurface.ResidualDensity

/-! Actual phase assembly for either retained real phase. Raw helper contracts are
separate from the physical corollaries of the actual source context constructor. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial

namespace Navier.FreeSurface.ResidualPhase

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

abbrev Context := free_surface.residual.Context
abbrev Reconstruction := free_surface.CellReconstruction
abbrev Auxiliary := free_surface.residual.AuxiliaryQ48
abbrev Data := free_surface.residual.PhaseData
abbrev Check (α : Type) := Result (core.result.Result α Refusal)

def forceWord (r : Reconstruction) (later : Bool) (phase : Std.Usize) (inside : phase.val < 2) : Std.U64 :=
  Navier.FreeSurface.Evolution.phaseWord (if later then r.force_end else r.force_start) ⟨phase.val, inside⟩

def etaWord (r : Reconstruction) (later : Bool) (phase : Std.Usize) (inside : phase.val < 2) : Std.U64 :=
  Navier.FreeSurface.Evolution.phaseWord (if later then r.eta_end else r.eta_start) ⟨phase.val, inside⟩

def auxiliaryWords (auxiliary : Auxiliary) (slope : Bool) (phase : Std.Usize) (inside : phase.val < 2) :
    Array Std.I64 8#usize :=
  arrayEntry (arrayEntry auxiliary.coefficients (if slope then ⟨1, by decide⟩ else ⟨0, by decide⟩))
    ⟨phase.val, inside⟩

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

private def outerBind {α β : Type} (calculation : Result α) (next : α → Check β) : Check β := do
  let value ← calculation
  next value

private theorem outerBind_success {α β : Type} (calculation : Result α) (next : α → Check β) (out : β) :
    outerBind calculation next = ok (.Ok out) ↔
      ∃ value, calculation = ok value ∧ next value = ok (.Ok out) := by
  cases calculation <;> simp [outerBind]

private theorem outerBind_refusal {α β : Type} (calculation : Result α) (next : α → Check β) (error : Refusal) :
    outerBind calculation next = ok (.Err error) ↔
      ∃ value, calculation = ok value ∧ next value = ok (.Err error) := by
  cases calculation <;> simp [outerBind]

private def stateBind {α : Type} (calculation : Result (core.result.Result Unit Refusal × Stored))
    (next : Stored → Check α) : Check α := do
  let (reply, out) ← calculation
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | core.ops.control_flow.ControlFlow.Continue _ => next out
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      α (core.convert.FromSame Refusal) residual

private theorem stateBind_success {α : Type}
    (calculation : Result (core.result.Result Unit Refusal × Stored)) (next : Stored → Check α) (out : α) :
    stateBind calculation next = ok (.Ok out) ↔
      ∃ value, calculation = ok (.Ok (), value) ∧ next value = ok (.Ok out) := by
  cases calculation with
  | ok pair =>
    rcases pair with ⟨reply, state⟩
    cases reply with
    | Err error => simp [stateBind, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    | Ok payload => cases payload; simp [stateBind, core.result.Result.Insts.CoreOpsTry.branch]
  | fail => simp [stateBind]
  | div => simp [stateBind]

private theorem stateBind_refusal {α : Type}
    (calculation : Result (core.result.Result Unit Refusal × Stored)) (next : Stored → Check α) (error : Refusal) :
    stateBind calculation next = ok (.Err error) ↔
      (∃ intermediate, calculation = ok (.Err error, intermediate)) ∨
        ∃ value, calculation = ok (.Ok (), value) ∧ next value = ok (.Err error) := by
  cases calculation with
  | ok pair =>
    rcases pair with ⟨reply, state⟩
    cases reply with
    | Err refused => simp [stateBind, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, eq_comm]
    | Ok payload => cases payload; simp [stateBind, core.result.Result.Insts.CoreOpsTry.branch]
  | fail => simp [stateBind]
  | div => simp [stateBind]

def checkedSigned (calculation : Result (core.result.Result Signed Unit)) : Check Signed := do
  let reply ← calculation
  free_surface.residual.checked reply .Density

def SuccessfulCall {α : Type} (calculation : Check α) (following : α → Prop) : Prop :=
  ∃ value, calculation = ok (.Ok value) ∧ following value

def FailedCall {α : Type} (calculation : Check α) (following : α → Prop) (error : Refusal) : Prop :=
  calculation = ok (.Err error) ∨ SuccessfulCall calculation following

def OuterSuccessfulCall {α : Type} (calculation : Result α) (following : α → Prop) : Prop :=
  ∃ value, calculation = ok value ∧ following value

def StateSuccessfulCall (calculation : Result (core.result.Result Unit Refusal × Stored))
    (following : Stored → Prop) : Prop :=
  ∃ value, calculation = ok (.Ok (), value) ∧ following value

/-- The refused mutable state is retained in the provenance, even though phase_data returns no state. -/
def StateFailedCall (calculation : Result (core.result.Result Unit Refusal × Stored))
    (following : Stored → Prop) (error : Refusal) : Prop :=
  (∃ intermediate, calculation = ok (.Err error, intermediate)) ∨ StateSuccessfulCall calculation following

private def phaseCalculation (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) : Check Data :=
  resultBind (free_surface.residual.Context.endpoint context (forceWord r false phase inside) (etaWord r false phase inside) false) fun native0 =>
  resultBind (free_surface.residual.Context.endpoint context (forceWord r true phase inside) (etaWord r true phase inside) false) fun native1 =>
  resultBind (checkedSigned (free_surface.residual.arithmetic.Signed.subtract native1 native0)) fun difference =>
  resultBind (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word difference 32#u64)) fun rate =>
  resultBind (free_surface.residual.Context.endpoint context (forceWord r false phase inside) (etaWord r false phase inside) true) fun target0 =>
  resultBind (free_surface.residual.Context.endpoint context (forceWord r true phase inside) (etaWord r true phase inside) true) fun target1 =>
  resultBind (free_surface.residual.Context.density context native0 target0 rate curvature) fun g0 =>
  resultBind (free_surface.residual.Context.density context native1 target1 rate curvature) fun gEnd =>
  resultBind (free_surface.residual.Polynomial.subtract gEnd g0 .Density) fun g1 =>
  outerBind (free_surface.residual.Polynomial.auxiliary (auxiliaryWords auxiliary false phase inside)) fun y0 =>
  outerBind (free_surface.residual.Polynomial.auxiliary (auxiliaryWords auxiliary true phase inside)) fun y1 =>
  resultBind (free_surface.residual.Context.curvature context y0) fun curvature0 =>
  stateBind (free_surface.residual.Polynomial.add_scaled zero curvature0 context.auxiliary_scale false .Auxiliary) fun ay0 =>
  resultBind (free_surface.residual.Context.curvature context y1) fun curvature1 =>
  stateBind (free_surface.residual.Polynomial.add_scaled zero curvature1 context.auxiliary_scale false .Auxiliary) fun ay1 =>
  resultBind (free_surface.residual.Polynomial.subtract g0 ay0 .Auxiliary) fun d0 =>
  resultBind (free_surface.residual.Polynomial.subtract g1 ay1 .Auxiliary) fun d1 =>
  ok (.Ok {
    native0 := native0
    native1 := native1
    g0 := g0
    g1 := g1
    y0 := y0
    y1 := y1
    ay0 := ay0
    ay1 := ay1
    d0 := d0
    d1 := d1 })

/-- Every checked call in source order, including actual temporal end values before differencing. -/
def SuccessPath (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (out : Data) : Prop :=
  SuccessfulCall (free_surface.residual.Context.endpoint context (forceWord r false phase inside) (etaWord r false phase inside) false) fun native0 =>
  SuccessfulCall (free_surface.residual.Context.endpoint context (forceWord r true phase inside) (etaWord r true phase inside) false) fun native1 =>
  SuccessfulCall (checkedSigned (free_surface.residual.arithmetic.Signed.subtract native1 native0)) fun difference =>
  SuccessfulCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word difference 32#u64)) fun rate =>
  SuccessfulCall (free_surface.residual.Context.endpoint context (forceWord r false phase inside) (etaWord r false phase inside) true) fun target0 =>
  SuccessfulCall (free_surface.residual.Context.endpoint context (forceWord r true phase inside) (etaWord r true phase inside) true) fun target1 =>
  SuccessfulCall (free_surface.residual.Context.density context native0 target0 rate curvature) fun g0 =>
  SuccessfulCall (free_surface.residual.Context.density context native1 target1 rate curvature) fun gEnd =>
  SuccessfulCall (free_surface.residual.Polynomial.subtract gEnd g0 .Density) fun g1 =>
  OuterSuccessfulCall (free_surface.residual.Polynomial.auxiliary (auxiliaryWords auxiliary false phase inside)) fun y0 =>
  OuterSuccessfulCall (free_surface.residual.Polynomial.auxiliary (auxiliaryWords auxiliary true phase inside)) fun y1 =>
  SuccessfulCall (free_surface.residual.Context.curvature context y0) fun curvature0 =>
  StateSuccessfulCall (free_surface.residual.Polynomial.add_scaled zero curvature0 context.auxiliary_scale false .Auxiliary) fun ay0 =>
  SuccessfulCall (free_surface.residual.Context.curvature context y1) fun curvature1 =>
  StateSuccessfulCall (free_surface.residual.Polynomial.add_scaled zero curvature1 context.auxiliary_scale false .Auxiliary) fun ay1 =>
  SuccessfulCall (free_surface.residual.Polynomial.subtract g0 ay0 .Auxiliary) fun d0 =>
  SuccessfulCall (free_surface.residual.Polynomial.subtract g1 ay1 .Auxiliary) fun d1 =>
  out = {
    native0 := native0
    native1 := native1
    g0 := g0
    g1 := g1
    y0 := y0
    y1 := y1
    ay0 := ay0
    ay1 := ay1
    d0 := d0
    d1 := d1 }

/-- An exact successful source prefix and its first typed refusal; partial add_scaled states remain visible. -/
def FailurePath (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (error : Refusal) : Prop :=
  FailedCall (free_surface.residual.Context.endpoint context (forceWord r false phase inside) (etaWord r false phase inside) false) (fun native0 =>
  FailedCall (free_surface.residual.Context.endpoint context (forceWord r true phase inside) (etaWord r true phase inside) false) (fun native1 =>
  FailedCall (checkedSigned (free_surface.residual.arithmetic.Signed.subtract native1 native0)) (fun difference =>
  FailedCall (checkedSigned (free_surface.residual.arithmetic.Signed.scale_word difference 32#u64)) (fun rate =>
  FailedCall (free_surface.residual.Context.endpoint context (forceWord r false phase inside) (etaWord r false phase inside) true) (fun target0 =>
  FailedCall (free_surface.residual.Context.endpoint context (forceWord r true phase inside) (etaWord r true phase inside) true) (fun target1 =>
  FailedCall (free_surface.residual.Context.density context native0 target0 rate curvature) (fun g0 =>
  FailedCall (free_surface.residual.Context.density context native1 target1 rate curvature) (fun gEnd =>
  FailedCall (free_surface.residual.Polynomial.subtract gEnd g0 .Density) (fun g1 =>
  OuterSuccessfulCall (free_surface.residual.Polynomial.auxiliary (auxiliaryWords auxiliary false phase inside)) (fun y0 =>
  OuterSuccessfulCall (free_surface.residual.Polynomial.auxiliary (auxiliaryWords auxiliary true phase inside)) (fun y1 =>
  FailedCall (free_surface.residual.Context.curvature context y0) (fun curvature0 =>
  StateFailedCall (free_surface.residual.Polynomial.add_scaled zero curvature0 context.auxiliary_scale false .Auxiliary) (fun ay0 =>
  FailedCall (free_surface.residual.Context.curvature context y1) (fun curvature1 =>
  StateFailedCall (free_surface.residual.Polynomial.add_scaled zero curvature1 context.auxiliary_scale false .Auxiliary) (fun ay1 =>
  FailedCall (free_surface.residual.Polynomial.subtract g0 ay0 .Auxiliary) (fun d0 =>
  FailedCall (free_surface.residual.Polynomial.subtract g1 ay1 .Auxiliary) (fun d1 =>
  False) error) error) error) error) error) error))) error) error) error) error) error) error) error) error) error

private theorem calculation_success (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (out : Data) :
    phaseCalculation context r auxiliary curvature phase inside = ok (.Ok out) ↔
      SuccessPath context r auxiliary curvature phase inside out := by
  simp only [phaseCalculation, SuccessPath, SuccessfulCall, OuterSuccessfulCall, StateSuccessfulCall,
    resultBind_success, outerBind_success, stateBind_success]
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, eq_comm]

private theorem return_refusal {α : Type} (value : α) (error : Refusal) :
    (ok (.Ok value) : Check α) = ok (.Err error) ↔ False := by
  simp

private theorem calculation_refusal (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (error : Refusal) :
    phaseCalculation context r auxiliary curvature phase inside = ok (.Err error) ↔
      FailurePath context r auxiliary curvature phase inside error := by
  simp only [phaseCalculation, FailurePath, FailedCall, SuccessfulCall, OuterSuccessfulCall,
    StateFailedCall, StateSuccessfulCall, resultBind_refusal, outerBind_refusal, stateBind_refusal,
    return_refusal, exists_false, and_false, or_false]

private theorem source_equation (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) :
    free_surface.residual.phase_data context r auxiliary curvature phase =
      phaseCalculation context r auxiliary curvature phase inside := by
  have force0 := Navier.FreeSurface.Evolution.phaseWord_read r.force_start phase inside
  have force1 := Navier.FreeSurface.Evolution.phaseWord_read r.force_end phase inside
  have eta0 := Navier.FreeSurface.Evolution.phaseWord_read r.eta_start phase inside
  have eta1 := Navier.FreeSurface.Evolution.phaseWord_read r.eta_end phase inside
  have first_row : Array.index_usize auxiliary.coefficients 0#usize =
      ok (arrayEntry auxiliary.coefficients ⟨0, by decide⟩) :=
    array_read auxiliary.coefficients 0#usize (by decide)
  have second_row : Array.index_usize auxiliary.coefficients 1#usize =
      ok (arrayEntry auxiliary.coefficients ⟨1, by decide⟩) :=
    array_read auxiliary.coefficients 1#usize (by decide)
  have first_words : Array.index_usize (arrayEntry auxiliary.coefficients ⟨0, by decide⟩) phase =
      ok (arrayEntry (arrayEntry auxiliary.coefficients ⟨0, by decide⟩) ⟨phase.val, inside⟩) :=
    array_read (arrayEntry auxiliary.coefficients ⟨0, by decide⟩) phase (by simpa using inside)
  have second_words : Array.index_usize (arrayEntry auxiliary.coefficients ⟨1, by decide⟩) phase =
      ok (arrayEntry (arrayEntry auxiliary.coefficients ⟨1, by decide⟩) ⟨phase.val, inside⟩) :=
    array_read (arrayEntry auxiliary.coefficients ⟨1, by decide⟩) phase (by simpa using inside)
  simp only [free_surface.residual.phase_data, phaseCalculation, resultBind, outerBind, stateBind,
    checkedSigned, forceWord, etaWord, auxiliaryWords,
    free_surface.CellReconstruction.impl.force_start, free_surface.CellReconstruction.impl.force_end,
    free_surface.CellReconstruction.impl.eta_start, free_surface.CellReconstruction.impl.eta_end,
    free_surface.Q44Phase.impl.words, NavierFreeSurfaceSource.free_surface.Q44Phase.impl.words, Bool.false_eq_true, ↓reduceIte, force0, force1, eta0, eta1,
    first_row, second_row, first_words, second_words, zero_equation, bind_assoc_eq, bind_tc_ok]
  congr 1
  funext raw0
  congr 1
  funext flow1
  cases flow1 with
  | Break residual => rfl
  | Continue native0 =>
    dsimp only []
    congr 1
    funext raw2
    congr 1
    funext flow3
    cases flow3 with
    | Break residual => rfl
    | Continue native1 =>
      dsimp only []
      congr 1
      funext raw4
      congr 1
      funext raw5
      congr 1
      funext flow6
      cases flow6 with
      | Break residual => rfl
      | Continue difference =>
        dsimp only []
        congr 1
        funext raw7
        congr 1
        funext raw8
        congr 1
        funext flow9
        cases flow9 with
        | Break residual => rfl
        | Continue rate =>
          dsimp only []
          congr 1
          funext raw10
          congr 1
          funext flow11
          cases flow11 with
          | Break residual => rfl
          | Continue target0 =>
            dsimp only []
            congr 1
            funext raw12
            congr 1
            funext flow13
            cases flow13 with
            | Break residual => rfl
            | Continue target1 =>
              dsimp only []
              congr 1
              funext raw14
              congr 1
              funext flow15
              cases flow15 with
              | Break residual => rfl
              | Continue g0 =>
                dsimp only []
                congr 1
                funext raw16
                congr 1
                funext flow17
                cases flow17 with
                | Break residual => rfl
                | Continue gEnd =>
                  dsimp only []
                  congr 1
                  funext raw18
                  congr 1
                  funext flow19
                  cases flow19 with
                  | Break residual => rfl
                  | Continue g1 =>
                    dsimp only []
                    congr 1
                    funext raw20
                    congr 1
                    funext raw21
                    congr 1
                    funext raw22
                    congr 1
                    funext flow23
                    cases flow23 with
                    | Break residual => rfl
                    | Continue curvature0 =>
                      dsimp only []
                      congr 1
                      funext pair24
                      cases pair24 with
                      | mk raw24 ay0 =>
                        dsimp! only
                        congr 1
                        funext flow25
                        cases flow25 with
                        | Break residual => rfl
                        | Continue ignored =>
                          dsimp only []
                          congr 1
                          funext raw26
                          congr 1
                          funext flow27
                          cases flow27 with
                          | Break residual => rfl
                          | Continue curvature1 =>
                            dsimp only []
                            congr 1
                            funext pair28
                            cases pair28 with
                            | mk raw28 ay1 =>
                              dsimp! only
                              congr 1
                              funext flow29
                              cases flow29 with
                              | Break residual => rfl
                              | Continue ignored =>
                                dsimp only []
                                congr 1
                                funext raw30
                                congr 1
                                funext flow31
                                cases flow31 with
                                | Break residual => rfl
                                | Continue d0 =>
                                  dsimp only []
                                  congr 1
                                  funext raw32
                                  congr 1
                                  funext flow33
                                  cases flow33 with
                                  | Break residual => rfl
                                  | Continue d1 =>
                                    dsimp only []

theorem success_path_iff (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (out : Data) :
    free_surface.residual.phase_data context r auxiliary curvature phase = ok (.Ok out) ↔
      SuccessPath context r auxiliary curvature phase inside out := by
  rw [source_equation context r auxiliary curvature phase inside]
  exact calculation_success context r auxiliary curvature phase inside out

theorem refusal_path_iff (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (error : Refusal) :
    free_surface.residual.phase_data context r auxiliary curvature phase = ok (.Err error) ↔
      FailurePath context r auxiliary curvature phase inside error := by
  rw [source_equation context r auxiliary curvature phase inside]
  exact calculation_refusal context r auxiliary curvature phase inside error

private theorem outerBind_total {α β : Type} (calculation : Result α) (next : α → Check β)
    (total : ∃ value, calculation = ok value)
    (following : ∀ value, ∃ reply, next value = ok reply) :
    ∃ reply, outerBind calculation next = ok reply := by
  obtain ⟨value, called⟩ := total
  simpa only [outerBind, called, bind_tc_ok] using following value

private theorem stateBind_total {α : Type}
    (calculation : Result (core.result.Result Unit Refusal × Stored)) (next : Stored → Check α)
    (total : ∃ reply, calculation = ok reply)
    (following : ∀ value, ∃ reply, next value = ok reply) :
    ∃ reply, stateBind calculation next = ok reply := by
  obtain ⟨⟨reply, state⟩, called⟩ := total
  unfold stateBind
  rw [called, bind_tc_ok]
  cases reply with
  | Err error => exact ⟨.Err error, rfl⟩
  | Ok payload => exact following state

private theorem total_of_spec {α : Type} (calculation : Result α) (post : α → Prop)
    (total : calculation ⦃ reply => post reply ⦄) : ∃ reply, calculation = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists total
  exact ⟨reply, called⟩

def SignedCheckReply (wanted : Int) (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Canonical out ∧ signedValue out = wanted
  | .Err error => error = .ArithmeticCapacity .Density ∧ capacity ≤ wanted.natAbs

theorem checked_signed_spec (calculation : Result (core.result.Result Signed Unit))
    (wanted : Int) (total : calculation ⦃ reply => SignedReply reply wanted ⦄) :
    checkedSigned calculation ⦃ reply => SignedCheckReply wanted reply ⦄ := by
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

private theorem calculation_total (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) :
    ∃ reply, phaseCalculation context r auxiliary curvature phase inside = ok reply := by
  unfold phaseCalculation
  refine resultBind_total _ _ (total_of_spec _ _ (ResidualContext.endpoint_spec context (forceWord r false phase inside) (etaWord r false phase inside) false)) ?_
  intro native0
  refine resultBind_total _ _ (total_of_spec _ _ (ResidualContext.endpoint_spec context (forceWord r true phase inside) (etaWord r true phase inside) false)) ?_
  intro native1
  refine resultBind_total _ _ (total_of_spec _ _ (checked_signed_spec _ _ (signed_subtract_spec native1 native0))) ?_
  intro difference
  refine resultBind_total _ _ (total_of_spec _ _ (checked_signed_spec _ _ (signed_scale_word_spec difference 32#u64))) ?_
  intro rate
  refine resultBind_total _ _ (total_of_spec _ _ (ResidualContext.endpoint_spec context (forceWord r false phase inside) (etaWord r false phase inside) true)) ?_
  intro target0
  refine resultBind_total _ _ (total_of_spec _ _ (ResidualContext.endpoint_spec context (forceWord r true phase inside) (etaWord r true phase inside) true)) ?_
  intro target1
  refine resultBind_total _ _ (total_of_spec _ _ (ResidualDensity.density_spec context native0 target0 rate curvature)) ?_
  intro g0
  refine resultBind_total _ _ (total_of_spec _ _ (ResidualDensity.density_spec context native1 target1 rate curvature)) ?_
  intro gEnd
  refine resultBind_total _ _ (total_of_spec _ _ (subtract_spec gEnd g0 .Density)) ?_
  intro g1
  refine outerBind_total _ _ (total_of_spec _ _ (auxiliary_spec (auxiliaryWords auxiliary false phase inside))) ?_
  intro y0
  refine outerBind_total _ _ (total_of_spec _ _ (auxiliary_spec (auxiliaryWords auxiliary true phase inside))) ?_
  intro y1
  refine resultBind_total _ _ (total_of_spec _ _ (ResidualDensity.curvature_spec context y0)) ?_
  intro curvature0
  refine stateBind_total _ _ (total_of_spec _ _ (add_scaled_spec zero curvature0 context.auxiliary_scale false .Auxiliary)) ?_
  intro ay0
  refine resultBind_total _ _ (total_of_spec _ _ (ResidualDensity.curvature_spec context y1)) ?_
  intro curvature1
  refine stateBind_total _ _ (total_of_spec _ _ (add_scaled_spec zero curvature1 context.auxiliary_scale false .Auxiliary)) ?_
  intro ay1
  refine resultBind_total _ _ (total_of_spec _ _ (subtract_spec g0 ay0 .Auxiliary)) ?_
  intro d0
  refine resultBind_total _ _ (total_of_spec _ _ (subtract_spec g1 ay1 .Auxiliary)) ?_
  intro d1
  exact ⟨_, rfl⟩

/-- Every valid real-phase helper call returns an ordinary checked reply for arbitrary raw inputs. -/
theorem phase_total (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) :
    ∃ reply, free_surface.residual.phase_data context r auxiliary curvature phase = ok reply := by
  rw [source_equation context r auxiliary curvature phase inside]
  exact calculation_total context r auxiliary curvature phase inside

theorem phase_zero_total (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored) :
    ∃ reply, free_surface.residual.phase_data context r auxiliary curvature 0#usize = ok reply :=
  phase_total context r auxiliary curvature 0#usize (by decide)

theorem phase_one_total (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored) :
    ∃ reply, free_surface.residual.phase_data context r auxiliary curvature 1#usize = ok reply :=
  phase_total context r auxiliary curvature 1#usize (by decide)

/-- The first source refusal is witnessed by its exact successful checked prefix. -/
theorem phase_refusal (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (error : Refusal)
    (actual : free_surface.residual.phase_data context r auxiliary curvature phase = ok (.Err error)) :
    FailurePath context r auxiliary curvature phase inside error :=
  (refusal_path_iff context r auxiliary curvature phase inside error).mp actual

/-- The intermediate witnesses and every actual source call for one successful phase. -/
structure PhaseCalls (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (out : Data) where
  difference : Signed
  rate : Signed
  target0 : Signed
  target1 : Signed
  densityEnd : Stored
  curvature0 : Stored
  curvature1 : Stored
  native0_call : free_surface.residual.Context.endpoint context
    (forceWord r false phase inside) (etaWord r false phase inside) false = ok (.Ok out.native0)
  native1_call : free_surface.residual.Context.endpoint context
    (forceWord r true phase inside) (etaWord r true phase inside) false = ok (.Ok out.native1)
  difference_call : checkedSigned (free_surface.residual.arithmetic.Signed.subtract out.native1 out.native0) =
    ok (.Ok difference)
  rate_call : checkedSigned (free_surface.residual.arithmetic.Signed.scale_word difference 32#u64) = ok (.Ok rate)
  target0_call : free_surface.residual.Context.endpoint context
    (forceWord r false phase inside) (etaWord r false phase inside) true = ok (.Ok target0)
  target1_call : free_surface.residual.Context.endpoint context
    (forceWord r true phase inside) (etaWord r true phase inside) true = ok (.Ok target1)
  density0_call : free_surface.residual.Context.density context out.native0 target0 rate curvature = ok (.Ok out.g0)
  densityEnd_call : free_surface.residual.Context.density context out.native1 target1 rate curvature = ok (.Ok densityEnd)
  density1_call : free_surface.residual.Polynomial.subtract densityEnd out.g0 .Density = ok (.Ok out.g1)
  y0_call : free_surface.residual.Polynomial.auxiliary (auxiliaryWords auxiliary false phase inside) = ok out.y0
  y1_call : free_surface.residual.Polynomial.auxiliary (auxiliaryWords auxiliary true phase inside) = ok out.y1
  curvature0_call : free_surface.residual.Context.curvature context out.y0 = ok (.Ok curvature0)
  ay0_call : free_surface.residual.Polynomial.add_scaled zero curvature0 context.auxiliary_scale false .Auxiliary =
    ok (.Ok (), out.ay0)
  curvature1_call : free_surface.residual.Context.curvature context out.y1 = ok (.Ok curvature1)
  ay1_call : free_surface.residual.Polynomial.add_scaled zero curvature1 context.auxiliary_scale false .Auxiliary =
    ok (.Ok (), out.ay1)
  d0_call : free_surface.residual.Polynomial.subtract out.g0 out.ay0 .Auxiliary = ok (.Ok out.d0)
  d1_call : free_surface.residual.Polynomial.subtract out.g1 out.ay1 .Auxiliary = ok (.Ok out.d1)

theorem phase_calls (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (out : Data)
    (actual : free_surface.residual.phase_data context r auxiliary curvature phase = ok (.Ok out)) :
    Nonempty (PhaseCalls context r auxiliary curvature phase inside out) := by
  have path := (success_path_iff context r auxiliary curvature phase inside out).mp actual
  rcases path with ⟨native0, native0_call, native1, native1_call, difference, difference_call,
    rate, rate_call, target0, target0_call, target1, target1_call, g0, density0_call,
    densityEnd, densityEnd_call, g1, density1_call, y0, y0_call, y1, y1_call,
    curvature0, curvature0_call, ay0, ay0_call, curvature1, curvature1_call, ay1, ay1_call,
    d0, d0_call, d1, d1_call, out_eq⟩
  subst out
  exact ⟨{
    difference := difference
    rate := rate
    target0 := target0
    target1 := target1
    densityEnd := densityEnd
    curvature0 := curvature0
    curvature1 := curvature1
    native0_call := native0_call
    native1_call := native1_call
    difference_call := difference_call
    rate_call := rate_call
    target0_call := target0_call
    target1_call := target1_call
    density0_call := density0_call
    densityEnd_call := densityEnd_call
    density1_call := density1_call
    y0_call := y0_call
    y1_call := y1_call
    curvature0_call := curvature0_call
    ay0_call := ay0_call
    curvature1_call := curvature1_call
    ay1_call := ay1_call
    d0_call := d0_call
    d1_call := d1_call }⟩

/-- A successful checked signed call preserves the successful underlying arithmetic call. -/
theorem checked_signed_source_success (calculation : Result (core.result.Result Signed Unit)) (out : Signed)
    (actual : checkedSigned calculation = ok (.Ok out)) : calculation = ok (.Ok out) := by
  cases calculation with
  | ok reply =>
    cases reply with
    | Ok value =>
      simpa only [checkedSigned, bind_tc_ok, free_surface.residual.checked,
        Result.ok.injEq, core.result.Result.Ok.injEq] using actual
    | Err error =>
      simp [checkedSigned, free_surface.residual.checked] at actual
  | fail error => simp only [checkedSigned, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [checkedSigned, bind_tc_div, reduceCtorEq] at actual

private theorem scaled_polynomial_success (input out : Stored) (factor : Natural) (stage : Stage)
    (actual : free_surface.residual.Polynomial.add_scaled zero input factor false stage = ok (.Ok (), out))
    (d : Denominator) : rational out d = (natValue factor : ℚ) • rational input d := by
  have value := add_scaled_rational_success zero input out factor false stage d actual
  simpa only [Bool.false_eq_true, ↓reduceIte, zero_rational, zero_add] using value

/-- The source table has twelve coefficients; this says nothing about independent continuum tails. -/
theorem stored_degree (p : Stored) (d : Denominator) : (rational p d).natDegree ≤ 11 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i after
  rw [rational_coefficient, coefficient_outside p i (by omega)]
  simp

open Navier.Semantics.FreeSurfaceSourcePolynomialResidualSlab

/-- Physical phase identities retain the source witnesses instead of accepting a represented density. -/
structure PhaseSourceFacts (context : Context) (r : Reconstruction)
    (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (out : Data) (d : Denominator)
    (calls : PhaseCalls context r auxiliary curvature phase inside out) : Prop where
  native0_value : (signedValue out.native0 : ℚ) / natValue context.native_denominator =
    nativeEndpoint r false ⟨phase.val, inside⟩
  native1_value : (signedValue out.native1 : ℚ) / natValue context.native_denominator =
    nativeEndpoint r true ⟨phase.val, inside⟩
  rate_value : (signedValue calls.rate : ℚ) / natValue context.native_denominator =
    nativeRate r ⟨phase.val, inside⟩
  density0_value : rational out.g0 d = densityRat r k false ⟨phase.val, inside⟩
  density1_value : rational out.g1 d =
    densityRat r k true ⟨phase.val, inside⟩ - densityRat r k false ⟨phase.val, inside⟩
  y0_value : rational out.y0 auxiliaryDenominator = wordsPolynomial (auxiliaryWords auxiliary false phase inside)
  y1_value : rational out.y1 auxiliaryDenominator = wordsPolynomial (auxiliaryWords auxiliary true phase inside)
  y0_coefficients : ∀ i, coefficient out.y0 i = wordsCoefficient (auxiliaryWords auxiliary false phase inside) i
  y1_coefficients : ∀ i, coefficient out.y1 i = wordsCoefficient (auxiliaryWords auxiliary true phase inside) i
  y0_degree : (rational out.y0 auxiliaryDenominator).natDegree ≤ 7
  y1_degree : (rational out.y1 auxiliaryDenominator).natDegree ≤ 7
  ay0_value : rational out.ay0 d =
    alphaRat r k • curvatureRat (depthSquareRat r k) (rational out.y0 auxiliaryDenominator)
  ay1_value : rational out.ay1 d =
    alphaRat r k • curvatureRat (depthSquareRat r k) (rational out.y1 auxiliaryDenominator)
  d0_value : rational out.d0 d = rational out.g0 d - rational out.ay0 d
  d1_value : rational out.d1 d = rational out.g1 d - rational out.ay1 d
  density1_coefficients : ∀ i, coefficient out.g1 i = coefficient calls.densityEnd i - coefficient out.g0 i
  d0_coefficients : ∀ i, coefficient out.d0 i = coefficient out.g0 i - coefficient out.ay0 i
  d1_coefficients : ∀ i, coefficient out.d1 i = coefficient out.g1 i - coefficient out.ay1 i

private def densitySourceCalls0 (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (out : Data)
    (calls : PhaseCalls context r auxiliary curvature phase inside out) :
    ResidualDensity.DensitySourceCalls context r false ⟨phase.val, inside⟩ curvature out.g0 where
  native0 := out.native0
  native1 := out.native1
  target := calls.target0
  difference := calls.difference
  rate := calls.rate
  native0_call := calls.native0_call
  native1_call := calls.native1_call
  target_call := calls.target0_call
  difference_call := checked_signed_source_success _ _ calls.difference_call
  rate_call := checked_signed_source_success _ _ calls.rate_call
  density_call := calls.density0_call

private def densitySourceCalls1 (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (out : Data)
    (calls : PhaseCalls context r auxiliary curvature phase inside out) :
    ResidualDensity.DensitySourceCalls context r true ⟨phase.val, inside⟩ curvature calls.densityEnd where
  native0 := out.native0
  native1 := out.native1
  target := calls.target1
  difference := calls.difference
  rate := calls.rate
  native0_call := calls.native0_call
  native1_call := calls.native1_call
  target_call := calls.target1_call
  difference_call := checked_signed_source_success _ _ calls.difference_call
  rate_call := checked_signed_source_success _ _ calls.rate_call
  density_call := calls.densityEnd_call

/-- All physical data come from the actual constructor, chart curvature and phase call.
The factor32 in the native rate is the fixed physical1/32 step, not a second time integral. -/
theorem phase_source_success (receipt : free_surface.CellReceipt) (m : Std.U64)
    (context : Context) (k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
    (same_mode : waveSquareRat k = (m.val : ℚ)) (positive : 0 < m.val)
    (auxiliary : Auxiliary) (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (out : Data)
    (constructed : free_surface.residual.Context.new receipt m = ok (.Ok context))
    (actual_curvature : free_surface.residual.Context.curvature context context.chart = ok (.Ok curvature))
    (actual : free_surface.residual.phase_data context receipt.reconstruction auxiliary curvature phase = ok (.Ok out)) :
    let meaning := ResidualContext.context_new_meaning receipt m context constructed
    ∃ calls : PhaseCalls context receipt.reconstruction auxiliary curvature phase inside out,
      PhaseSourceFacts context receipt.reconstruction k auxiliary curvature phase inside out
        (ResidualDensity.sourceDensityDenominator meaning positive) calls := by
  obtain ⟨calls⟩ := phase_calls context receipt.reconstruction auxiliary curvature phase inside out actual
  let first := densitySourceCalls0 context receipt.reconstruction auxiliary curvature phase inside out calls
  let last := densitySourceCalls1 context receipt.reconstruction auxiliary curvature phase inside out calls
  let meaning := ResidualContext.context_new_meaning receipt m context constructed
  let d := ResidualDensity.sourceDensityDenominator meaning positive
  have density0 := ResidualDensity.density_source_success receipt m context k same_mode positive
    false ⟨phase.val, inside⟩ curvature out.g0 constructed actual_curvature first
  have densityEnd := ResidualDensity.density_source_success receipt m context k same_mode positive
    true ⟨phase.val, inside⟩ curvature calls.densityEnd constructed actual_curvature last
  have density1 := subtract_rational_success calls.densityEnd out.g0 out.g1 .Density d calls.density1_call
  rw [densityEnd, density0] at density1
  have y0 := auxiliary_spec (auxiliaryWords auxiliary false phase inside)
  rw [calls.y0_call, spec_ok] at y0
  have y1 := auxiliary_spec (auxiliaryWords auxiliary true phase inside)
  rw [calls.y1_call, spec_ok] at y1
  have ay0 := scaled_polynomial_success calls.curvature0 out.ay0 context.auxiliary_scale .Auxiliary calls.ay0_call d
  have ay1 := scaled_polynomial_success calls.curvature1 out.ay1 context.auxiliary_scale .Auxiliary calls.ay1_call d
  have curvature0 := ResidualDensity.auxiliary_curvature_source_success receipt m context k same_mode positive
    out.y0 calls.curvature0 constructed calls.curvature0_call
  have curvature1 := ResidualDensity.auxiliary_curvature_source_success receipt m context k same_mode positive
    out.y1 calls.curvature1 constructed calls.curvature1_call
  rw [curvature0] at ay0
  rw [curvature1] at ay1
  refine ⟨calls, {
    native0_value := ResidualContext.endpoint_source_success receipt m context false ⟨phase.val, inside⟩
      out.native0 constructed calls.native0_call
    native1_value := ResidualContext.endpoint_source_success receipt m context true ⟨phase.val, inside⟩
      out.native1 constructed calls.native1_call
    rate_value := ResidualDensity.native_rate_source_success receipt m context false ⟨phase.val, inside⟩
      curvature out.g0 constructed first
    density0_value := density0
    density1_value := density1
    y0_value := auxiliary_rational _ _ y0.2
    y1_value := auxiliary_rational _ _ y1.2
    y0_coefficients := y0.2
    y1_coefficients := y1.2
    y0_degree := auxiliary_rational_degree _ _ y0.2 auxiliaryDenominator
    y1_degree := auxiliary_rational_degree _ _ y1.2 auxiliaryDenominator
    ay0_value := ay0
    ay1_value := ay1
    d0_value := subtract_rational_success out.g0 out.ay0 out.d0 .Auxiliary d calls.d0_call
    d1_value := subtract_rational_success out.g1 out.ay1 out.d1 .Auxiliary d calls.d1_call
    density1_coefficients := (subtract_success_contract _ _ _ .Density calls.density1_call).2
    d0_coefficients := (subtract_success_contract _ _ _ .Auxiliary calls.d0_call).2
    d1_coefficients := (subtract_success_contract _ _ _ .Auxiliary calls.d1_call).2 }⟩

/-- Successful raw assembly is meaningful even for contexts not produced by Context.new. -/
structure RawSuccessFacts (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (out : Data)
    (calls : PhaseCalls context r auxiliary curvature phase inside out) : Prop where
  native_values : signedValue out.native0 =
      ResidualContext.endpointNumerator context (forceWord r false phase inside) (etaWord r false phase inside) false ∧
    signedValue out.native1 =
      ResidualContext.endpointNumerator context (forceWord r true phase inside) (etaWord r true phase inside) false
  target_values : signedValue calls.target0 =
      ResidualContext.endpointNumerator context (forceWord r false phase inside) (etaWord r false phase inside) true ∧
    signedValue calls.target1 =
      ResidualContext.endpointNumerator context (forceWord r true phase inside) (etaWord r true phase inside) true
  rate_value : signedValue calls.rate = 32 * (signedValue out.native1 - signedValue out.native0)
  native_canonical : Canonical out.native0 ∧ Canonical out.native1
  polynomials_canonical : AllCanonical out.g0 ∧ AllCanonical out.g1 ∧ AllCanonical out.y0 ∧ AllCanonical out.y1 ∧
    AllCanonical out.ay0 ∧ AllCanonical out.ay1 ∧ AllCanonical out.d0 ∧ AllCanonical out.d1
  density_values : ∀ d, rational out.g0 d =
      ResidualDensity.densityExpression context out.native0 calls.target0 calls.rate curvature d ∧
    rational out.g1 d =
      ResidualDensity.densityExpression context out.native1 calls.target1 calls.rate curvature d -
        ResidualDensity.densityExpression context out.native0 calls.target0 calls.rate curvature d
  y0_coefficients : ∀ i, coefficient out.y0 i = wordsCoefficient (auxiliaryWords auxiliary false phase inside) i
  y1_coefficients : ∀ i, coefficient out.y1 i = wordsCoefficient (auxiliaryWords auxiliary true phase inside) i
  y0_value : rational out.y0 auxiliaryDenominator = wordsPolynomial (auxiliaryWords auxiliary false phase inside)
  y1_value : rational out.y1 auxiliaryDenominator = wordsPolynomial (auxiliaryWords auxiliary true phase inside)
  y0_degree : (rational out.y0 auxiliaryDenominator).natDegree ≤ 7
  y1_degree : (rational out.y1 auxiliaryDenominator).natDegree ≤ 7
  curvature_values : ∀ d, rational out.ay0 d = (natValue context.auxiliary_scale : ℚ) •
      ResidualDensity.curvatureExpression context (rational out.y0 d) ∧
    rational out.ay1 d = (natValue context.auxiliary_scale : ℚ) •
      ResidualDensity.curvatureExpression context (rational out.y1 d)
  defect_values : ∀ d, rational out.d0 d = rational out.g0 d - rational out.ay0 d ∧
    rational out.d1 d = rational out.g1 d - rational out.ay1 d
  density1_coefficients : ∀ i, coefficient out.g1 i = coefficient calls.densityEnd i - coefficient out.g0 i
  d0_coefficients : ∀ i, coefficient out.d0 i = coefficient out.g0 i - coefficient out.ay0 i
  d1_coefficients : ∀ i, coefficient out.d1 i = coefficient out.g1 i - coefficient out.ay1 i

/-- Arbitrary successful raw inputs yield exact source endpoint, rate and full-polynomial facts. -/
theorem phase_success (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (out : Data)
    (actual : free_surface.residual.phase_data context r auxiliary curvature phase = ok (.Ok out)) :
    ∃ calls : PhaseCalls context r auxiliary curvature phase inside out,
      RawSuccessFacts context r auxiliary curvature phase inside out calls := by
  obtain ⟨calls⟩ := phase_calls context r auxiliary curvature phase inside out actual
  have native0 := ResidualContext.endpoint_success context _ _ false out.native0 calls.native0_call
  have native1 := ResidualContext.endpoint_success context _ _ false out.native1 calls.native1_call
  have target0 := ResidualContext.endpoint_success context _ _ true calls.target0 calls.target0_call
  have target1 := ResidualContext.endpoint_success context _ _ true calls.target1 calls.target1_call
  have difference := signed_subtract_spec out.native1 out.native0
  rw [checked_signed_source_success _ _ calls.difference_call, spec_ok] at difference
  change Canonical calls.difference ∧ signedValue calls.difference = signedValue out.native1 - signedValue out.native0 at difference
  have rate := signed_scale_word_spec calls.difference 32#u64
  rw [checked_signed_source_success _ _ calls.rate_call, spec_ok] at rate
  change Canonical calls.rate ∧ signedValue calls.rate = signedValue calls.difference * 32 at rate
  have rate_value : signedValue calls.rate = 32 * (signedValue out.native1 - signedValue out.native0) := by
    rw [rate.2, difference.2]
    ring
  have density0 := ResidualDensity.density_success context out.native0 calls.target0 calls.rate curvature out.g0 calls.density0_call
  have densityEnd := ResidualDensity.density_success context out.native1 calls.target1 calls.rate curvature calls.densityEnd calls.densityEnd_call
  have density1 := subtract_success_contract calls.densityEnd out.g0 out.g1 .Density calls.density1_call
  have y0 := auxiliary_spec (auxiliaryWords auxiliary false phase inside)
  rw [calls.y0_call, spec_ok] at y0
  have y1 := auxiliary_spec (auxiliaryWords auxiliary true phase inside)
  rw [calls.y1_call, spec_ok] at y1
  have curvature0 := ResidualDensity.curvature_success context out.y0 calls.curvature0 calls.curvature0_call
  have curvature1 := ResidualDensity.curvature_success context out.y1 calls.curvature1 calls.curvature1_call
  have ay0 := prefix_complete zero calls.curvature0 context.auxiliary_scale false out.ay0
    (add_scaled_success_contract zero calls.curvature0 out.ay0 context.auxiliary_scale false .Auxiliary calls.ay0_call)
  have ay1 := prefix_complete zero calls.curvature1 context.auxiliary_scale false out.ay1
    (add_scaled_success_contract zero calls.curvature1 out.ay1 context.auxiliary_scale false .Auxiliary calls.ay1_call)
  have d0 := subtract_success_contract out.g0 out.ay0 out.d0 .Auxiliary calls.d0_call
  have d1 := subtract_success_contract out.g1 out.ay1 out.d1 .Auxiliary calls.d1_call
  refine ⟨calls, {
    native_values := ⟨native0.2, native1.2⟩
    target_values := ⟨target0.2, target1.2⟩
    rate_value := rate_value
    native_canonical := ⟨native0.1, native1.1⟩
    polynomials_canonical := ⟨density0.1, density1.1, y0.1, y1.1, ay0.1, ay1.1, d0.1, d1.1⟩
    density_values := ?_
    y0_coefficients := y0.2
    y1_coefficients := y1.2
    y0_value := auxiliary_rational _ _ y0.2
    y1_value := auxiliary_rational _ _ y1.2
    y0_degree := auxiliary_rational_degree _ _ y0.2 auxiliaryDenominator
    y1_degree := auxiliary_rational_degree _ _ y1.2 auxiliaryDenominator
    curvature_values := ?_
    defect_values := ?_
    density1_coefficients := density1.2
    d0_coefficients := d0.2
    d1_coefficients := d1.2 }⟩
  · intro d
    refine ⟨density0.2 d, ?_⟩
    have value := subtract_rational_success calls.densityEnd out.g0 out.g1 .Density d calls.density1_call
    rw [densityEnd.2 d, density0.2 d] at value
    exact value
  · intro d
    have first := scaled_polynomial_success calls.curvature0 out.ay0 context.auxiliary_scale .Auxiliary calls.ay0_call d
    have last := scaled_polynomial_success calls.curvature1 out.ay1 context.auxiliary_scale .Auxiliary calls.ay1_call d
    rw [curvature0.2 d] at first
    rw [curvature1.2 d] at last
    exact ⟨first, last⟩
  · intro d
    exact ⟨subtract_rational_success out.g0 out.ay0 out.d0 .Auxiliary d calls.d0_call,
      subtract_rational_success out.g1 out.ay1 out.d1 .Auxiliary d calls.d1_call⟩

/-- Raw checked replies retain ordinary refusals and exact successful source mathematics. -/
def PhaseReply (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) (reply : core.result.Result Data Refusal) : Prop :=
  match reply with
  | .Ok out => ∃ calls : PhaseCalls context r auxiliary curvature phase inside out,
      RawSuccessFacts context r auxiliary curvature phase inside out calls
  | .Err error => FailurePath context r auxiliary curvature phase inside error

theorem phase_spec (context : Context) (r : Reconstruction) (auxiliary : Auxiliary) (curvature : Stored)
    (phase : Std.Usize) (inside : phase.val < 2) :
    free_surface.residual.phase_data context r auxiliary curvature phase
      ⦃ reply => PhaseReply context r auxiliary curvature phase inside reply ⦄ := by
  obtain ⟨reply, called⟩ := phase_total context r auxiliary curvature phase inside
  rw [called, spec_ok]
  cases reply with
  | Ok out => exact phase_success context r auxiliary curvature phase inside out called
  | Err error => exact phase_refusal context r auxiliary curvature phase inside error called

/-- These are the only ordinary error stages emitted by a valid raw phase call. -/
def AllowedRefusal (error : Refusal) : Prop :=
  error = .ArithmeticCapacity .Density ∨ error = .ArithmeticCapacity .Primitive ∨
    error = .ArithmeticCapacity .Curvature ∨ error = .ArithmeticCapacity .Auxiliary

private theorem allowed_density {error : Refusal} (meaning : error = .ArithmeticCapacity .Density) :
    AllowedRefusal error := Or.inl meaning

private theorem allowed_auxiliary {error : Refusal} (meaning : error = .ArithmeticCapacity .Auxiliary) :
    AllowedRefusal error := Or.inr (Or.inr (Or.inr meaning))

private theorem allowed_curvature {error : Refusal}
    (meaning : error = .ArithmeticCapacity .Primitive ∨ error = .ArithmeticCapacity .Curvature) :
    AllowedRefusal error := by
  rcases meaning with primitive | curvature
  · exact Or.inr (Or.inl primitive)
  · exact Or.inr (Or.inr (Or.inl curvature))

private theorem endpoint_error (context : Context) (force eta : Std.U64) (target : Bool) (error : Refusal)
    (actual : free_surface.residual.Context.endpoint context force eta target = ok (.Err error)) :
    error = .ArithmeticCapacity .Density := by
  have meaning := ResidualContext.endpoint_spec context force eta target
  rw [actual, spec_ok] at meaning
  exact meaning.1

private theorem checked_signed_error (calculation : Result (core.result.Result Signed Unit)) (error : Refusal)
    (actual : checkedSigned calculation = ok (.Err error)) : error = .ArithmeticCapacity .Density := by
  cases calculation with
  | ok reply =>
    cases reply with
    | Ok value => simp [checkedSigned, free_surface.residual.checked] at actual
    | Err refused =>
      have same : free_surface.residual.Refusal.ArithmeticCapacity .Density = error := by
        simpa only [checkedSigned, bind_tc_ok, free_surface.residual.checked,
          Result.ok.injEq, core.result.Result.Err.injEq] using actual
      exact same.symm
  | fail failure => simp only [checkedSigned, bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [checkedSigned, bind_tc_div, reduceCtorEq] at actual

private theorem density_error (context : Context) (native target rate : Signed) (curvature : Stored) (error : Refusal)
    (actual : free_surface.residual.Context.density context native target rate curvature = ok (.Err error)) :
    error = .ArithmeticCapacity .Density := by
  have meaning := ResidualDensity.density_spec context native target rate curvature
  simpa only [actual, spec_ok, ResidualDensity.DensityReply] using meaning

private theorem polynomial_error (initial other : Stored) (stage : Stage) (error : Refusal)
    (actual : free_surface.residual.Polynomial.subtract initial other stage = ok (.Err error)) :
    error = .ArithmeticCapacity stage := by
  have meaning := subtract_spec initial other stage
  rw [actual, spec_ok] at meaning
  exact meaning.1

private theorem curvature_error (context : Context) (input : Stored) (error : Refusal)
    (actual : free_surface.residual.Context.curvature context input = ok (.Err error)) :
    error = .ArithmeticCapacity .Primitive ∨ error = .ArithmeticCapacity .Curvature := by
  have meaning := ResidualDensity.curvature_spec context input
  simpa only [actual, spec_ok, ResidualDensity.CurvatureReply] using meaning

private theorem scaled_error (initial other : Stored) (factor : Natural) (subtract : Bool)
    (stage : Stage) (intermediate : Stored) (error : Refusal)
    (actual : free_surface.residual.Polynomial.add_scaled initial other factor subtract stage =
      ok (.Err error, intermediate)) : error = .ArithmeticCapacity stage := by
  have meaning := add_scaled_spec initial other factor subtract stage
  rw [actual, spec_ok] at meaning
  exact meaning.1

/-- Source call order and the retained helper contracts rule out unrelated inner refusals. -/
theorem phase_refusal_stages (context : Context) (r : Reconstruction) (auxiliary : Auxiliary)
    (curvature : Stored) (phase : Std.Usize) (inside : phase.val < 2) (error : Refusal)
    (actual : free_surface.residual.phase_data context r auxiliary curvature phase = ok (.Err error)) :
    AllowedRefusal error := by
  have trace := phase_refusal context r auxiliary curvature phase inside error actual
  rcases trace with failed | ⟨native0, native0_call, trace⟩
  · exact allowed_density (endpoint_error context (forceWord r false phase inside) (etaWord r false phase inside) false error failed)
  rcases trace with failed | ⟨native1, native1_call, trace⟩
  · exact allowed_density (endpoint_error context (forceWord r true phase inside) (etaWord r true phase inside) false error failed)
  rcases trace with failed | ⟨difference, difference_call, trace⟩
  · exact allowed_density (checked_signed_error _ error failed)
  rcases trace with failed | ⟨rate, rate_call, trace⟩
  · exact allowed_density (checked_signed_error _ error failed)
  rcases trace with failed | ⟨target0, target0_call, trace⟩
  · exact allowed_density (endpoint_error context (forceWord r false phase inside) (etaWord r false phase inside) true error failed)
  rcases trace with failed | ⟨target1, target1_call, trace⟩
  · exact allowed_density (endpoint_error context (forceWord r true phase inside) (etaWord r true phase inside) true error failed)
  rcases trace with failed | ⟨g0, g0_call, trace⟩
  · exact allowed_density (density_error context native0 target0 rate curvature error failed)
  rcases trace with failed | ⟨gEnd, gEnd_call, trace⟩
  · exact allowed_density (density_error context native1 target1 rate curvature error failed)
  rcases trace with failed | ⟨g1, g1_call, trace⟩
  · exact allowed_density (polynomial_error gEnd g0 .Density error failed)
  rcases trace with ⟨y0, y0_call, trace⟩
  rcases trace with ⟨y1, y1_call, trace⟩
  rcases trace with failed | ⟨curvature0, curvature0_call, trace⟩
  · exact allowed_curvature (curvature_error context y0 error failed)
  rcases trace with failed | ⟨ay0, ay0_call, trace⟩
  · rcases failed with ⟨intermediate, failed⟩
    exact allowed_auxiliary (scaled_error zero curvature0 context.auxiliary_scale false .Auxiliary intermediate error failed)
  rcases trace with failed | ⟨curvature1, curvature1_call, trace⟩
  · exact allowed_curvature (curvature_error context y1 error failed)
  rcases trace with failed | ⟨ay1, ay1_call, trace⟩
  · rcases failed with ⟨intermediate, failed⟩
    exact allowed_auxiliary (scaled_error zero curvature1 context.auxiliary_scale false .Auxiliary intermediate error failed)
  rcases trace with failed | ⟨d0, d0_call, trace⟩
  · exact allowed_auxiliary (polynomial_error g0 ay0 .Auxiliary error failed)
  rcases trace with failed | ⟨d1, d1_call, trace⟩
  · exact allowed_auxiliary (polynomial_error g1 ay1 .Auxiliary error failed)
  exact False.elim trace

end
end Navier.FreeSurface.ResidualPhase
