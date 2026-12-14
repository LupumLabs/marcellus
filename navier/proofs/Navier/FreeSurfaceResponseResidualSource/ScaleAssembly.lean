import Navier.FreeSurfaceResponseResidualSource.MomentGram

/-! The actual Scale branch accumulates one signed moment and advances one of
eighteen channel visits. Its sign-bit guard remains a real refusal. Canonical
zero and nonnegative denotation are separate invariants. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)

namespace Navier.FreeSurfaceResponseResidualSource.ScaleAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
abbrev Receipt := free_surface.response.Receipt
abbrev Medium := arithmetic.Integer 128#usize
abbrev Large := arithmetic.Integer 160#usize

def Canonical {N : Usize} (value : arithmetic.Integer N) : Prop :=
  denote value.magnitude = 0 → value.negative = false

theorem canonical_nonnegative_sign {N : Usize} (value : arithmetic.Integer N)
    (canonical : Canonical value) (nonnegative : 0 ≤ SignedArithmetic.denote value) :
    value.negative = false := by
  cases sign : value.negative with
  | false => rfl
  | true =>
    have zero : denote value.magnitude = 0 := by
      change 0 ≤ (if value.negative then -(denote value.magnitude : ℤ)
        else (denote value.magnitude : ℤ)) at nonnegative
      rw [if_pos sign] at nonnegative
      omega
    have normalized := canonical zero
    rw [sign] at normalized
    contradiction

theorem false_sign_nonnegative {N : Usize} (value : arithmetic.Integer N)
    (sign : value.negative = false) : 0 ≤ SignedArithmetic.denote value := by
  change 0 ≤ (if value.negative then -(denote value.magnitude : ℤ)
    else (denote value.magnitude : ℤ))
  rw [sign]
  simp

private def finishSigned {N : Usize}
    (returned : core.result.Result (reference.Register N) arithmetic.Capacity) (negative : Bool) :
    Result (core.result.Result (arithmetic.Integer N) arithmetic.Capacity) := do
  let flow ← core.result.Result.Insts.CoreOpsTry.branch returned
  match flow with
  | .Continue magnitude =>
    let value ← arithmetic.Integer.signed magnitude negative
    ok (.Ok value)
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (arithmetic.Integer N) (core.convert.FromSame arithmetic.Capacity) residual

set_option backward.isDefEq.respectTransparency false in
private theorem finish_canonical {N : Usize}
    (returned : core.result.Result (reference.Register N) arithmetic.Capacity) (negative : Bool) :
    finishSigned returned negative ⦃ output =>
      SignedArithmetic.Meaning (fun value : arithmetic.Integer N => Canonical value) output ⦄ := by
  cases result_eq : returned with
  | Err _ =>
    simp [finishSigned, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      SignedArithmetic.Meaning]
  | Ok magnitude =>
    obtain ⟨output, called, _, same, normalized⟩ := spec_imp_exists
      (SignedArithmetic.signed_value magnitude negative)
    change (do
      let output ← arithmetic.Integer.signed magnitude negative
      ok (core.result.Result.Ok output)) ⦃ returned => SignedArithmetic.Meaning Canonical returned ⦄
    rw [called, bind_tc_ok, spec_ok]
    intro zero
    apply normalized
    simpa only [same] using zero

private theorem subtract_canonical {N : Usize} (left right : reference.Register N) (negative : Bool) :
    (do
      let returned ← arithmetic.subtract left right
      finishSigned returned negative) ⦃ output => SignedArithmetic.Meaning Canonical output ⦄ := by
  obtain ⟨returned, called, _⟩ := spec_imp_exists (SignedArithmetic.unsigned_subtract_spec left right)
  rw [called, bind_tc_ok]
  exact finish_canonical returned negative

/-- Every successful actual add normalizes zero, independently of its signs. -/
theorem add_canonical_spec {N : Usize} (left right : arithmetic.Integer N) :
    arithmetic.Integer.add left right ⦃ returned => SignedArithmetic.Meaning Canonical returned ⦄ := by
  unfold arithmetic.Integer.add
  by_cases same : left.negative = right.negative
  · rw [if_pos same]
    obtain ⟨returned, called, _⟩ := spec_imp_exists (RegisterOps.add_spec left.magnitude right.magnitude)
    rw [called, bind_tc_ok]
    exact finish_canonical returned left.negative
  · rw [if_neg same]
    obtain ⟨order, called, _⟩ := spec_imp_exists (RegisterOps.compare_spec left.magnitude right.magnitude)
    rw [called, bind_tc_ok]
    cases order with
    | lt =>
      change (do
        let returned ← arithmetic.subtract right.magnitude left.magnitude
        finishSigned returned right.negative) ⦃ output => SignedArithmetic.Meaning Canonical output ⦄
      exact subtract_canonical right.magnitude left.magnitude right.negative
    | eq =>
      change (do
        let returned ← arithmetic.subtract left.magnitude right.magnitude
        finishSigned returned left.negative) ⦃ output => SignedArithmetic.Meaning Canonical output ⦄
      exact subtract_canonical left.magnitude right.magnitude left.negative
    | gt =>
      change (do
        let returned ← arithmetic.subtract left.magnitude right.magnitude
        finishSigned returned left.negative) ⦃ output => SignedArithmetic.Meaning Canonical output ⦄
      exact subtract_canonical left.magnitude right.magnitude left.negative

theorem add_spec {N : Usize} (left right : arithmetic.Integer N) :
    arithmetic.Integer.add left right ⦃ returned => SignedArithmetic.Meaning (fun output =>
      SignedArithmetic.denote output = SignedArithmetic.denote left + SignedArithmetic.denote right ∧
      Canonical output) returned ⦄ := by
  obtain ⟨returned, called, equation⟩ := spec_imp_exists (SignedArithmetic.add_spec left right)
  have normalized := add_canonical_spec left right
  rw [called, spec_ok] at normalized
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output => exact ⟨equation, normalized⟩

theorem scale_spec {N R : Usize} (O : Usize) (input : arithmetic.Integer N)
    (factor : reference.Register R) :
    arithmetic.Integer.scale O input factor ⦃ returned => SignedArithmetic.Meaning (fun output =>
      SignedArithmetic.denote output = SignedArithmetic.denote input * (denote factor : ℤ) ∧
      Canonical output) returned ⦄ := by
  obtain ⟨returned, called, equation⟩ := spec_imp_exists (SignedArithmetic.scale_spec O input factor)
  have normalized : arithmetic.Integer.scale O input factor
      ⦃ output => SignedArithmetic.Meaning Canonical output ⦄ := by
    obtain ⟨product, product_call, _⟩ := spec_imp_exists
      (RegisterProduct.multiply_spec O input.magnitude factor)
    rw [arithmetic.Integer.scale, product_call, bind_tc_ok]
    exact finish_canonical product input.negative
  rw [called, spec_ok] at normalized
  rw [called, spec_ok]
  cases returned with
  | Err _ => trivial
  | Ok output => exact ⟨equation, normalized⟩

def arrayAt {T : Type} {N : Usize} (values : Array T N) (index : Fin N.val) : T :=
  values.val[index.val]'(by rw [values.property]; exact index.isLt)

theorem array_read {T : Type} {N : Usize} (values : Array T N) (index : Usize)
    (inside : index.val < N.val) :
    Array.index_usize values index = ok (arrayAt values ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists (Array.index_usize_spec values index (by simpa using inside))
  have equal : read = arrayAt values ⟨index.val, inside⟩ := same
  simpa only [equal] using called

def moment (workspace : Workspace) (channel : Usize) (bound : channel.val < 3) : Medium :=
  arrayAt workspace.moments ⟨channel.val, bound⟩

def charge (workspace : Workspace) (channel : Usize) (bound : channel.val < 3) : Large :=
  arrayAt workspace.charges ⟨channel.val, bound⟩

theorem moment_read (workspace : Workspace) (channel : Usize) (bound : channel.val < 3) :
    Array.index_usize workspace.moments channel = ok (moment workspace channel bound) :=
  array_read workspace.moments channel bound

theorem charge_read (workspace : Workspace) (channel : Usize) (bound : channel.val < 3) :
    Array.index_usize workspace.charges channel = ok (charge workspace channel bound) :=
  array_read workspace.charges channel bound

def factorValue (workspace : Workspace) (channel : Usize) : Nat :=
  if channel = 0#usize then denote workspace.factors.charge_p
  else if channel = 1#usize then denote workspace.factors.charge_t
  else denote workspace.factors.charge_k

theorem component_spec (workspace : Workspace) (channel : Usize) (bound : channel.val < 3) :
    scale_component workspace channel ⦃ returned => SignedArithmetic.Meaning (fun output =>
      SignedArithmetic.denote output = SignedArithmetic.denote (moment workspace channel bound) *
        (factorValue workspace channel : ℤ) ∧ Canonical output) returned ⦄ := by
  have cases : channel = 0#usize ∨ channel = 1#usize ∨ channel = 2#usize := by scalar_tac
  rcases cases with zero | one | two
  · subst channel
    rw [scale_component, if_pos rfl, moment_read workspace 0#usize (by decide), bind_tc_ok]
    simpa [factorValue] using scale_spec 160#usize (moment workspace 0#usize bound) workspace.factors.charge_p
  · subst channel
    rw [scale_component, if_neg (by decide : (1#usize : Usize) ≠ 0#usize), if_pos rfl,
      moment_read workspace 1#usize (by decide), bind_tc_ok]
    simpa [factorValue] using scale_spec 160#usize (moment workspace 1#usize bound) workspace.factors.charge_t
  · subst channel
    rw [scale_component, if_neg (by decide : (2#usize : Usize) ≠ 0#usize),
      if_neg (by decide : (2#usize : Usize) ≠ 1#usize), moment_read workspace 2#usize (by decide), bind_tc_ok]
    simpa [factorValue] using scale_spec 160#usize (moment workspace 2#usize bound) workspace.factors.charge_k

structure CursorValid (state : State) : Prop where
  index : state.index.val < 3
  mode_phase : state.mode_phase.val < 6

def zeroMoments : Array Medium 3#usize := Array.repeat 3#usize (arithmetic.Integer.ZERO 128#usize)

def nextStage (visit : Nat) : ResidualStage :=
  if visit = 6 then .Combine else if visit % 2 = 0 then .ModeFactors else .Reconstruction

def Frame (before after : State) : Prop :=
  after = { before with
    workspace := {before.workspace with moments := after.workspace.moments, charges := after.workspace.charges}
    stage := after.stage
    mode_phase := after.mode_phase
    index := after.index
    completed_batches := after.completed_batches }

structure Cursor (before after : State) : Prop where
  index : after.index.val = if before.index.val+1 = 3 then 0 else before.index.val+1
  mode_phase : after.mode_phase.val =
    if before.index.val+1 = 3 then before.mode_phase.val+1 else before.mode_phase.val
  stage : after.stage = if before.index.val+1 = 3 then nextStage (before.mode_phase.val+1) else .Scale
  moments : after.workspace.moments = if before.index.val+1 = 3 then zeroMoments else before.workspace.moments

structure Advanced (before : State) (valid : CursorValid before) (after : State) : Prop where
  frame : Frame before after
  batches : after.completed_batches.val = before.completed_batches.val+1
  nonnegative_bit : (moment before.workspace before.index valid.index).negative = false
  accumulation : ∃ scaled value,
    scale_component before.workspace before.index = ok (.Ok scaled) ∧
    arithmetic.Integer.add (charge before.workspace before.index valid.index) scaled = ok (.Ok value) ∧
    after.workspace.charges = before.workspace.charges.set before.index value ∧
    SignedArithmetic.denote value = SignedArithmetic.denote (charge before.workspace before.index valid.index) +
      SignedArithmetic.denote (moment before.workspace before.index valid.index) *
        (factorValue before.workspace before.index : ℤ) ∧ Canonical value
  cursor : Cursor before after

def StepMeaning (before : State) (valid : CursorValid before)
    (returned : core.result.Result Unit ResidualTerminal × State) : Prop :=
  match returned.1 with
  | .Err refusal => returned.2 = before ∧
    ((refusal = .ArithmeticInvariant .Scale ∧
        (moment before.workspace before.index valid.index).negative = true) ∨
      (refusal = .ArithmeticCapacity .Scale ∧
        (moment before.workspace before.index valid.index).negative = false))
  | .Ok _ => Advanced before valid returned.2

set_option backward.isDefEq.respectTransparency false in
theorem step_spec (receipt : Receipt) (state : State) (valid : CursorValid state)
    (stage : state.stage = .Scale) (counter : state.completed_batches.val < 18446744073709551615) :
    step receipt state ⦃ returned => StepMeaning state valid returned ⦄ := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec state.mode_phase (y := 2#usize) (by decide))
  simp only [step, mode_call, bind_tc_ok, phase_call, stage,
    moment_read state.workspace state.index valid.index]
  change (do
    if (moment state.workspace state.index valid.index).negative then _ else _) ⦃ _ ⦄
  cases sign : (moment state.workspace state.index valid.index).negative with
  | true =>
    simp [StepMeaning, sign]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨scaled, scaled_call, scaled_meaning⟩ := spec_imp_exists
      (component_spec state.workspace state.index valid.index)
    rw [scaled_call, bind_tc_ok]
    cases scaled with
    | Err capacity =>
      simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        StepMeaning, sign]
    | Ok scaled =>
      simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      rw [charge_read state.workspace state.index valid.index, bind_tc_ok]
      obtain ⟨sum, sum_call, sum_meaning⟩ := spec_imp_exists
        (add_spec (charge state.workspace state.index valid.index) scaled)
      rw [sum_call, bind_tc_ok]
      cases sum with
      | Err capacity =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          StepMeaning, sign]
      | Ok sum =>
        have value : SignedArithmetic.denote sum =
            SignedArithmetic.denote (charge state.workspace state.index valid.index) +
              SignedArithmetic.denote (moment state.workspace state.index valid.index) *
                (factorValue state.workspace state.index : ℤ) := by rw [sum_meaning.1, scaled_meaning.1]
        obtain ⟨charges, charges_call, charges_value⟩ := spec_imp_exists
          (Array.update_spec state.workspace.charges state.index sum (by simpa using valid.index))
        subst charges
        obtain ⟨index, index_call, index_value⟩ := spec_imp_exists
          (Usize.add_spec (x := state.index) (y := 1#usize) (by have := valid.index; scalar_tac))
        obtain ⟨visit, visit_call, visit_value⟩ := spec_imp_exists
          (Usize.add_spec (x := state.mode_phase) (y := 1#usize) (by have := valid.mode_phase; scalar_tac))
        obtain ⟨batches, batches_call, batches_value⟩ := spec_imp_exists
          (U64.add_spec (x := state.completed_batches) (y := 1#u64) (by scalar_tac))
        have index_eq : index.val = state.index.val+1 := by scalar_tac
        have visit_eq : visit.val = state.mode_phase.val+1 := by scalar_tac
        have batches_eq : batches.val = state.completed_batches.val+1 := by scalar_tac
        simp only [bind_tc_ok]
        rw [charges_call, bind_tc_ok, index_call, bind_tc_ok]
        by_cases last : index = 3#usize
        · have final_channel : state.index.val+1 = 3 := by scalar_tac
          rw [if_pos last, visit_call, bind_tc_ok]
          by_cases final_visit : visit = 6#usize
          · have visit_six : state.mode_phase.val+1 = 6 := by scalar_tac
            simp only [if_pos final_visit, bind_tc_ok, batches_call]
            exact ⟨rfl, batches_eq, sign, ⟨scaled, sum, scaled_call, sum_call, rfl, value, sum_meaning.2⟩,
              ⟨by simp [final_channel], by simpa [final_channel] using visit_eq,
                by simp [final_channel, nextStage, visit_six],
                by simp [final_channel, zeroMoments, arithmetic.Integer.ZERO, reference.Register.ZERO]⟩⟩
          · rw [if_neg final_visit]
            obtain ⟨even, even_call, even_value⟩ := spec_imp_exists (core.num.Usize.is_multiple_of.spec visit 2#usize)
            rw [even_call, bind_tc_ok]
            cases even with
            | true =>
              have even_nat : (state.mode_phase.val+1) % 2 = 0 := by
                have actual : visit.val % (2#usize : Usize).val = 0 := even_value.mp rfl
                simpa only [visit_eq, show (2#usize : Usize).val = 2 from rfl] using actual
              have not_six : state.mode_phase.val+1 ≠ 6 := by scalar_tac
              simp only [↓reduceIte, bind_tc_ok, batches_call]
              exact ⟨rfl, batches_eq, sign, ⟨scaled, sum, scaled_call, sum_call, rfl, value, sum_meaning.2⟩,
                ⟨by simp [final_channel], by simpa [final_channel] using visit_eq,
                  by simp [final_channel, nextStage, not_six, even_nat],
                  by simp [final_channel, zeroMoments, arithmetic.Integer.ZERO, reference.Register.ZERO]⟩⟩
            | false =>
              have odd_nat : (state.mode_phase.val+1) % 2 ≠ 0 := by
                have actual : ¬visit.val % (2#usize : Usize).val = 0 := by
                  intro zero
                  have impossible := even_value.mpr zero
                  contradiction
                simpa only [visit_eq, show (2#usize : Usize).val = 2 from rfl] using actual
              have not_six : state.mode_phase.val+1 ≠ 6 := by scalar_tac
              simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, batches_call]
              exact ⟨rfl, batches_eq, sign, ⟨scaled, sum, scaled_call, sum_call, rfl, value, sum_meaning.2⟩,
                ⟨by simp [final_channel], by simpa [final_channel] using visit_eq,
                  by simp [final_channel, nextStage, not_six, odd_nat],
                  by simp [final_channel, zeroMoments, arithmetic.Integer.ZERO, reference.Register.ZERO]⟩⟩
        · have not_final : state.index.val+1 ≠ 3 := by scalar_tac
          simp only [if_neg last, bind_tc_ok, batches_call]
          exact ⟨rfl, batches_eq, sign, ⟨scaled, sum, scaled_call, sum_call, rfl, value, sum_meaning.2⟩,
            ⟨by simpa [not_final] using index_eq, by simp [not_final], by simp [not_final], by simp [not_final]⟩⟩

theorem step_successful (receipt : Receipt) (state next : State) (valid : CursorValid state)
    (stage : state.stage = .Scale) (counter : state.completed_batches.val < 18446744073709551615)
    (called : step receipt state = ok (.Ok (), next)) : Advanced state valid next := by
  have correct := step_spec receipt state valid stage counter
  simpa only [called, spec_ok, StepMeaning] using correct

theorem step_refused (receipt : Receipt) (state next : State) (valid : CursorValid state)
    (stage : state.stage = .Scale) (counter : state.completed_batches.val < 18446744073709551615)
    (refusal : ResidualTerminal) (called : step receipt state = ok (.Err refusal, next)) :
    next = state ∧
      ((refusal = .ArithmeticInvariant .Scale ∧ (moment state.workspace state.index valid.index).negative = true) ∨
       (refusal = .ArithmeticCapacity .Scale ∧ (moment state.workspace state.index valid.index).negative = false)) := by
  have correct := step_spec receipt state valid stage counter
  simpa only [called, spec_ok, StepMeaning] using correct

theorem Cursor.progress {before after : State} (cursor : Cursor before after) :
    3*after.mode_phase.val+after.index.val = 3*before.mode_phase.val+before.index.val+1 := by
  rw [cursor.mode_phase, cursor.index]
  split <;> omega

theorem six_visit_stages :
    nextStage 1 = .Reconstruction ∧ nextStage 2 = .ModeFactors ∧ nextStage 3 = .Reconstruction ∧
    nextStage 4 = .ModeFactors ∧ nextStage 5 = .Reconstruction ∧ nextStage 6 = .Combine := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def MomentsCanonical (workspace : Workspace) : Prop :=
  ∀ channel (bound : channel.val < 3), Canonical (moment workspace channel bound)

def ChargesCanonical (workspace : Workspace) : Prop :=
  ∀ channel (bound : channel.val < 3), Canonical (charge workspace channel bound)

def ChargesNonnegative (workspace : Workspace) : Prop :=
  ∀ channel (bound : channel.val < 3), 0 ≤ SignedArithmetic.denote (charge workspace channel bound)

/-- This precise normalization premise must be retained by the reachable owner
invariant. The Gram theorem supplies nonnegativity, not a stored sign bit. -/
theorem completed_sign_bits (state : State) (complete : MomentTraversal.Completed state)
    (canonical : MomentsCanonical state.workspace) (channel : Usize) (bound : channel.val < 3) :
    (moment state.workspace channel bound).negative = false := by
  apply canonical_nonnegative_sign _ (canonical channel bound)
  exact MomentGram.completed_nonnegative state complete channel bound

private theorem arrayAt_set {T : Type} {N : Usize} (values : Array T N) (updated : Usize)
    (value : T) (index : Fin N.val) :
    arrayAt (values.set updated value) index =
      if updated.val = index.val then value else arrayAt values index := by
  by_cases same : updated.val = index.val
  · rw [if_pos same]
    exact Array.getElem_Nat_set_eq values updated index.val value (by simp) same
  · rw [if_neg same]
    exact Array.getElem_Nat_set_ne values updated index.val value (by simp) same

theorem Advanced.preservesCanonical {before after : State} {valid : CursorValid before}
    (advanced : Advanced before valid after) (canonical : ChargesCanonical before.workspace) :
    ChargesCanonical after.workspace := by
  obtain ⟨scaled, value, _, _, installed, _, normalized⟩ := advanced.accumulation
  intro channel bound
  change Canonical (arrayAt after.workspace.charges ⟨channel.val, bound⟩)
  rw [installed, arrayAt_set]
  split
  · exact normalized
  · exact canonical channel bound

theorem Advanced.preservesNonnegative {before after : State} {valid : CursorValid before}
    (advanced : Advanced before valid after) (nonnegative : ChargesNonnegative before.workspace) :
    ChargesNonnegative after.workspace := by
  obtain ⟨scaled, value, _, _, installed, exact_value, _⟩ := advanced.accumulation
  have current : 0 ≤ SignedArithmetic.denote value := by
    rw [exact_value]
    exact add_nonneg (nonnegative before.index valid.index)
      (mul_nonneg (false_sign_nonnegative _ advanced.nonnegative_bit) (Int.natCast_nonneg _))
  intro channel bound
  change 0 ≤ SignedArithmetic.denote (arrayAt after.workspace.charges ⟨channel.val, bound⟩)
  rw [installed, arrayAt_set]
  split
  · exact current
  · exact nonnegative channel bound

theorem zero_moment (channel : Usize) (bound : channel.val < 3) :
    arrayAt zeroMoments ⟨channel.val, bound⟩ = arithmetic.Integer.ZERO 128#usize := by
  change (List.replicate (3#usize : Usize).val (arithmetic.Integer.ZERO 128#usize))[channel.val]'_ = _
  exact List.getElem_replicate (by change channel.val < 3; exact bound)

theorem Advanced.preservesMomentsCanonical {before after : State} {valid : CursorValid before}
    (advanced : Advanced before valid after) (canonical : MomentsCanonical before.workspace) :
    MomentsCanonical after.workspace := by
  intro channel bound
  change Canonical (arrayAt after.workspace.moments ⟨channel.val, bound⟩)
  rw [advanced.cursor.moments]
  split
  · rw [zero_moment]
    intro _
    simp only [arithmetic.Integer.ZERO]
  · exact canonical channel bound

/-- The actual guard rejects a true negative bit before any scaling, even if
the encoded magnitude happens to be zero. -/
theorem negative_bit_refused (receipt : Receipt) (state : State) (valid : CursorValid state)
    (stage : state.stage = .Scale) (counter : state.completed_batches.val < 18446744073709551615)
    (negative : (moment state.workspace state.index valid.index).negative = true) :
    step receipt state = ok (.Err (.ArithmeticInvariant .Scale), state) := by
  obtain ⟨⟨status, next⟩, called, correct⟩ := spec_imp_exists (step_spec receipt state valid stage counter)
  cases status with
  | Ok ignored =>
    have false_bit := correct.nonnegative_bit
    rw [negative] at false_bit
    contradiction
  | Err refusal =>
    obtain ⟨same, invariant | capacity⟩ := correct
    · change next = state at same
      subst next
      simpa only [invariant.1] using called
    · have false_bit := capacity.2
      rw [negative] at false_bit
      contradiction

def negativeZero (N : Usize) : arithmetic.Integer N :=
  {negative := true, magnitude := reference.Register.ZERO N}

theorem signed_zero_distinction (N : Usize) :
    SignedArithmetic.denote (negativeZero N) = 0 ∧ (negativeZero N).negative = true ∧
      ¬Canonical (negativeZero N) := by
  have zero : denote (reference.Register.ZERO N) = 0 := by
    simpa only [reference.Register.ZERO, Navier.SourceProofs.Arithmetic.denote] using
      Navier.SourceProofs.Tolerance.value_repeat_zero (N := N) N.val (Nat.le_refl _)
  refine ⟨?_, rfl, ?_⟩
  · change -(denote (reference.Register.ZERO N) : ℤ) = 0
    rw [zero]
    rfl
  · intro canonical
    have impossible := canonical zero
    cases impossible

end
end Navier.FreeSurfaceResponseResidualSource.ScaleAssembly
