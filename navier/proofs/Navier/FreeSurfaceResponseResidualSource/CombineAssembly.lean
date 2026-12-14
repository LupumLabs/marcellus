import Navier.FreeSurfaceResponseResidualSource.ScaleAssembly

/-! Actual Combine calls add the stored charge magnitudes and authenticate a
positive denominator through the emitted NonZeroRegister constructor. Their
local arithmetic meaning does not identify signed or physical charge totals. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)

namespace Navier.FreeSurfaceResponseResidualSource.CombineAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
open ScaleAssembly (charge charge_read)
abbrev Receipt := free_surface.response.Receipt

def NonzeroMeaning {N : Usize} (original : reference.Register N)
    (returned : Option (reference.NonZeroRegister N)) : Prop :=
  match returned with
  | none => denote original = 0
  | some value => value = original ∧ 0 < denote value

theorem nonzero_spec {N : Usize} (original : reference.Register N) :
    reference.NonZeroRegister.new original ⦃ returned => NonzeroMeaning original returned ⦄ := by
  obtain ⟨empty, called, zero⟩ := spec_imp_exists (RegisterOps.is_zero_spec original)
  rw [reference.NonZeroRegister.new, called, bind_tc_ok]
  cases empty with
  | true =>
    simp only [↓reduceIte, spec_ok, NonzeroMeaning]
    exact zero.mp rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, NonzeroMeaning]
    refine ⟨True.intro, ?_⟩
    have nonzero : denote original ≠ 0 := by
      intro same
      have impossible := zero.mpr same
      contradiction
    omega

def magnitudeSum (workspace : Workspace) : Nat :=
  denote (charge workspace 0#usize (by decide)).magnitude +
    denote (charge workspace 1#usize (by decide)).magnitude +
    denote (charge workspace 2#usize (by decide)).magnitude

def Frame (before after : State) : Prop :=
  after = {before with
    workspace := {before.workspace with
      total := after.workspace.total
      checked_denominator := after.workspace.checked_denominator}
    stage := after.stage
    completed_batches := after.completed_batches}

structure Advanced (before after : State) : Prop where
  frame : Frame before after
  stage : after.stage = .Complete
  batches : after.completed_batches.val = before.completed_batches.val+1
  additions : ∃ first,
    arithmetic.add (charge before.workspace 0#usize (by decide)).magnitude
        (charge before.workspace 1#usize (by decide)).magnitude = ok (.Ok first) ∧
      arithmetic.add first (charge before.workspace 2#usize (by decide)).magnitude =
        ok (.Ok after.workspace.total)
  total : denote after.workspace.total = magnitudeSum before.workspace
  denominator : ∃ value,
    reference.NonZeroRegister.new before.workspace.denominator = ok (some value) ∧
    after.workspace.checked_denominator = some value ∧ value = before.workspace.denominator ∧
    0 < denote value

def StepMeaning (before : State) (returned : core.result.Result Unit ResidualTerminal × State) : Prop :=
  match returned.1 with
  | .Err refusal => returned.2 = before ∧
    (refusal = .ArithmeticCapacity .Combine ∨
      refusal = .ArithmeticInvariant .Combine ∧ denote before.workspace.denominator = 0)
  | .Ok _ => Advanced before returned.2

set_option backward.isDefEq.respectTransparency false in
theorem step_spec (receipt : Receipt) (state : State) (stage : state.stage = .Combine)
    (counter : state.completed_batches.val < 18446744073709551615) :
    step receipt state ⦃ returned => StepMeaning state returned ⦄ := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨first, first_call, first_value⟩ := spec_imp_exists
    (RegisterOps.add_spec (charge state.workspace 0#usize (by decide)).magnitude
      (charge state.workspace 1#usize (by decide)).magnitude)
  simp only [step, mode_call, bind_tc_ok, phase_call, stage,
    charge_read state.workspace 0#usize (by decide),
    charge_read state.workspace 1#usize (by decide)]
  change (do
    let returned ← arithmetic.add (charge state.workspace 0#usize (by decide)).magnitude
      (charge state.workspace 1#usize (by decide)).magnitude
    _) ⦃ returned => StepMeaning state returned ⦄
  rw [first_call, bind_tc_ok]
  cases first with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      StepMeaning]
  | Ok first =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rw [charge_read state.workspace 2#usize (by decide), bind_tc_ok]
    obtain ⟨total, total_call, total_value⟩ := spec_imp_exists
      (RegisterOps.add_spec first (charge state.workspace 2#usize (by decide)).magnitude)
    rw [total_call, bind_tc_ok]
    cases total with
    | Err capacity =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        StepMeaning]
    | Ok total =>
      have total_exact : denote total = magnitudeSum state.workspace := by
        rw [total_value, first_value]
        rfl
      simp only [bind_tc_ok]
      rw [RegisterOps.clone_call, bind_tc_ok]
      obtain ⟨denominator, denominator_call, denominator_value⟩ := spec_imp_exists
        (nonzero_spec state.workspace.denominator)
      rw [denominator_call, bind_tc_ok]
      cases denominator with
      | none =>
        simpa [StepMeaning, NonzeroMeaning] using denominator_value
      | some denominator =>
        obtain ⟨batches, batches_call, batches_value⟩ := spec_imp_exists
          (U64.add_spec (x := state.completed_batches) (y := 1#u64) (by scalar_tac))
        have batches_eq : batches.val = state.completed_batches.val+1 := by scalar_tac
        rw [batches_call, bind_tc_ok, spec_ok]
        exact ⟨rfl, rfl, batches_eq, ⟨first, first_call, total_call⟩, total_exact,
          ⟨denominator, denominator_call, rfl, denominator_value.1, denominator_value.2⟩⟩

theorem step_successful (receipt : Receipt) (state next : State) (stage : state.stage = .Combine)
    (counter : state.completed_batches.val < 18446744073709551615)
    (called : step receipt state = ok (.Ok (), next)) : Advanced state next := by
  have correct := step_spec receipt state stage counter
  simpa only [called, spec_ok, StepMeaning] using correct

theorem step_refused (receipt : Receipt) (state next : State) (stage : state.stage = .Combine)
    (counter : state.completed_batches.val < 18446744073709551615) (refusal : ResidualTerminal)
    (called : step receipt state = ok (.Err refusal, next)) :
    next = state ∧ (refusal = .ArithmeticCapacity .Combine ∨
      refusal = .ArithmeticInvariant .Combine ∧ denote state.workspace.denominator = 0) := by
  have correct := step_spec receipt state stage counter
  simpa only [called, spec_ok, StepMeaning] using correct

theorem complete_positive_denominator {before after : State} (advanced : Advanced before after) :
    ∃ denominator, after.workspace.checked_denominator = some denominator ∧
      denominator = before.workspace.denominator ∧ 0 < denote denominator := by
  obtain ⟨denominator, _, installed, original, positive⟩ := advanced.denominator
  exact ⟨denominator, installed, original, positive⟩

/-- Converting the magnitude sum to a signed sum consumes the separate
reachable-accumulator invariants. Combine itself does not establish them. -/
theorem Advanced.signed_total {before after : State} (advanced : Advanced before after)
    (canonical : ScaleAssembly.ChargesCanonical before.workspace)
    (nonnegative : ScaleAssembly.ChargesNonnegative before.workspace) :
    (denote after.workspace.total : ℤ) =
      SignedArithmetic.denote (charge before.workspace 0#usize (by decide)) +
      SignedArithmetic.denote (charge before.workspace 1#usize (by decide)) +
      SignedArithmetic.denote (charge before.workspace 2#usize (by decide)) := by
  have unsigned (channel : Usize) (bound : channel.val < 3) :
      SignedArithmetic.denote (charge before.workspace channel bound) =
        (denote (charge before.workspace channel bound).magnitude : ℤ) := by
    have sign := ScaleAssembly.canonical_nonnegative_sign _ (canonical channel bound) (nonnegative channel bound)
    change (if (charge before.workspace channel bound).negative then
      -(denote (charge before.workspace channel bound).magnitude : ℤ)
      else (denote (charge before.workspace channel bound).magnitude : ℤ)) = _
    rw [sign]
    rfl
  rw [unsigned 0#usize (by decide), unsigned 1#usize (by decide), unsigned 2#usize (by decide)]
  have total := advanced.total
  unfold magnitudeSum at total
  exact_mod_cast total

end
end Navier.FreeSurfaceResponseResidualSource.CombineAssembly
