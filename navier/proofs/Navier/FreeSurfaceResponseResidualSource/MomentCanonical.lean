import Navier.FreeSurfaceResponseResidualSource.Initialization
import Navier.FreeSurfaceResponseResidualSource.ScaleAssembly

/-! Canonical stored signs along actual moment accumulation. Numeric prefixes
alone do not determine the sign of zero: the actual add call supplies zero
normalization, and the completed Gram sum separately supplies nonnegativity. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.MomentCanonical

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
open ScaleAssembly (Canonical MomentsCanonical moment)
abbrev Receipt := free_surface.response.Receipt

theorem zero_canonical (N : Usize) : Canonical (arithmetic.Integer.ZERO N) := by
  intro _
  simp only [arithmetic.Integer.ZERO]

/-- Initialization and the Scale reset use these same three canonical zeros. -/
theorem reset_canonical (workspace : Workspace) :
    MomentsCanonical {workspace with moments := ScaleAssembly.zeroMoments} := by
  intro channel bound
  change Canonical (ScaleAssembly.arrayAt ScaleAssembly.zeroMoments ⟨channel.val, bound⟩)
  rw [ScaleAssembly.zero_moment]
  exact zero_canonical 128#usize

theorem zeroWorkspace_canonical : MomentsCanonical Initialization.zeroWorkspace := by
  exact reset_canonical Initialization.zeroWorkspace

theorem initial_canonical (receipt : Receipt) :
    MomentsCanonical (Initialization.initial receipt).state.workspace :=
  zeroWorkspace_canonical

theorem begin_spec (receipt : Receipt) :
    begin receipt ⦃ assessment => MomentsCanonical assessment.state.workspace ⦄ := by
  rw [Initialization.begin_call, spec_ok]
  exact initial_canonical receipt

theorem same_moments {before after : Workspace}
    (same : after.moments = before.moments) (canonical : MomentsCanonical before) :
    MomentsCanonical after := by
  intro channel bound
  change Canonical (ScaleAssembly.arrayAt after.moments ⟨channel.val, bound⟩)
  rw [same]
  exact canonical channel bound

theorem reset_moments {workspace : Workspace} (reset : workspace.moments = ScaleAssembly.zeroMoments) :
    MomentsCanonical workspace := by
  exact same_moments reset (reset_canonical workspace)

private theorem moment_set (moments : Array (arithmetic.Integer 128#usize) 3#usize)
    (updated channel : Usize) (value : arithmetic.Integer 128#usize) (bound : channel.val < 3) :
    ScaleAssembly.arrayAt (moments.set updated value) ⟨channel.val, bound⟩ =
      if updated = channel then value
      else ScaleAssembly.arrayAt moments ⟨channel.val, bound⟩ := by
  by_cases same : updated = channel
  · subst updated
    rw [if_pos rfl]
    exact Array.getElem_Nat_set_eq moments channel channel.val value (by simpa using bound) rfl
  · rw [if_neg same]
    have distinct : updated.val ≠ channel.val := by
      intro equal
      exact same (UScalar.eq_of_val_eq equal)
    exact Array.getElem_Nat_set_ne moments updated channel.val value (by simpa using bound) distinct

theorem set_canonical {before after : Workspace} (channel : Usize)
    (value : arithmetic.Integer 128#usize) (canonical : MomentsCanonical before)
    (normalized : Canonical value) (installed : after.moments = before.moments.set channel value) :
    MomentsCanonical after := by
  intro other bound
  change Canonical (ScaleAssembly.arrayAt after.moments ⟨other.val, bound⟩)
  rw [installed, moment_set]
  split
  · exact normalized
  · exact canonical other bound

private theorem bind_success {α β : Type} {first : Result α} {next : α → Result β} {output : β}
    (called : (do let value ← first; next value) = ok output) :
    ∃ value, first = ok value ∧ next value = ok output := by
  cases first with
  | fail error => simp at called
  | div => simp at called
  | ok value => exact ⟨value, rfl, by simpa only [bind_tc_ok] using called⟩

set_option backward.isDefEq.respectTransparency false in
/-- Extract normalization from the actual add, rather than its numeric equation.
Only the channel read is bounded here; the successful call itself identifies
the emitted continuation and its installed moment array. -/
theorem successful_update (receipt : Receipt) (state after : State)
    (channel_bound : state.channel.val < 3) (stage : state.stage = .Moments)
    (called : step receipt state = ok (.Ok (), after)) :
    ∃ value, after.workspace.moments = state.workspace.moments.set state.channel value ∧ Canonical value := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists
    (Usize.div_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists
    (Usize.rem_spec state.mode_phase (y := 2#usize) (by decide))
  unfold step at called
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, stage] at called
  obtain ⟨pair, pair_call, continued⟩ := bind_success called
  cases pair with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
  | Ok pair =>
    simp only [checked, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at continued
    rw [ScaleAssembly.moment_read state.workspace state.channel channel_bound, bind_tc_ok] at continued
    obtain ⟨sum, sum_call, normalized⟩ := spec_imp_exists
      (ScaleAssembly.add_canonical_spec (moment state.workspace state.channel channel_bound) pair)
    rw [sum_call, bind_tc_ok] at continued
    cases sum with
    | Err capacity =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
    | Ok sum =>
      obtain ⟨moments, moments_call, moments_value⟩ := spec_imp_exists
        (Array.update_spec state.workspace.moments state.channel sum (by simpa using channel_bound))
      subst moments
      simp only [bind_tc_ok] at continued
      rw [moments_call, bind_tc_ok] at continued
      obtain ⟨next_second, _, continued⟩ := bind_success continued
      obtain ⟨size, _, continued⟩ := bind_success continued
      obtain ⟨row, _, continued⟩ := bind_success continued
      obtain ⟨cursor, _, continued⟩ := bind_success continued
      obtain ⟨next_stage, _, continued⟩ := bind_success continued
      obtain ⟨batches, _, continued⟩ := bind_success continued
      injection continued with packed
      have installed := congrArg (fun result => result.2.workspace.moments) packed
      exact ⟨sum, installed.symm, normalized⟩

theorem successful_canonical (receipt : Receipt) (state after : State)
    (channel_bound : state.channel.val < 3) (stage : state.stage = .Moments)
    (canonical : MomentsCanonical state.workspace)
    (called : step receipt state = ok (.Ok (), after)) : MomentsCanonical after.workspace := by
  obtain ⟨value, installed, normalized⟩ := successful_update receipt state after channel_bound stage called
  exact set_canonical state.channel value canonical normalized installed

/-- The numeric traversal record is retained, with the additional stored-sign
invariant justified by a successful source call. -/
structure Advanced (before : State) (valid : MomentTraversal.CursorValid before) (after : State) : Prop where
  traversal : MomentTraversal.Advanced before valid after
  canonical : MomentsCanonical after.workspace

def StepMeaning (before : State) (valid : MomentTraversal.CursorValid before)
    (returned : core.result.Result Unit ResidualTerminal × State) : Prop :=
  match returned.1 with
  | .Err refusal => refusal = .ArithmeticCapacity .Moments ∧ returned.2 = before ∧
      MomentsCanonical returned.2.workspace
  | .Ok _ => Advanced before valid returned.2

theorem step_spec (receipt : Receipt) (state : State) (valid : MomentTraversal.CursorValid state)
    (stage : state.stage = .Moments) (counter : state.completed_batches.val < 18446744073709551615)
    (canonical : MomentsCanonical state.workspace) :
    step receipt state ⦃ returned => StepMeaning state valid returned ⦄ := by
  obtain ⟨⟨status, after⟩, called, meaning⟩ := spec_imp_exists
    (MomentTraversal.step_spec receipt state valid stage counter)
  rw [called, spec_ok]
  cases status with
  | Err refusal =>
    obtain ⟨capacity, same⟩ := meaning
    change after = state at same
    subst after
    exact ⟨capacity, rfl, canonical⟩
  | Ok resultUnit =>
    cases resultUnit
    exact ⟨meaning, successful_canonical receipt state after valid.channel stage canonical called⟩

structure Invariant (state : State) : Prop where
  traversal : MomentTraversal.MomentInvariant state
  canonical : MomentsCanonical state.workspace

structure Completed (state : State) : Prop where
  traversal : MomentTraversal.Completed state
  canonical : MomentsCanonical state.workspace

theorem initial_moments (state : State) (stage : state.stage = .Moments)
    (channel : state.channel = 0#usize) (first : state.first = 0#usize) (second : state.second = 0#usize)
    (reset : state.workspace.moments = ScaleAssembly.zeroMoments) : Invariant state := by
  refine ⟨MomentTraversal.initial_moments state stage channel first second ?_, reset_moments reset⟩
  intro current bound
  change SignedArithmetic.denote (ScaleAssembly.arrayAt state.workspace.moments ⟨current.val, bound⟩) = 0
  rw [reset, ScaleAssembly.zero_moment]
  exact SignedArithmetic.zero_value 128#usize

theorem Completed.sign_bits {state : State} (complete : Completed state)
    (channel : Usize) (bound : channel.val < 3) :
    (moment state.workspace channel bound).negative = false :=
  ScaleAssembly.completed_sign_bits state complete.traversal complete.canonical channel bound

theorem Completed.scale_cursor {state : State} (complete : Completed state)
    (mode_phase : state.mode_phase.val < 6) : ScaleAssembly.CursorValid state := by
  exact ⟨by rw [complete.traversal.index]; decide, mode_phase⟩

def ScaleMeaning (before : State) (valid : ScaleAssembly.CursorValid before)
    (returned : core.result.Result Unit ResidualTerminal × State) : Prop :=
  match returned.1 with
  | .Err refusal => refusal = .ArithmeticCapacity .Scale ∧ returned.2 = before
  | .Ok _ => ScaleAssembly.Advanced before valid returned.2

/-- Completed canonical Gram moments pass the actual Scale sign guard.
Capacity refusal remains possible in the subsequent scale and add calls. -/
theorem Completed.scale_step_spec (receipt : Receipt) (state : State) (complete : Completed state)
    (mode_phase : state.mode_phase.val < 6)
    (counter : state.completed_batches.val < 18446744073709551615) :
    step receipt state ⦃ returned => ScaleMeaning state (complete.scale_cursor mode_phase) returned ⦄ := by
  let valid := complete.scale_cursor mode_phase
  obtain ⟨⟨status, after⟩, called, meaning⟩ := spec_imp_exists
    (ScaleAssembly.step_spec receipt state valid complete.traversal.stage counter)
  rw [called, spec_ok]
  cases status with
  | Err refusal =>
    obtain ⟨same, guardRefusal | capacity⟩ := meaning
    · have sign := complete.sign_bits state.index valid.index
      rw [guardRefusal.2] at sign
      contradiction
    · exact ⟨capacity.1, same⟩
  | Ok resultUnit => exact meaning

def Preserved (before : State) (invariant : Invariant before)
    (returned : core.result.Result Unit ResidualTerminal × State) : Prop :=
  match returned.1 with
  | .Err refusal => refusal = .ArithmeticCapacity .Moments ∧ returned.2 = before ∧
      MomentsCanonical returned.2.workspace
  | .Ok _ => Advanced before invariant.traversal.toCursorValid returned.2 ∧
      (Invariant returned.2 ∨ Completed returned.2)

theorem step_preserves (receipt : Receipt) (state : State) (invariant : Invariant state)
    (counter : state.completed_batches.val < 18446744073709551615) :
    step receipt state ⦃ returned => Preserved state invariant returned ⦄ := by
  obtain ⟨⟨status, after⟩, called, meaning⟩ := spec_imp_exists
    (step_spec receipt state invariant.traversal.toCursorValid invariant.traversal.stage counter invariant.canonical)
  rw [called, spec_ok]
  cases status with
  | Err refusal => exact meaning
  | Ok resultUnit =>
    refine ⟨meaning, ?_⟩
    rcases MomentTraversal.Advanced.preserves invariant.traversal meaning.traversal with continuing | complete
    · exact Or.inl ⟨continuing, meaning.canonical⟩
    · exact Or.inr ⟨complete, meaning.canonical⟩

theorem step_successful (receipt : Receipt) (state after : State) (invariant : Invariant state)
    (counter : state.completed_batches.val < 18446744073709551615)
    (called : step receipt state = ok (.Ok (), after)) :
    Advanced state invariant.traversal.toCursorValid after ∧ (Invariant after ∨ Completed after) := by
  have result := step_preserves receipt state invariant counter
  simpa only [called, spec_ok, Preserved] using result

theorem step_refused (receipt : Receipt) (state after : State) (invariant : Invariant state)
    (counter : state.completed_batches.val < 18446744073709551615) (refusal : ResidualTerminal)
    (called : step receipt state = ok (.Err refusal, after)) :
    refusal = .ArithmeticCapacity .Moments ∧ after = state ∧ MomentsCanonical after.workspace := by
  have result := step_preserves receipt state invariant counter
  simpa only [called, spec_ok, Preserved] using result

theorem completed_moments (receipt : Receipt) (state after : State) (invariant : Invariant state)
    (counter : state.completed_batches.val < 18446744073709551615)
    (last_pair : state.second.val+1 = MomentContraction.coefficientCount state.channel)
    (last_row : state.first.val+1 = MomentContraction.coefficientCount state.channel)
    (last_channel : state.channel.val+1 = 3)
    (called : step receipt state = ok (.Ok (), after)) : Completed after := by
  exact ⟨MomentTraversal.completed_moments receipt state after invariant.traversal counter
      last_pair last_row last_channel called,
    successful_canonical receipt state after invariant.traversal.channel invariant.traversal.stage invariant.canonical called⟩

/-- A real Scale reset establishes canonical moments without any premise on
the previous moment signs. The surrounding stages must preserve this array. -/
theorem scale_reset (receipt : Receipt) (state after : State) (valid : ScaleAssembly.CursorValid state)
    (stage : state.stage = .Scale) (counter : state.completed_batches.val < 18446744073709551615)
    (last_channel : state.index.val+1 = 3)
    (called : step receipt state = ok (.Ok (), after)) : MomentsCanonical after.workspace := by
  have advanced := ScaleAssembly.step_successful receipt state after valid stage counter called
  apply reset_moments
  simpa only [if_pos last_channel] using advanced.cursor.moments

end
end Navier.FreeSurfaceResponseResidualSource.MomentCanonical
