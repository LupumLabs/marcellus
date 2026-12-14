import Navier.FreeSurfaceResponseResidualSource.FunsParts.Step
import Navier.FreeSurfaceResponseResidualSource.MomentContraction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Signed canonical moment prefixes. The source step advances one pair or
returns the entire prior state on checked capacity refusal. No partial prefix
is assumed nonnegative, and no stored coefficient gains physical authority. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.MomentTraversal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual MomentContraction

noncomputable section

private def prefixPairs (n first second : Nat) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun pair => pair.1.val ≤ pair.2.val ∧
    (pair.1.val < first ∨ pair.1.val = first ∧ pair.2.val < second))

def triangularPrefix {n : Nat} (term : Fin n → Fin n → ℤ) (first second : Nat) : ℤ :=
  ∑ pair ∈ prefixPairs n first second, term pair.1 pair.2

def triangularTotal {n : Nat} (term : Fin n → Fin n → ℤ) : ℤ :=
  triangularPrefix term n n

theorem triangularPrefix_zero {n : Nat} (term : Fin n → Fin n → ℤ) :
    triangularPrefix term 0 0 = 0 := by
  simp [triangularPrefix, prefixPairs]

theorem triangularPrefix_next {n first second : Nat} (term : Fin n → Fin n → ℤ)
    (ordered : first ≤ second) (inside : second < n) :
    triangularPrefix term first (second+1) = triangularPrefix term first second +
      term ⟨first, by omega⟩ ⟨second, inside⟩ := by
  classical
  have sets : prefixPairs n first (second+1) =
      insert (⟨first, by omega⟩, ⟨second, inside⟩) (prefixPairs n first second) := by
    ext pair
    rcases pair with ⟨i, j⟩
    simp only [prefixPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Prod.mk.injEq, Fin.ext_iff]
    omega
  have fresh : (⟨first, by omega⟩, ⟨second, inside⟩) ∉ prefixPairs n first second := by
    simp [prefixPairs]
  rw [triangularPrefix, sets, Finset.sum_insert fresh]
  change _ = triangularPrefix term first second + _
  exact add_comm _ _

theorem triangularPrefix_row {n first : Nat} (term : Fin n → Fin n → ℤ)
    (_inside : first < n) :
    triangularPrefix term first n = triangularPrefix term (first+1) (first+1) := by
  classical
  have sets : prefixPairs n first n = prefixPairs n (first+1) (first+1) := by
    ext pair
    rcases pair with ⟨i, j⟩
    have hi := i.isLt
    have hj := j.isLt
    simp only [prefixPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  simp only [triangularPrefix, sets]

theorem triangularTotal_eq_sum {n : Nat} (term : Fin n → Fin n → ℤ) :
    triangularTotal term =
      ∑ pair ∈ Finset.univ.filter (fun pair : Fin n × Fin n => pair.1.val ≤ pair.2.val),
        term pair.1 pair.2 := by
  classical
  have sets : prefixPairs n n n =
      Finset.univ.filter (fun pair : Fin n × Fin n => pair.1.val ≤ pair.2.val) := by
    ext pair
    simp only [prefixPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    have := pair.1.isLt
    omega
  simp only [triangularTotal, triangularPrefix, sets]

theorem coefficientCount_bounds (channel : Usize) :
    0 < coefficientCount channel ∧ coefficientCount channel ≤ 36 := by
  have bound := spatialSize_bounds channel
  unfold coefficientCount
  omega

private def indexWord (channel : Usize) (index : Fin (coefficientCount channel)) : Usize :=
  Usize.ofNatCore index.val (by
    have bound := coefficientCount_bounds channel
    have inside := index.isLt
    scalar_tac)

private theorem indexWord_value (channel : Usize) (index : Fin (coefficientCount channel)) :
    (indexWord channel index).val = index.val := by
  simp only [indexWord, Usize.ofNatCore_val_eq]

private theorem indexWord_source (channel index : Usize) (bound : index.val < coefficientCount channel) :
    indexWord channel ⟨index.val, bound⟩ = index := by
  apply UScalar.eq_of_val_eq
  exact indexWord_value channel _

def pairTerm (workspace : Workspace) (channel : Usize)
    (first second : Fin (coefficientCount channel)) : ℤ :=
  (pairWeight channel (indexWord channel first) (indexWord channel second) : ℤ) *
    SignedArithmetic.denote (coefficient workspace channel first) *
    SignedArithmetic.denote (coefficient workspace channel second)

theorem pairTerm_source (workspace : Workspace) (channel first second : Usize)
    (first_bound : first.val < coefficientCount channel) (second_bound : second.val < coefficientCount channel) :
    pairTerm workspace channel ⟨first.val, first_bound⟩ ⟨second.val, second_bound⟩ =
      (pairWeight channel first second : ℤ) *
        SignedArithmetic.denote (coefficient workspace channel ⟨first.val, first_bound⟩) *
        SignedArithmetic.denote (coefficient workspace channel ⟨second.val, second_bound⟩) := by
  simp only [pairTerm, indexWord_source]

def momentAt (moments : Array (arithmetic.Integer 128#usize) 3#usize)
    (channel : Usize) (bound : channel.val < 3) : arithmetic.Integer 128#usize :=
  moments.val[channel.val]'(by rw [moments.property]; simpa using bound)

private theorem momentAt_call (moments : Array (arithmetic.Integer 128#usize) 3#usize)
    (channel : Usize) (bound : channel.val < 3) :
    Array.index_usize moments channel = ok (momentAt moments channel bound) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec moments channel (by simpa using bound))
  have eq : value = momentAt moments channel bound := same
  simpa only [eq] using called

set_option backward.isDefEq.respectTransparency false in
private theorem momentAt_set (moments : Array (arithmetic.Integer 128#usize) 3#usize)
    (updated channel : Usize) (value : arithmetic.Integer 128#usize) (bound : channel.val < 3) :
    momentAt (moments.set updated value) channel bound =
      if updated = channel then value else momentAt moments channel bound := by
  by_cases same : updated = channel
  · subst updated
    rw [if_pos rfl]
    exact Array.getElem_Nat_set_eq moments channel channel.val value (by simpa using bound) rfl
  · rw [if_neg same]
    have distinct : updated.val ≠ channel.val := by
      intro equal
      exact same (UScalar.eq_of_val_eq equal)
    exact Array.getElem_Nat_set_ne moments updated channel.val value (by simpa using bound) distinct

structure CursorValid (state : State) : Prop where
  channel : state.channel.val < 3
  ordered : state.first.val ≤ state.second.val
  second : state.second.val < coefficientCount state.channel

theorem CursorValid.first {state : State} (valid : CursorValid state) :
    state.first.val < coefficientCount state.channel := lt_of_le_of_lt valid.ordered valid.second

def currentTerm (state : State) (valid : CursorValid state) : ℤ :=
  pairTerm state.workspace state.channel ⟨state.first.val, valid.first⟩ ⟨state.second.val, valid.second⟩

def expected (workspace : Workspace) (current : Usize) (first second : Nat) (channel : Usize) : ℤ :=
  if channel.val < current.val then triangularTotal (pairTerm workspace channel)
  else if channel.val = current.val then triangularPrefix (pairTerm workspace channel) first second else 0

structure MomentInvariant (state : State) : Prop extends CursorValid state where
  stage : state.stage = .Moments
  sums : ∀ channel (bound : channel.val < 3),
    SignedArithmetic.denote (momentAt state.workspace.moments channel bound) =
      expected state.workspace state.channel state.first.val state.second.val channel

def Frame (before after : State) : Prop :=
  after = { before with
    workspace := { before.workspace with moments := after.workspace.moments }
    stage := after.stage
    index := after.index
    channel := after.channel
    first := after.first
    second := after.second
    completed_batches := after.completed_batches }

theorem Frame.pairTerm {before after : State} (frame : Frame before after) (channel : Usize) :
    pairTerm after.workspace channel = pairTerm before.workspace channel := by
  exact congrArg (fun state => MomentTraversal.pairTerm state.workspace channel) frame

inductive Cursor (before after : State) : Prop where
  | pair (inside : before.second.val+1 < coefficientCount before.channel)
      (stage : after.stage = .Moments) (channel : after.channel = before.channel)
      (first : after.first = before.first) (second : after.second.val = before.second.val+1)
      (index : after.index = before.index)
  | row (row_end : before.second.val+1 = coefficientCount before.channel)
      (inside : before.first.val+1 < coefficientCount before.channel)
      (stage : after.stage = .Moments) (channel : after.channel = before.channel)
      (first : after.first.val = before.first.val+1) (second : after.second.val = before.first.val+1)
      (index : after.index = before.index)
  | channel (row_end : before.second.val+1 = coefficientCount before.channel)
      (channel_end : before.first.val+1 = coefficientCount before.channel)
      (inside : before.channel.val+1 < 3) (stage : after.stage = .Moments)
      (channel : after.channel.val = before.channel.val+1)
      (first : after.first = 0#usize) (second : after.second = 0#usize)
      (index : after.index = before.index)
  | complete (row_end : before.second.val+1 = coefficientCount before.channel)
      (channel_end : before.first.val+1 = coefficientCount before.channel)
      (last_channel : before.channel.val+1 = 3) (stage : after.stage = .Scale)
      (channel : after.channel = 0#usize) (first : after.first = 0#usize)
      (second : after.second = 0#usize) (index : after.index = 0#usize)

structure Advanced (before : State) (valid : CursorValid before) (after : State) : Prop where
  frame : Frame before after
  batches : after.completed_batches.val = before.completed_batches.val+1
  moments : ∃ value, after.workspace.moments = before.workspace.moments.set before.channel value ∧
    SignedArithmetic.denote value =
      SignedArithmetic.denote (momentAt before.workspace.moments before.channel valid.channel) + currentTerm before valid
  cursor : Cursor before after

structure Completed (state : State) : Prop where
  stage : state.stage = .Scale
  channel : state.channel = 0#usize
  index : state.index = 0#usize
  first : state.first = 0#usize
  second : state.second = 0#usize
  sums : ∀ channel (bound : channel.val < 3),
    SignedArithmetic.denote (momentAt state.workspace.moments channel bound) =
      triangularTotal (pairTerm state.workspace channel)

private def sizeWord (channel : Usize) : Usize :=
  if channel = 0#usize then 36#usize else if channel = 1#usize then 30#usize else 3#usize

private theorem sizeWord_value (channel : Usize) :
    (sizeWord channel).val = coefficientCount channel := by
  unfold sizeWord coefficientCount spatialSize
  split_ifs <;> rfl

private theorem moment_size_call (channel : Usize) :
    moment_size channel = ok (sizeWord channel) := by
  unfold moment_size sizeWord
  split_ifs <;> rfl

def StepMeaning (before : State) (valid : CursorValid before)
    (returned : core.result.Result Unit ResidualTerminal × State) : Prop :=
  match returned.1 with
  | .Err refusal => refusal = .ArithmeticCapacity .Moments ∧ returned.2 = before
  | .Ok _ => Advanced before valid returned.2

set_option backward.isDefEq.respectTransparency false in
/-- Total WP for the emitted native moment branch. The counter bound is an
owner-invariant obligation; the cursor bounds prove every usize increment safe. -/
theorem step_spec (receipt : free_surface.response.Receipt) (state : State)
    (valid : CursorValid state) (stage : state.stage = .Moments)
    (counter : state.completed_batches.val < 18446744073709551615) :
    step receipt state ⦃ returned => StepMeaning state valid returned ⦄ := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists
    (Usize.div_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists
    (Usize.rem_spec state.mode_phase (y := 2#usize) (by decide))
  obtain ⟨pair, pair_call, pair_meaning⟩ := spec_imp_exists
    (contract_pair_spec state.workspace state.channel state.first state.second
      valid.channel valid.first valid.second)
  unfold step
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, stage, pair_call, bind_tc_ok]
  cases pair with
  | Err capacity =>
    simp [checked, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      StepMeaning]
  | Ok pair =>
    have pair_value : SignedArithmetic.denote pair = currentTerm state valid := by
      exact pair_meaning.2.trans (pairTerm_source state.workspace state.channel state.first state.second
        valid.first valid.second).symm
    simp only [checked, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [momentAt_call _ _ valid.channel, bind_tc_ok]
    obtain ⟨sum, sum_call, sum_meaning⟩ := spec_imp_exists
      (SignedArithmetic.add_spec (momentAt state.workspace.moments state.channel valid.channel) pair)
    rw [sum_call, bind_tc_ok]
    cases sum with
    | Err capacity =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        StepMeaning]
    | Ok sum =>
      have sum_value : SignedArithmetic.denote sum =
          SignedArithmetic.denote (momentAt state.workspace.moments state.channel valid.channel) +
            currentTerm state valid := by
        exact sum_meaning.trans (congrArg (_ + ·) pair_value)
      obtain ⟨moments, moments_call, moments_value⟩ := spec_imp_exists
        (Array.update_spec state.workspace.moments state.channel sum (by simpa using valid.channel))
      subst moments
      have size_bound := coefficientCount_bounds state.channel
      obtain ⟨next_second, second_call, second_value⟩ := spec_imp_exists
        (Usize.add_spec (x := state.second) (y := 1#usize) (by have := valid.second; scalar_tac))
      obtain ⟨next_first, first_call, first_value⟩ := spec_imp_exists
        (Usize.add_spec (x := state.first) (y := 1#usize) (by have := valid.first; scalar_tac))
      obtain ⟨next_channel, channel_call, channel_value⟩ := spec_imp_exists
        (Usize.add_spec (x := state.channel) (y := 1#usize) (by have := valid.channel; scalar_tac))
      obtain ⟨batches, batches_call, batches_value⟩ := spec_imp_exists
        (U64.add_spec (x := state.completed_batches) (y := 1#u64) (by scalar_tac))
      have second_eq : next_second.val = state.second.val+1 := by simpa using second_value
      have first_eq : next_first.val = state.first.val+1 := by simpa using first_value
      have channel_eq : next_channel.val = state.channel.val+1 := by simpa using channel_value
      have batches_eq : batches.val = state.completed_batches.val+1 := by simpa using batches_value
      simp only [bind_tc_ok]
      rw [moments_call, bind_tc_ok, second_call, bind_tc_ok, moment_size_call, bind_tc_ok]
      change (do
        let pair ← if next_second = sizeWord state.channel then do
          let first ← state.first + 1#usize
          ok (first, first)
          else ok (state.first, next_second)
        let cursor ← if pair.1 = sizeWord state.channel then do
          let channel ← state.channel + 1#usize
          ok (channel, 0#usize, 0#usize)
          else ok (state.channel, pair.1, pair.2)
        let stage ← if cursor.1 = 3#usize then ok (ResidualStage.Scale, 0#usize, 0#usize)
          else ok (ResidualStage.Moments, state.index, cursor.1)
        let batches ← state.completed_batches + 1#u64
        ok (core.result.Result.Ok (E := ResidualTerminal) (), { state with
          workspace := { state.workspace with moments := state.workspace.moments.set state.channel sum }
          stage := stage.1
          index := stage.2.1
          channel := stage.2.2
          first := cursor.2.1
          second := cursor.2.2
          completed_batches := batches })) ⦃ returned => StepMeaning state valid returned ⦄
      by_cases row_end : next_second = sizeWord state.channel
      · have row_eq : state.second.val+1 = coefficientCount state.channel := by
          have equal := congrArg (fun word : Usize => word.val) row_end
          simpa only [sizeWord_value, second_eq] using equal
        simp only [if_pos row_end, first_call, bind_tc_ok]
        by_cases channel_end : next_first = sizeWord state.channel
        · have end_eq : state.first.val+1 = coefficientCount state.channel := by
            have equal := congrArg (fun word : Usize => word.val) channel_end
            simpa only [sizeWord_value, first_eq] using equal
          simp only [if_pos channel_end, channel_call, bind_tc_ok]
          by_cases last : next_channel = 3#usize
          · have last_eq : state.channel.val+1 = 3 := by
              have equal := congrArg (fun word : Usize => word.val) last
              simpa only [channel_eq, show (3#usize : Usize).val = 3 from rfl] using equal
            simp only [if_pos last, bind_tc_ok, batches_call, spec_ok]
            exact ⟨rfl, batches_eq, ⟨sum, rfl, sum_value⟩,
              .complete row_eq end_eq last_eq rfl rfl rfl rfl rfl⟩
          · have next_inside : state.channel.val+1 < 3 := by
              have distinct : next_channel.val ≠ 3 := fun equal => last (UScalar.eq_of_val_eq equal)
              have := valid.channel
              omega
            simp only [if_neg last, bind_tc_ok, batches_call, spec_ok]
            exact ⟨rfl, batches_eq, ⟨sum, rfl, sum_value⟩,
              .channel row_eq end_eq next_inside rfl channel_eq rfl rfl rfl⟩
        · have first_inside : state.first.val+1 < coefficientCount state.channel := by
            have distinct : next_first.val ≠ coefficientCount state.channel := by
              intro equal
              exact channel_end (UScalar.eq_of_val_eq (equal.trans (sizeWord_value state.channel).symm))
            have := valid.first
            omega
          have current_not_last : state.channel ≠ 3#usize := by
            intro equal
            have := valid.channel
            rw [equal] at this
            contradiction
          rw [if_neg channel_end, bind_tc_ok]
          simp only [if_neg current_not_last, bind_tc_ok, batches_call, spec_ok]
          exact ⟨rfl, batches_eq, ⟨sum, rfl, sum_value⟩,
            .row row_eq first_inside rfl rfl first_eq first_eq rfl⟩
      · have second_inside : state.second.val+1 < coefficientCount state.channel := by
          have distinct : next_second.val ≠ coefficientCount state.channel := by
            intro equal
            exact row_end (UScalar.eq_of_val_eq (equal.trans (sizeWord_value state.channel).symm))
          have := valid.second
          omega
        have first_not_end : state.first ≠ sizeWord state.channel := by
          intro equal
          have := valid.first
          rw [equal, sizeWord_value] at this
          omega
        have current_not_last : state.channel ≠ 3#usize := by
          intro equal
          have := valid.channel
          rw [equal] at this
          contradiction
        rw [if_neg row_end, bind_tc_ok]
        rw [if_neg first_not_end, bind_tc_ok]
        simp only [if_neg current_not_last, bind_tc_ok, batches_call, spec_ok]
        exact ⟨rfl, batches_eq, ⟨sum, rfl, sum_value⟩,
          .pair second_inside rfl rfl rfl second_eq rfl⟩

theorem initial_moments (state : State) (stage : state.stage = .Moments)
    (channel : state.channel = 0#usize) (first : state.first = 0#usize) (second : state.second = 0#usize)
    (zero : ∀ c (bound : c.val < 3), SignedArithmetic.denote (momentAt state.workspace.moments c bound) = 0) :
    MomentInvariant state := by
  have positive := (coefficientCount_bounds state.channel).1
  refine ⟨⟨by rw [channel]; decide, by rw [first, second], ?_⟩, stage, ?_⟩
  · simpa only [second, show (0#usize : Usize).val = 0 from rfl] using positive
  · intro c bound
    rw [zero]
    simp only [expected, channel, first, second, show (0#usize : Usize).val = 0 from rfl,
      Nat.not_lt_zero, ↓reduceIte, triangularPrefix_zero]
    split_ifs <;> rfl

private theorem expected_reindex (workspace : Workspace) (current channel : Usize)
    (first second next_first next_second : Nat)
    (prefix_eq : triangularPrefix (pairTerm workspace current) first (second+1) =
      triangularPrefix (pairTerm workspace current) next_first next_second) :
    (if current = channel then triangularPrefix (pairTerm workspace channel) first (second+1)
      else expected workspace current first second channel) =
      expected workspace current next_first next_second channel := by
  by_cases same : current = channel
  · subst channel
    simpa only [if_pos rfl, expected, Nat.lt_irrefl, ↓reduceIte] using prefix_eq
  · have distinct : channel.val ≠ current.val := by
      intro equal
      exact same (UScalar.eq_of_val_eq equal.symm)
    simp only [if_neg same, expected, if_neg distinct]

private theorem expected_channel (workspace : Workspace) (current next channel : Usize)
    (first second : Nat) (successor : next.val = current.val+1)
    (prefix_eq : triangularPrefix (pairTerm workspace current) first (second+1) =
      triangularTotal (pairTerm workspace current)) :
    (if current = channel then triangularPrefix (pairTerm workspace channel) first (second+1)
      else expected workspace current first second channel) =
      expected workspace next 0 0 channel := by
  by_cases same : current = channel
  · subst channel
    have earlier : current.val < next.val := by omega
    simpa only [expected, if_pos earlier, Nat.lt_irrefl, ↓reduceIte] using prefix_eq
  · have distinct : channel.val ≠ current.val := by
      intro equal
      exact same (UScalar.eq_of_val_eq equal.symm)
    rw [if_neg same]
    unfold expected
    simp only [if_neg distinct, triangularPrefix_zero]
    split_ifs <;> omega

private theorem Advanced.sums {before after : State} (invariant : MomentInvariant before)
    (advanced : Advanced before invariant.toCursorValid after)
    (channel : Usize) (bound : channel.val < 3) :
    SignedArithmetic.denote (momentAt after.workspace.moments channel bound) =
      if before.channel = channel then
        triangularPrefix (pairTerm before.workspace channel) before.first.val (before.second.val+1)
      else expected before.workspace before.channel before.first.val before.second.val channel := by
  obtain ⟨value, moments, value_eq⟩ := advanced.moments
  rw [moments, momentAt_set]
  by_cases same : before.channel = channel
  · subst channel
    rw [if_pos rfl, if_pos rfl, value_eq, invariant.sums]
    simp only [expected, Nat.lt_irrefl, ↓reduceIte, currentTerm]
    exact (triangularPrefix_next _ invariant.ordered invariant.second).symm
  · rw [if_neg same, if_neg same, invariant.sums]

private theorem Frame.expected {before after : State} (frame : Frame before after)
    (current channel : Usize) (first second : Nat) :
    expected after.workspace current first second channel =
      expected before.workspace current first second channel := by
  unfold MomentTraversal.expected
  rw [Frame.pairTerm frame channel]

private theorem prefix_complete {state : State} (valid : CursorValid state)
    (row_end : state.second.val+1 = coefficientCount state.channel)
    (channel_end : state.first.val+1 = coefficientCount state.channel) :
    triangularPrefix (pairTerm state.workspace state.channel) state.first.val (state.second.val+1) =
      triangularTotal (pairTerm state.workspace state.channel) := by
  rw [row_end, triangularPrefix_row _ valid.first, channel_end]
  rfl

/-- One successful source step preserves the signed prefix, or finishes all
three channels and enters the native Scale stage with its reset cursor. -/
theorem Advanced.preserves {before after : State} (invariant : MomentInvariant before)
    (advanced : Advanced before invariant.toCursorValid after) :
    MomentInvariant after ∨ Completed after := by
  have sums := Advanced.sums invariant advanced
  have terms := Frame.pairTerm advanced.frame
  cases advanced.cursor with
  | pair inside stage channel first second index =>
    left
    refine ⟨⟨by rw [channel]; exact invariant.channel,
      by rw [first, second]; have := invariant.ordered; omega,
      by rw [channel, second]; exact inside⟩, stage, ?_⟩
    intro c bound
    rw [sums c bound, Frame.expected advanced.frame, channel, first, second]
    exact expected_reindex _ _ _ _ _ _ _ rfl
  | row row_end inside stage channel first second index =>
    left
    refine ⟨⟨by rw [channel]; exact invariant.channel,
      by rw [first, second], by rw [channel, second]; exact inside⟩, stage, ?_⟩
    intro c bound
    rw [sums c bound, Frame.expected advanced.frame, channel, first, second]
    apply expected_reindex
    rw [row_end, triangularPrefix_row _ invariant.first]
  | channel row_end channel_end inside stage channel first second index =>
    left
    refine ⟨⟨by rw [channel]; exact inside, by rw [first, second], ?_⟩, stage, ?_⟩
    · rw [second]
      exact (coefficientCount_bounds after.channel).1
    · intro c bound
      rw [sums c bound, Frame.expected advanced.frame, first, second]
      exact expected_channel _ _ _ _ _ _ channel (prefix_complete invariant.toCursorValid row_end channel_end)
  | complete row_end channel_end last stage channel first second index =>
    right
    refine ⟨stage, channel, index, first, second, ?_⟩
    intro c bound
    rw [sums c bound, terms c]
    by_cases same : before.channel = c
    · subst c
      rw [if_pos rfl]
      exact prefix_complete invariant.toCursorValid row_end channel_end
    · rw [if_neg same]
      have earlier : c.val < before.channel.val := by
        have distinct : c.val ≠ before.channel.val := fun equal => same (UScalar.eq_of_val_eq equal.symm)
        omega
      exact if_pos earlier

def Preserved (before : State) (invariant : MomentInvariant before)
    (returned : core.result.Result Unit ResidualTerminal × State) : Prop :=
  match returned.1 with
  | .Err refusal => refusal = .ArithmeticCapacity .Moments ∧ returned.2 = before
  | .Ok _ => Advanced before invariant.toCursorValid returned.2 ∧
      (MomentInvariant returned.2 ∨ Completed returned.2)

/-- The actual call preserves the prefix on success and keeps the entire
prior state on either checked arithmetic refusal. -/
theorem step_preserves (receipt : free_surface.response.Receipt) (state : State)
    (invariant : MomentInvariant state)
    (counter : state.completed_batches.val < 18446744073709551615) :
    step receipt state ⦃ returned => Preserved state invariant returned ⦄ := by
  obtain ⟨⟨status, after⟩, called, meaning⟩ := spec_imp_exists
    (step_spec receipt state invariant.toCursorValid invariant.stage counter)
  rw [called, spec_ok]
  cases status with
  | Err refusal => exact meaning
  | Ok resultUnit => exact ⟨meaning, Advanced.preserves invariant meaning⟩

theorem step_successful (receipt : free_surface.response.Receipt) (state after : State)
    (invariant : MomentInvariant state)
    (counter : state.completed_batches.val < 18446744073709551615)
    (called : step receipt state = ok (.Ok (), after)) :
    Advanced state invariant.toCursorValid after ∧ (MomentInvariant after ∨ Completed after) := by
  have result := step_preserves receipt state invariant counter
  simpa only [called, spec_ok, Preserved] using result

theorem step_refused (receipt : free_surface.response.Receipt) (state after : State)
    (invariant : MomentInvariant state)
    (counter : state.completed_batches.val < 18446744073709551615) (refusal : ResidualTerminal)
    (called : step receipt state = ok (.Err refusal, after)) :
    refusal = .ArithmeticCapacity .Moments ∧ after = state := by
  have result := step_preserves receipt state invariant counter
  simpa only [called, spec_ok, Preserved] using result

/-- The last upper-triangle pair in the last channel forces native Scale;
no property of the returned stage or moments is supplied by the caller. -/
theorem completed_moments (receipt : free_surface.response.Receipt) (state after : State)
    (invariant : MomentInvariant state)
    (counter : state.completed_batches.val < 18446744073709551615)
    (last_pair : state.second.val+1 = coefficientCount state.channel)
    (last_row : state.first.val+1 = coefficientCount state.channel)
    (last_channel : state.channel.val+1 = 3)
    (called : step receipt state = ok (.Ok (), after)) :
    Completed after := by
  obtain ⟨advanced, preserved⟩ := step_successful receipt state after invariant counter called
  have scale : after.stage = .Scale := by
    cases advanced.cursor with
    | pair inside _ _ _ _ _ => omega
    | row _ inside _ _ _ _ _ => omega
    | channel _ _ inside _ _ _ _ _ => omega
    | complete _ _ _ stage _ _ _ _ => exact stage
  rcases preserved with continuing | complete
  · have impossible := continuing.stage.symm.trans scale
    cases impossible
  · exact complete

end
end Navier.FreeSurfaceResponseResidualSource.MomentTraversal
