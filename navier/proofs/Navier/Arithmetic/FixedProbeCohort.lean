import Navier.Arithmetic.FixedProbeInterval

/-! Successful source cohort accumulation and exact stored-word uniformity. -/

namespace Navier.SourceProofs.Arithmetic.FixedProbeCohort

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundEnclosure
open Navier.SourceProofs.Handoff.Rounding
open hybrid.reference_episode.fixed_probe.check

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local notation "q" => UpperBoundEnclosure.value

/-- The original stored words, decoded exactly in binary64 units. -/
def prefixMass (words : Slice Std.U64) (count : Nat) : ℚ :=
  ∑ cell ∈ Finset.range count, q words.val[cell]!

def exactMass (words : Slice Std.U64) : ℚ := prefixMass words words.val.length

private theorem prefixMass_succ (words : Slice Std.U64) (count : Nat) :
    prefixMass words (count + 1) = prefixMass words count + q words.val[count]! :=
  Finset.sum_range_succ _ count

structure MassAccount (words : Slice Std.U64)
    (total : reference.observation.upper.UpperBound) : Prop where
  finite : FiniteWord total.bits
  admitted : ∀ cell, cell < words.val.length → Word.Admitted words.val[cell]!
  enclosure : exactMass words ≤ q total.bits

abbrev MassState := core.slice.iter.Iter Std.U64 × reference.observation.upper.UpperBound

private structure MassPrefix (words : Slice Std.U64) (state : MassState) : Prop where
  slice : state.1.slice = words
  count : state.1.i ≤ words.val.length
  finite : FiniteWord state.2.bits
  admitted : ∀ cell, cell < state.1.i → Word.Admitted words.val[cell]!
  enclosure : prefixMass words state.1.i ≤ q state.2.bits

def MassReplyAccount (words : Slice Std.U64) :
    core.result.Result reference.observation.upper.UpperBound
      hybrid.reference_episode.fixed_probe.Fault → Prop
  | .Ok total => MassAccount words total
  | .Err _ => True

private theorem initial_bound_spec (word : Std.U64) :
    bound word .InitialAmount ⦃ returned =>
      match returned with
      | .Ok amount => Word.Admitted word ∧ FiniteWord amount.bits ∧ q amount.bits = q word
      | .Err _ => True ⦄ := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (UpperBoundWrappers.from_bits_spec word)
  cases reply with
  | Ok amount =>
    simp! only [bound, called, bind_tc_ok, core.result.Result.map_err, spec_ok]
    refine ⟨contract.1, contract.2.2.1, ?_⟩
    unfold UpperBoundEnclosure.value
    rw [contract.2.2.2]
  | Err error =>
    simp! [bound, called, core.result.Result.map_err,
      bound.closure.Insts.CoreOpsFunctionFnOnceTupleBoundErrorFault.call_once,
      arithmetic, spec_ok]

private theorem checked_add_spec (left right : reference.observation.upper.UpperBound)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits) :
    add left right ⦃ returned =>
      match returned with
      | .Ok total => FiniteWord total.bits ∧ q left.bits + q right.bits ≤ q total.bits
      | .Err _ => True ⦄ := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundWrappers.add_spec left right finite_left finite_right)
  cases reply with
  | Ok total =>
    simp! only [add, called, bind_tc_ok, core.result.Result.map_err, spec_ok]
    refine ⟨contract.1, ?_⟩
    simpa only [productValue_add, productValue_word] using least_upper contract
  | Err error =>
    simp! [add, called, core.result.Result.map_err,
      add.closure.Insts.CoreOpsFunctionFnOnceTupleBoundErrorFault.call_once,
      arithmetic, spec_ok]

private theorem iterator_some (words : Slice Std.U64) (iter : core.slice.iter.Iter Std.U64)
    (slice : iter.slice = words) (inside : iter.i < words.val.length) :
    core.slice.iter.IteratorSliceIter.next iter =
      ok (some words.val[iter.i]!, ⟨words, iter.i + 1⟩) := by
  cases iter
  simp_all! [core.slice.iter.IteratorSliceIter.next, getElem!_pos, Slice.getElem_Nat_eq]
  rfl

private theorem iterator_none (words : Slice Std.U64) (iter : core.slice.iter.Iter Std.U64)
    (slice : iter.slice = words) (finished : iter.i = words.val.length) :
    core.slice.iter.IteratorSliceIter.next iter = ok (none, iter) := by
  cases iter
  simp_all! [core.slice.iter.IteratorSliceIter.next]

private theorem mass_loop_spec (words : Slice Std.U64) (state : MassState)
    (prior : MassPrefix words state) :
    mass_loop state.1 state.2 ⦃ MassReplyAccount words ⦄ := by
  unfold mass_loop
  apply loop.spec_decr_nat
    (measure := fun current : MassState => words.val.length - current.1.i)
    (inv := MassPrefix words)
    (post := MassReplyAccount words)
    (body := fun current : MassState => mass_loop.body current.1 current.2)
    (x := state)
  · rintro ⟨iter, total⟩ valid
    dsimp only
    by_cases inside : iter.i < words.val.length
    · have advanced := iterator_some words iter valid.slice inside
      obtain ⟨amount_reply, amount_call, amount_contract⟩ :=
        spec_imp_exists (initial_bound_spec words.val[iter.i]!)
      simp! only [mass_loop.body, advanced, bind_tc_ok, amount_call]
      cases amount_reply with
      | Err error =>
        simp! [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, MassReplyAccount, spec_ok]
      | Ok amount =>
        obtain ⟨sum_reply, sum_call, sum_contract⟩ := spec_imp_exists
          (checked_add_spec total amount valid.finite amount_contract.2.1)
        simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, sum_call]
        cases sum_reply with
        | Err error =>
          simp! [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, MassReplyAccount, spec_ok]
        | Ok next_total =>
          simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
          refine ⟨⟨rfl, by change iter.i + 1 ≤ words.val.length; omega,
            sum_contract.1, ?_, ?_⟩, ?_⟩
          · intro cell processed
            change cell < iter.i + 1 at processed
            by_cases earlier : cell < iter.i
            · exact valid.admitted cell earlier
            · have equal : cell = iter.i := by omega
              subst cell
              exact amount_contract.1
          · change prefixMass words (iter.i + 1) ≤ q next_total.bits
            rw [prefixMass_succ]
            have before : prefixMass words iter.i ≤ q total.bits := valid.enclosure
            have charged : q total.bits + q amount.bits ≤ q next_total.bits := sum_contract.2
            rw [amount_contract.2.2] at charged
            exact (add_le_add before (le_refl (q words.val[iter.i]!))).trans charged
          · omega
    · have finished : iter.i = words.val.length := by
        have counted := valid.count
        change iter.i ≤ words.val.length at counted
        omega
      have advanced := iterator_none words iter valid.slice finished
      simp! only [mass_loop.body, advanced, bind_tc_ok, spec_ok, MassReplyAccount]
      refine ⟨valid.finite, ?_, ?_⟩
      · simpa only [finished] using valid.admitted
      · simpa only [exactMass, finished] using valid.enclosure
  · exact prior

/-- Fault outcomes remain possible; successful source accumulation admits every original word. -/
theorem mass_spec (words : Slice Std.U64) : mass words ⦃ MassReplyAccount words ⦄ := by
  simp only [mass, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok]
  apply mass_loop_spec words (⟨words, 0⟩, reference.observation.upper.UpperBound.ZERO)
  refine ⟨rfl, Nat.zero_le _, ?_, ?_, ?_⟩
  · simpa only [reference.observation.upper.UpperBound.ZERO] using UpperBoundWrappers.zero_least.1
  · intro cell impossible
    change cell < 0 at impossible
    omega
  · simp only [prefixMass, Finset.range_zero, Finset.sum_empty,
      reference.observation.upper.UpperBound.ZERO, value_zero, le_refl]

/-- The finite returned ceiling encloses the exact sum of the original decoded words. -/
theorem mass_successful_account (words : Slice Std.U64)
    (total : reference.observation.upper.UpperBound)
    (actual : mass words = ok (.Ok total)) : MassAccount words total := by
  simpa only [actual, spec_ok, MassReplyAccount] using mass_spec words

/-- Equality uses original words, including their sign bit. -/
def AllEqualToHead (field : Slice Std.U64) : Prop :=
  ∀ cell, cell < field.val.length → field.val[cell]! = field.val[0]!

private structure UniformPrefix (field : Slice Std.U64) (state : Std.Usize × Bool) : Prop where
  positive : 1 ≤ state.1.val
  checked : state.2 = true ↔
    ∀ cell, cell < state.1.val → cell < field.val.length → field.val[cell]! = field.val[0]!

private theorem slice_read (field : Slice Std.U64) (cell : Std.Usize)
    (inside : cell.val < field.val.length) :
    Slice.index_usize field cell = ok field.val[cell.val]! := by
  obtain ⟨word, called, represented⟩ := spec_imp_exists
    (Slice.index_usize_spec field cell inside)
  have same : word = field.val[cell.val]! := by
    rw [getElem!_pos field.val cell.val inside]
    exact represented
  simpa only [same] using called

private theorem uniform_loop_spec (field : Slice Std.U64) (state : Std.Usize × Bool)
    (prior : UniformPrefix field state) :
    uniform_loop field state.1 state.2 ⦃ returned => returned = true ↔ AllEqualToHead field ⦄ := by
  unfold uniform_loop
  apply loop.spec_decr_nat
    (measure := fun current : Std.Usize × Bool => field.val.length - current.1.val)
    (inv := UniformPrefix field)
    (post := fun returned => returned = true ↔ AllEqualToHead field)
    (body := fun current : Std.Usize × Bool => uniform_loop.body field current.1 current.2)
    (x := state)
  · rintro ⟨cell, same⟩ valid
    dsimp only
    by_cases inside : cell.val < field.val.length
    · have active : cell < Slice.len field := by scalar_tac
      cases same with
      | false =>
        simp only [uniform_loop.body, if_pos active, Bool.false_eq_true, ↓reduceIte,
          spec_ok, Bool.false_eq_true, false_iff]
        intro all
        have impossible := valid.checked.mpr (fun index _ in_field => all index in_field)
        cases impossible
      | true =>
        have positive := valid.positive
        have field_bound := field.property
        have read_cell := slice_read field cell inside
        have read_head := slice_read field 0#usize (by change 0 < field.val.length; omega)
        change Slice.index_usize field 0#usize = ok field.val[0]! at read_head
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = cell.val + 1 := by scalar_tac
        have body_eq : uniform_loop.body field cell true =
            ok (.cont (next, decide (field.val[cell.val]! = field.val[0]!))) := by
          simp only [uniform_loop.body, if_pos active, ↓reduceIte, read_cell, read_head,
            advanced, bind_tc_ok]
        rw [body_eq, spec_ok]
        refine ⟨⟨by change 1 ≤ next.val; omega, ?_⟩, ?_⟩
        · change decide (field.val[cell.val]! = field.val[0]!) = true ↔ _
          rw [decide_eq_true_eq]
          constructor
          · intro at_cell index processed in_field
            by_cases earlier : index < cell.val
            · exact valid.checked.mp rfl index earlier in_field
            · have equal : index = cell.val := by
                change index < next.val at processed
                omega
              simpa only [equal] using at_cell
          · intro all
            exact all cell.val (by change cell.val < next.val; omega) inside
        · change field.val.length - next.val < field.val.length - cell.val
          omega
    · have inactive : ¬cell < Slice.len field := by scalar_tac
      have past : field.val.length ≤ cell.val := by omega
      simp only [uniform_loop.body, if_neg inactive, spec_ok]
      constructor
      · intro same_true index in_field
        exact valid.checked.mp same_true index (by change index < cell.val; omega) in_field
      · intro all
        exact valid.checked.mpr (fun index _ in_field => all index in_field)
  · exact prior

/-- The actual checker terminates, and returns true exactly when every original entry equals its head. -/
theorem uniform_spec (field : Slice Std.U64) :
    uniform field ⦃ returned => returned = true ↔ AllEqualToHead field ⦄ := by
  unfold uniform
  apply uniform_loop_spec field (1#usize, true)
  refine ⟨by decide, ?_⟩
  constructor
  · intro _ cell before _
    change cell < 1 at before
    have equal : cell = 0 := by omega
    subst cell
    rfl
  · intro _
    rfl

theorem uniform_successful_characterization (field : Slice Std.U64) (returned : Bool)
    (actual : uniform field = ok returned) :
    returned = true ↔ field.val.length = 0 ∨
      (0 < field.val.length ∧ ∀ cell, cell < field.val.length → field.val[cell]! = field.val[0]!) := by
  have checked : returned = true ↔ AllEqualToHead field := by
    simpa only [actual, spec_ok] using uniform_spec field
  rw [checked]
  constructor
  · intro all
    by_cases empty : field.val.length = 0
    · exact Or.inl empty
    · exact Or.inr ⟨by omega, all⟩
  · rintro (empty | ⟨_, all⟩)
    · intro cell inside
      omega
    · exact all

theorem uniform_true_iff (field : Slice Std.U64) :
    uniform field = ok true ↔ AllEqualToHead field := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists (uniform_spec field)
  constructor
  · intro actual
    have same := Result.ok.inj (called.symm.trans actual)
    rw [same] at checked
    exact checked.mp rfl
  · intro all
    have same := checked.mpr all
    simpa only [same] using called

end Navier.SourceProofs.Arithmetic.FixedProbeCohort

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohort.mass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohort.mass_spec
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohort.mass_successful_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohort.mass_successful_account
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohort.uniform_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohort.uniform_spec
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohort.uniform_successful_characterization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohort.uniform_successful_characterization
/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeCohort.uniform_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeCohort.uniform_true_iff
