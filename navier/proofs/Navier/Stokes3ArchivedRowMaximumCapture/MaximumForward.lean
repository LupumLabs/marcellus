import Navier.Stokes3ArchivedRowMaximumCapture.InputIndex

/-! Forward adequacy of the emitted fixed-fixture near traversal. -/

open Aeneas Aeneas.Std Result WP ControlFlow
open NavierStokes3MixedCoreCapture

namespace NavierStokes3ArchivedRowMaximumCapture

open cartesian.stokes3.certificate.observation.row
open NavierStokes3MixedCoreCapture.cartesian.stokes3.certificate.observation.row.mixed_core
  (Refusal Q40 mixed_core_q40)

set_option autoImplicit false

private abbrev Cursor := core.ops.range.Range I32
private abbrev Native (α : Type) := core.result.Result α Refusal

/-- The ordered list supplies an actual successful reply at every indicated box slot.
A `none` entry requires the same emitted price call to return a miss. -/
def MatchesSlots (start : ℤ) (slots : List (Option I128)) : Prop :=
  ∀ (k : Fin slots.length) (i : I32), i.val = start + (k.val : ℤ) →
    ∃ a : ModeWords, mixed_core.input_at i = ok a ∧ mixed_core_q40 a = ok (.Ok slots[k])

/-- Expected peak, with the source order and its strict replacement rule. -/
def slotPeak (peak : I128) : List (Option I128) → I128
  | [] => peak
  | none :: rest => slotPeak peak rest
  | some cost :: rest => slotPeak (if cost > peak then cost else peak) rest

private theorem unroll (iter : Cursor) (count : U16) (peak : I128) :
    mixed_core.fixture_maximum_loop iter count peak =
      match mixed_core.fixture_maximum_loop.body iter count peak with
      | .ok (.cont (next, grown, price)) => mixed_core.fixture_maximum_loop next grown price
      | .ok (.done result) => ok result
      | .fail error => .fail error
      | .div => .div := by
  unfold mixed_core.fixture_maximum_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases mixed_core.fixture_maximum_loop.body iter count peak with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done result => rfl
    | cont state => rcases state with ⟨next, grown, price⟩; rfl

private theorem next_none (iter : Cursor) (finished : iter.end.val ≤ iter.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (none, iter) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, core.cmp.PartialOrdI32,
    core.cmp.impls.PartialOrdI32.lt, bind_tc_ok]
  simp [show ¬ iter.start.val < iter.end.val from by omega]

private theorem next_some (iter : Cursor) (inside : iter.start.val < iter.end.val) :
    ∃ next, core.iter.range.IteratorRange.next core.iter.range.StepI32 iter =
      ok (some iter.start, next) ∧ next.start.val = iter.start.val + 1 ∧ next.end = iter.end := by
  have safe : iter.start.val + (1#usize).val ≤ IScalar.max .I32 := by scalar_tac
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, core.cmp.PartialOrdI32,
    core.cmp.impls.PartialOrdI32.lt, bind_tc_ok]
  simp only [inside, decide_true, ↓reduceIte, core.clone.impls.CloneI32.clone, bind_tc_ok,
    core.iter.range.IScalarStep.forward_checked, safe, ↓reduceDIte]
  exact ⟨_, rfl, by simp, rfl⟩

private def PriceOK (price : I128) : Prop :=
  0 ≤ price.val ∧ 100 * price.val < 46 * 2 ^ 40

private theorem bump (count : U16) (room : count.val < 7657) :
    ∃ grown, U16.checked_add count 1#u16 = some grown ∧ grown.val = count.val + 1 := by
  have fit : count.val + (1#u16 : U16).val ≤ U16.max := by
    change count.val + 1 ≤ U16.max
    norm_num [U16.max_eq]
    omega
  have meaning := U16.checked_add_bv_spec count 1#u16
  cases step : U16.checked_add count 1#u16 with
  | none => rw [step] at meaning; exact (not_lt_of_ge fit meaning).elim
  | some grown => rw [step] at meaning; exact ⟨grown, rfl, meaning.2.1⟩

private theorem accepted_final (iter : Cursor) (peak : I128)
    (finished : iter.end.val ≤ iter.start.val) (price : PriceOK peak) :
    mixed_core.fixture_maximum_loop iter 584#u16 peak =
      ok (.Ok ({ count := 584#u16, q40 := peak } : mixed_core.Maximum)) := by
  obtain ⟨nn, strict⟩ := price
  have lo : I128.min ≤ (100#i128 : I128).val * peak.val := by
    norm_num [I128.min_eq]
    omega
  have hi : (100#i128 : I128).val * peak.val ≤ I128.max := by
    norm_num [I128.max_eq] at strict ⊢
    omega
  obtain ⟨value, product, meaning⟩ := spec_imp_exists
    (I128.mul_spec (x := 100#i128) (y := peak) lo hi)
  change IScalar.mul (100#i128 : I128) peak = ok value at product
  have multiplied : mixed_core.mul 100#i128 peak = ok (.Ok value) := by
    rw [mixed_core.mul, I128.checked_mul, Aeneas.Std.core.num.checked_mul_IScalar, product]
    rfl
  have count : mixed_core.CANDIDATE_COUNT = 584#u16 := by unfold mixed_core.CANDIDATE_COUNT; rfl
  have q40 : Q40 = ok 1099511627776#i128 := by unfold Q40; with_unfolding_all rfl
  have cap : 46#i128 * 1099511627776#i128 = ok 50577534877696#i128 :=
    by with_unfolding_all rfl
  have below : ¬ value ≥ 50577534877696#i128 := by
    change ¬ 50577534877696 ≤ value.val
    rw [meaning]
    exact not_le_of_gt strict
  rw [unroll]
  simp only [mixed_core.fixture_maximum_loop.body, next_none iter finished, count, bne_self_eq_false,
    bind_tc_ok, Bool.false_eq_true, if_false, multiplied, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
    q40, cap, if_neg below]
  rfl

private def afterPrice (next : Cursor) (count : U16) (peak : I128)
    (r : Native (Option I128)) :
    Result (ControlFlow (Cursor × U16 × I128) (Native mixed_core.Maximum)) := do
  let branch ← core.result.Result.Insts.CoreOpsTry.branch r
  match branch with
  | .Continue choice =>
    match choice with
    | none => ok (.cont (next, count, peak))
    | some cost =>
      let option ← lift (U16.checked_add count 1#u16)
      let bumped ← core.option.Option.ok_or option Refusal.TraversalCount
      let counter ← core.result.Result.Insts.CoreOpsTry.branch bumped
      match counter with
      | .Continue grown =>
        if cost > peak then ok (.cont (next, grown, cost)) else ok (.cont (next, grown, peak))
      | .Break residual =>
        let failed ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          mixed_core.Maximum (core.convert.FromSame Refusal) residual
        ok (.done failed)
  | .Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      mixed_core.Maximum (core.convert.FromSame Refusal) residual
    ok (.done failed)

private theorem active_body (iter next : Cursor) (count : U16) (peak : I128)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (some iter.start, next))
    (a : ModeWords) (decoded : mixed_core.input_at iter.start = ok a) :
    mixed_core.fixture_maximum_loop.body iter count peak =
      (do let r ← mixed_core_q40 a; afterPrice next count peak r) := by
  unfold mixed_core.fixture_maximum_loop.body
  rw [step, bind_tc_ok]
  change (do let words ← mixed_core.input_at iter.start
             let r ← mixed_core_q40 words
             afterPrice next count peak r) = _
  rw [decoded, bind_tc_ok]

private theorem miss_step (iter next : Cursor) (count : U16) (peak : I128)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (some iter.start, next))
    (a : ModeWords) (decoded : mixed_core.input_at iter.start = ok a)
    (priced : mixed_core_q40 a = ok (.Ok none)) :
    mixed_core.fixture_maximum_loop iter count peak =
      mixed_core.fixture_maximum_loop next count peak := by
  rw [unroll, active_body iter next count peak step a decoded, priced, bind_tc_ok]
  rfl

private theorem hit_step (iter next : Cursor) (count grown : U16) (peak cost : I128)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (some iter.start, next))
    (a : ModeWords) (decoded : mixed_core.input_at iter.start = ok a)
    (priced : mixed_core_q40 a = ok (.Ok (some cost)))
    (advance : U16.checked_add count 1#u16 = some grown) :
    mixed_core.fixture_maximum_loop iter count peak =
      mixed_core.fixture_maximum_loop next grown (if cost > peak then cost else peak) := by
  have lifted : (lift (some grown) : Result (Option U16)) = ok (some grown) := rfl
  have accepted : core.option.Option.ok_or (some grown) Refusal.TraversalCount =
      ok (.Ok grown) := rfl
  rw [unroll, active_body iter next count peak step a decoded, priced, bind_tc_ok]
  simp only [afterPrice, advance, lifted, accepted, bind_tc_ok,
    Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]
  by_cases rise : cost > peak <;> simp only [rise, if_true, if_false]

private theorem refused_step (iter next : Cursor) (count : U16) (peak : I128)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (some iter.start, next))
    (a : ModeWords) (decoded : mixed_core.input_at iter.start = ok a)
    (reason : Refusal) (refused : mixed_core_q40 a = ok (.Err reason)) :
    mixed_core.fixture_maximum_loop iter count peak = ok (.Err reason) := by
  rw [unroll, active_body iter next count peak step a decoded, refused, bind_tc_ok]
  rfl

private theorem consume_slots (slots : List (Option I128)) (iter : Cursor) (count : U16) (peak : I128)
    (last : iter.start.val + (slots.length : ℤ) ≤ iter.end.val)
    (calls : MatchesSlots iter.start.val slots)
    (counter : count.val + slots.countP Option.isSome ≤ 7657) :
    ∃ (next : Cursor) (grown : U16),
      next.start.val = iter.start.val + (slots.length : ℤ) ∧ next.end = iter.end ∧
      grown.val = count.val + slots.countP Option.isSome ∧
      mixed_core.fixture_maximum_loop iter count peak =
        mixed_core.fixture_maximum_loop next grown (slotPeak peak slots) := by
  induction slots generalizing iter count peak with
  | nil => exact ⟨iter, count, by simp, rfl, by simp, rfl⟩
  | cons choice rest ih =>
    have inside : iter.start.val < iter.end.val := by simp at last; omega
    obtain ⟨next, step, start, finish⟩ := next_some iter inside
    obtain ⟨a, decoded, priced⟩ := calls ⟨0, by simp⟩ iter.start (by simp)
    change mixed_core_q40 a = ok (.Ok choice) at priced
    have remaining : MatchesSlots next.start.val rest := by
      intro k i location
      obtain ⟨word, read, priced⟩ :=
        calls ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ i
          (by change i.val = iter.start.val + (↑(k.val + 1) : ℤ); rw [start] at location; omega)
      exact ⟨word, read, priced⟩
    have endRemaining : next.start.val + (rest.length : ℤ) ≤ next.end.val := by
      rw [finish, start]
      simp at last
      omega
    cases choice with
    | none =>
      obtain ⟨endIter, endCount, endStart, endEnd, endCountValue, tail⟩ :=
        ih next count peak endRemaining remaining (by simpa using counter)
      refine ⟨endIter, endCount, ?_, endEnd.trans finish, by simpa using endCountValue, ?_⟩
      · rw [endStart, start]
        simp
        omega
      · exact (miss_step iter next count peak step a decoded priced).trans tail
    | some cost =>
      simp only [List.countP_cons, Option.isSome_some, if_true] at counter
      obtain ⟨grown, advance, changed⟩ := bump count (by omega)
      obtain ⟨endIter, endCount, endStart, endEnd, endCountValue, tail⟩ :=
        ih next grown (if cost > peak then cost else peak)
          endRemaining remaining (by omega)
      refine ⟨endIter, endCount, ?_, endEnd.trans finish, ?_, ?_⟩
      · rw [endStart, start]
        simp
        omega
      · simp only [endCountValue, changed, List.countP_cons, Option.isSome_some, if_true]
        omega
      · exact (hit_step iter next count grown peak cost step a decoded priced advance).trans tail

private theorem peak_accepted (slots : List (Option I128)) (peak : I128)
    (prices : ∀ cost, some cost ∈ slots → PriceOK cost) (price : PriceOK peak) :
    PriceOK (slotPeak peak slots) := by
  induction slots generalizing peak with
  | nil => exact price
  | cons choice rest ih =>
    have tail : ∀ cost, some cost ∈ rest → PriceOK cost :=
      fun cost member => prices cost (List.mem_cons_of_mem _ member)
    cases choice with
    | none => exact ih peak tail price
    | some cost =>
      apply ih (if cost > peak then cost else peak) tail
      split
      · exact prices cost List.mem_cons_self
      · exact price

/-- The complete ordered replies determine the actual returned count and peak.
The length fixes all 7,657 indices. Both missed and priced slots require actual successful
calls, and the count and strict cap discharge the emitted terminal checks. -/
theorem fixture_maximum_returns_of_slots (slots : List (Option I128))
    (length : slots.length = 7657) (calls : MatchesSlots 0 slots)
    (count : slots.countP Option.isSome = 584)
    (prices : ∀ cost, some cost ∈ slots → 0 ≤ cost.val ∧ 100 * cost.val < 46 * 2 ^ 40) :
    mixed_core.fixture_maximum =
      ok (.Ok ({ count := 584#u16, q40 := slotPeak 0#i128 slots } : mixed_core.Maximum)) := by
  simp only [mixed_core.fixture_maximum, box_points, bind_tc_ok]
  obtain ⟨iter, counter, start, finish, counted, run⟩ :=
    consume_slots slots ⟨0#i32, 7657#i32⟩ 0#u16 0#i128
      (by rw [length]; decide) calls (by rw [count]; decide)
  rw [run]
  have countWord : counter = 584#u16 := by
    apply UScalar.eq_of_val_eq
    rw [counted, count]
    rfl
  rw [countWord]
  have done : iter.end.val ≤ iter.start.val := by
    rw [finish, start, length]
    decide
  exact accepted_final iter _ done (peak_accepted slots _ prices (by unfold PriceOK; decide))

/-- The first typed refusal is returned unchanged after the supplied exact prefix.
There is no need to assume or evaluate the price or the replies at later positions. -/
theorem fixture_maximum_refuses_after_slots (slots : List (Option I128))
    (length : slots.length < 7657) (calls : MatchesSlots 0 slots) (reason : Refusal)
    (refused : ∀ i : I32, i.val = (slots.length : ℤ) →
      ∃ a : ModeWords, mixed_core.input_at i = ok a ∧ mixed_core_q40 a = ok (.Err reason)) :
    mixed_core.fixture_maximum = ok (.Err reason) := by
  simp only [mixed_core.fixture_maximum, box_points, bind_tc_ok]
  obtain ⟨iter, counter, start, finish, _, run⟩ :=
    consume_slots slots ⟨0#i32, 7657#i32⟩ 0#u16 0#i128
      (by change (0 : ℤ) + (slots.length : ℤ) ≤ 7657; omega) calls
      (by
        change 0 + slots.countP Option.isSome ≤ 7657
        rw [zero_add]
        exact List.countP_le_length.trans (Nat.le_of_lt length))
  rw [run]
  have location : iter.start.val = (slots.length : ℤ) := by simpa using start
  have inside : iter.start.val < iter.end.val := by
    rw [location, finish]
    change (slots.length : ℤ) < 7657
    omega
  obtain ⟨next, step, _, _⟩ := next_some iter inside
  obtain ⟨a, decoded, failed⟩ := refused iter.start location
  exact refused_step iter next counter _ step a decoded reason failed

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_returns_of_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_returns_of_slots

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_refuses_after_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_refuses_after_slots
