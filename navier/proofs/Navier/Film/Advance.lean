import Navier.Film.Band

/-! Owned-array advance: independent slot effects and completed-prefix histories. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource

namespace Navier.SourceProofs.Film.Advance

abbrev Drops (N : Usize) := Array (Option film.Drop) N
abbrev Value (N : Usize) := film.advance.Advanced N
abbrev Outcome (N : Usize) := core.result.Result (Value N) film.Refusal

def slot {N : Usize} (drops : Drops N) (index : Nat) : Option film.Drop := drops.val[index]!

def amount : Option film.Drop → Nat
  | none => 0
  | some drop => drop.volume_nl.val

def totalVolume {N : Usize} (drops : Drops N) : Nat := (drops.val.map amount).sum

def initialWork : film.Work := ⟨0#u32, 0#u32, 0#u32, 0#u32⟩

def loss (law : film.FilmLaw) (drop : film.Drop) : Nat :=
  min drop.volume_nl.val law.evaporation_nl_per_tick.val

def remainder (law : film.FilmLaw) (drop : film.Drop) : U32 :=
  U32.ofNat (drop.volume_nl.val - loss law drop)
    (by have h := Nat.sub_le drop.volume_nl.val (loss law drop); scalar_tac)

def speed (law : film.FilmLaw) (drop : film.Drop) : U16 :=
  (Band.lookup law (remainder law drop)).slide_cells_per_tick

def destinationX (wind : film.Wind) (drop : film.Drop) : Int :=
  (drop.x.val : Int) + wind.drift.val

def destinationY (law : film.FilmLaw) (drop : film.Drop) : Nat :=
  drop.y.val + (speed law drop).val

structure Effect where
  drop : Option film.Drop
  runoff : Nat
  evaporated : Nat
  moved : Bool

def transition (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind) :
    Option film.Drop → Effect
  | none => ⟨none, 0, 0, false⟩
  | some drop =>
    let volume := remainder law drop
    let lost := loss law drop
    let retained := { drop with volume_nl := volume }
    if volume.val = 0 then ⟨none, 0, lost, false⟩
    else if volume.val < law.critical_nl.val then ⟨some retained, 0, lost, false⟩
    else if (speed law drop).val = 0 ∧ wind.drift.val = 0 then ⟨some retained, 0, lost, false⟩
    else
      let x := destinationX wind drop
      let y := destinationY law drop
      if inside : 0 ≤ x ∧ x < pane.cols.val ∧ y < pane.rows.val then
        let mx := U16.ofNat x.toNat (by change x.toNat ≤ 65535; have h := pane.cols.hmax; change pane.cols.val < 65536 at h; omega)
        let my := U16.ofNat y (by change y ≤ 65535; have h := pane.rows.hmax; change pane.rows.val < 65536 at h; omega)
        ⟨some { retained with x := mx, y := my }, 0, lost, true⟩
      else ⟨none, volume.val, lost, true⟩

def Eligible (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (current : Option film.Drop) : Prop := (transition pane law wind current).moved = true

structure WorkStep (before after : film.Work) (debit : Nat) : Prop where
  arrivals : after.arrivals = before.arrivals
  merges : after.merges = before.merges
  pairs : after.pair_checks = before.pair_checks
  moves : after.moves.val = before.moves.val + debit

/-- A step commits one slot; no refusal extends this history. -/
inductive Prefix (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) : Drops N → film.Work → U64 → U64 → Usize → Prop where
  | initial : Prefix N pane law wind allowance input input initialWork 0#u64 0#u64 0#usize
  | step {drops work runoff evaporated index next charged next_runoff next_evaporated}
      (prior : Prefix N pane law wind allowance input drops work runoff evaporated index)
      (active : index.val < N.val)
      (available : work.moves.val + (transition pane law wind (slot drops index.val)).moved.toNat ≤ allowance.val)
      (charged_work : WorkStep work charged (transition pane law wind (slot drops index.val)).moved.toNat)
      (runoff_value : next_runoff.val = runoff.val + (transition pane law wind (slot drops index.val)).runoff)
      (evaporated_value : next_evaporated.val = evaporated.val + (transition pane law wind (slot drops index.val)).evaporated)
      (advanced : next.val = index.val + 1) :
      Prefix N pane law wind allowance input
        (drops.set index (transition pane law wind (slot drops index.val)).drop)
        charged next_runoff next_evaporated next

def Successful (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) (value : Value N) : Prop :=
  ∃ index, Prefix N pane law wind allowance input value.drops value.work
    value.runoff_nl value.evaporated_nl index ∧ index.val = N.val

/-- Evaporation and the in-flight remainder precede the first denied move. -/
def Refused (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) (refusal : film.Refusal) : Prop :=
  ∃ drops work runoff evaporated index original,
    Prefix N pane law wind allowance input drops work runoff evaporated index ∧
    index.val < N.val ∧ slot drops index.val = some original ∧
    Eligible pane law wind (some original) ∧ work.moves = allowance ∧
    refusal = ⟨.Moves, work⟩

def Returned (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) : Outcome N → Prop
  | .Ok value => Successful N pane law wind allowance input value
  | .Err refusal => Refused N pane law wind allowance input refusal

structure Bounds (N : Usize) (allowance : U32) (work : film.Work)
    (runoff evaporated : U64) (index : Usize) : Prop where
  index_le : index.val ≤ N.val
  arrivals : work.arrivals = 0#u32
  merges : work.merges = 0#u32
  pairs : work.pair_checks = 0#u32
  allowance_le : work.moves.val ≤ allowance.val
  visited_le : work.moves.val ≤ index.val
  ledger_le : runoff.val + evaporated.val ≤ index.val * U32.max

theorem transition_ledger (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (current : Option film.Drop) :
    amount current = amount (transition pane law wind current).drop +
      (transition pane law wind current).runoff + (transition pane law wind current).evaporated := by
  cases current with
  | none => rfl
  | some drop =>
    have h := Nat.min_le_left drop.volume_nl.val law.evaporation_nl_per_tick.val
    simp only [transition]
    split_ifs <;> (simp_all [amount, remainder, loss]; try omega)

theorem prefix_bounds {N pane law wind allowance input drops work runoff evaporated index}
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index) :
    Bounds N allowance work runoff evaporated index := by
  induction history with
  | initial => constructor <;> simp [initialWork]
  | @step drops work runoff evaporated index next charged next_runoff next_evaporated prior active available charged_work runoff_value evaporated_value advanced ih =>
    have effect := transition_ledger pane law wind (slot drops index.val)
    have word : amount (slot drops index.val) ≤ U32.max := by
      cases slot drops index.val with
      | none => simp [amount]
      | some drop => dsimp [amount]; scalar_tac
    have debit : (transition pane law wind (slot drops index.val)).moved.toNat ≤ 1 := Bool.toNat_le _
    constructor
    · omega
    · exact charged_work.arrivals.trans ih.arrivals
    · exact charged_work.merges.trans ih.merges
    · exact charged_work.pairs.trans ih.pairs
    · rw [charged_work.moves]; exact available
    · rw [charged_work.moves, advanced]; have h := ih.visited_le; omega
    · rw [runoff_value, evaporated_value, advanced, Nat.add_mul, Nat.one_mul]
      have h := ih.ledger_le
      omega

private theorem slot_set {N : Usize} (drops : Drops N) (index : Usize)
    (value : Option film.Drop) (active : index.val < N.val) (position : Nat) :
    slot (drops.set index value) position = if position = index.val then value else slot drops position := by
  by_cases same : position = index.val
  · simp only [if_pos same]
    simpa only [slot, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_eq drops index position value ⟨same.symm, by simpa [same] using active⟩
  · simp only [if_neg same]
    simpa only [slot, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_ne drops index position value (Ne.symm same)

theorem prefix_slots {N pane law wind allowance input drops work runoff evaporated index}
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index)
    (position : Nat) (valid : position < N.val) :
    slot drops position = if position < index.val then
      (transition pane law wind (slot input position)).drop else slot input position := by
  induction history generalizing position with
  | initial => simp
  | @step drops work runoff evaporated index next charged next_runoff next_evaporated prior active available charged_work runoff_value evaporated_value advanced ih =>
    rw [slot_set drops index _ active position]
    have untouched := ih index.val active
    rw [if_neg (by omega : ¬ index.val < index.val)] at untouched
    by_cases same : position = index.val
    · simp [same, untouched, advanced]
    · rw [if_neg same, ih position valid]
      have : (position < index.val) = (position < next.val) := by rw [advanced]; apply propext; omega
      simp only [this]

def processedMoves {N : Usize} (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (input : Drops N) : Nat → Nat
  | 0 => 0
  | index + 1 => processedMoves pane law wind input index +
      (transition pane law wind (slot input index)).moved.toNat

def processedRunoff {N : Usize} (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (input : Drops N) : Nat → Nat
  | 0 => 0
  | index + 1 => processedRunoff pane law wind input index +
      (transition pane law wind (slot input index)).runoff

def processedEvaporation {N : Usize} (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (input : Drops N) : Nat → Nat
  | 0 => 0
  | index + 1 => processedEvaporation pane law wind input index +
      (transition pane law wind (slot input index)).evaporated

theorem prefix_sums {N pane law wind allowance input drops work runoff evaporated index}
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index) :
    work.moves.val = processedMoves pane law wind input index.val ∧
    runoff.val = processedRunoff pane law wind input index.val ∧
    evaporated.val = processedEvaporation pane law wind input index.val := by
  induction history with
  | initial => simp [initialWork, processedMoves, processedRunoff, processedEvaporation]
  | @step drops work runoff evaporated index next charged next_runoff next_evaporated prior active available charged_work runoff_value evaporated_value advanced ih =>
    have untouched := prefix_slots prior index.val active
    rw [if_neg (by omega : ¬ index.val < index.val)] at untouched
    simp only [charged_work.moves, runoff_value, evaporated_value, untouched, advanced,
      processedMoves, processedRunoff, processedEvaporation, ih.1, ih.2.1, ih.2.2, and_self]

private theorem sum_set_balance (drops : List (Option film.Drop)) (index : Nat)
    (value : Option film.Drop) (bound : index < drops.length) :
    ((drops.set index value).map amount).sum + amount drops[index]! =
      (drops.map amount).sum + amount value := by
  induction drops generalizing index with
  | nil => simp at bound
  | cons head tail ih =>
    cases index with
    | zero => simp; omega
    | succ index =>
      have equation := ih index (by simpa using bound)
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem!_cons_succ]
      omega

theorem prefix_ledger {N pane law wind allowance input drops work runoff evaporated index}
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index) :
    totalVolume input = totalVolume drops + runoff.val + evaporated.val := by
  induction history with
  | initial => simp
  | @step drops work runoff evaporated index next charged next_runoff next_evaporated prior active available charged_work runoff_value evaporated_value advanced ih =>
    have updated : totalVolume (drops.set index (transition pane law wind (slot drops index.val)).drop) +
        amount (slot drops index.val) = totalVolume drops + amount (transition pane law wind (slot drops index.val)).drop :=
      sum_set_balance drops.val index.val _ (by simpa using active)
    have effect := transition_ledger pane law wind (slot drops index.val)
    rw [runoff_value, evaporated_value]
    omega

private theorem transition_origin {pane law wind current final}
    (live : (transition pane law wind current).drop = some final) :
    ∃ original, current = some original ∧ final.born = original.born ∧
      final.volume_nl = remainder law original := by
  cases current with
  | none => simp [transition] at live
  | some original =>
    refine ⟨original, rfl, ?_⟩
    simp only [transition] at live
    split_ifs at live <;> simp_all
    all_goals subst final
    all_goals simp

theorem prefix_no_revival {N pane law wind allowance input drops work runoff evaporated index}
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index)
    (position : Nat) (valid : position < N.val) (empty : slot input position = none) :
    slot drops position = none := by
  rw [prefix_slots history position valid, empty]
  split <;> rfl

theorem prefix_birth {N pane law wind allowance input drops work runoff evaporated index}
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index)
    (position : Nat) (valid : position < N.val) (original final : film.Drop)
    (before : slot input position = some original) (after : slot drops position = some final) :
    final.born = original.born := by
  rw [prefix_slots history position valid] at after
  split at after
  · obtain ⟨origin, at_origin, born, _⟩ := transition_origin after
    have same := Option.some.inj (at_origin.symm.trans before)
    simpa only [same] using born
  · exact congrArg film.Drop.born (Option.some.inj (after.symm.trans before))

theorem successful_properties {N pane law wind allowance input value}
    (success : Successful N pane law wind allowance input value) :
    totalVolume input = totalVolume value.drops + value.runoff_nl.val + value.evaporated_nl.val ∧
    value.work.arrivals = 0#u32 ∧ value.work.merges = 0#u32 ∧ value.work.pair_checks = 0#u32 ∧
    value.work.moves.val ≤ min allowance.val N.val ∧
    value.work.moves.val = processedMoves pane law wind input N.val ∧
    value.runoff_nl.val = processedRunoff pane law wind input N.val ∧
    value.evaporated_nl.val = processedEvaporation pane law wind input N.val ∧
    ∀ position, position < N.val → slot value.drops position =
      (transition pane law wind (slot input position)).drop := by
  obtain ⟨index, history, finished⟩ := success
  have bounds := prefix_bounds history
  have sums := prefix_sums history
  refine ⟨prefix_ledger history, bounds.arrivals, bounds.merges, bounds.pairs,
    Nat.le_min.mpr ⟨bounds.allowance_le, finished ▸ bounds.visited_le⟩,
    finished ▸ sums.1, finished ▸ sums.2.1, finished ▸ sums.2.2, ?_⟩
  intro position valid
  rw [prefix_slots history position valid, if_pos (by omega)]

private theorem processedMoves_mono {N : Usize} (pane : film.Pane) (law : film.FilmLaw)
    (wind : film.Wind) (input : Drops N) {first second : Nat} (order : first ≤ second) :
    processedMoves pane law wind input first ≤ processedMoves pane law wind input second := by
  induction order with
  | refl => rfl
  | @step second _ ih => simp only [processedMoves]; omega

theorem refused_prefix_properties {N pane law wind allowance input refusal}
    (refused : Refused N pane law wind allowance input refusal) :
    refusal.reason = .Moves ∧ refusal.work.arrivals = 0#u32 ∧
    refusal.work.merges = 0#u32 ∧ refusal.work.pair_checks = 0#u32 ∧
    refusal.work.moves = allowance ∧ allowance.val < N.val ∧
    ∃ drops runoff evaporated index original,
      Prefix N pane law wind allowance input drops refusal.work runoff evaporated index ∧
      index.val < N.val ∧ slot input index.val = some original ∧
      Eligible pane law wind (some original) ∧
      refusal.work.moves.val = processedMoves pane law wind input index.val ∧
      runoff.val = processedRunoff pane law wind input index.val ∧
      evaporated.val = processedEvaporation pane law wind input index.val ∧
      totalVolume input = totalVolume (drops.set index none) + runoff.val +
        (evaporated.val + loss law original) + (remainder law original).val ∧
      (∀ earlier, earlier < index.val → Eligible pane law wind (slot input earlier) →
        processedMoves pane law wind input earlier < allowance.val) ∧
      ∀ position, position < N.val → slot drops position =
        if position < index.val then (transition pane law wind (slot input position)).drop
        else slot input position := by
  obtain ⟨drops, work, runoff, evaporated, index, original, history, active, at_original,
    eligible, exhausted, equal⟩ := refused
  subst refusal
  have bounds := prefix_bounds history
  have sums := prefix_sums history
  have untouched := prefix_slots history index.val active
  rw [if_neg (by omega : ¬ index.val < index.val)] at untouched
  have original_input := untouched.symm.trans at_original
  have ledger := prefix_ledger history
  have removed : totalVolume (drops.set index none) + original.volume_nl.val = totalVolume drops := by
    have balance := sum_set_balance drops.val index.val none (by simpa using active)
    change totalVolume (drops.set index none) + amount (slot drops index.val) = totalVolume drops + amount none at balance
    simpa only [at_original, amount, Nat.add_zero] using balance
  have remainder_value : (remainder law original).val = original.volume_nl.val - loss law original := by simp [remainder]
  have loss_le : loss law original ≤ original.volume_nl.val := Nat.min_le_left _ _
  refine ⟨rfl, bounds.arrivals, bounds.merges, bounds.pairs, exhausted,
    by have h := congrArg UScalar.val exhausted; have h2 := bounds.visited_le; omega,
    drops, runoff, evaporated, index, original, history, active, original_input, eligible,
    sums.1, sums.2.1, sums.2.2, by omega, ?_, fun position valid => prefix_slots history position valid⟩
  intro earlier before moving
  have paid := processedMoves_mono pane law wind input (by omega : earlier + 1 ≤ index.val)
  have debit : (transition pane law wind (slot input earlier)).moved.toNat = 1 := by simp [Eligible] at moving; simp [moving]
  rw [processedMoves, debit, ← sums.1, exhausted] at paid
  omega

theorem transition_survivor_inside {pane law wind current final}
    (live : (transition pane law wind current).drop = some final)
    (moved : (transition pane law wind current).moved = true) :
    final.x.val < pane.cols.val ∧ final.y.val < pane.rows.val := by
  cases current with
  | none => simp [transition] at moved
  | some original =>
    simp only [transition] at live moved
    split_ifs at live moved
    all_goals simp_all
    all_goals subst final
    all_goals simp only [U16.ofNat, UScalar.ofNat, UScalar.ofNatCore_val_eq]
    all_goals omega

/-- Pinned survivors need the separate input-inside premise. Moved survivors do not. -/
theorem successful_survivors_inside {N pane law wind allowance input value}
    (success : Successful N pane law wind allowance input value)
    (inside : ∀ position original, position < N.val → slot input position = some original →
      original.x.val < pane.cols.val ∧ original.y.val < pane.rows.val) :
    ∀ position final, position < N.val → slot value.drops position = some final →
      final.x.val < pane.cols.val ∧ final.y.val < pane.rows.val := by
  intro position final valid live
  have effect := (successful_properties success).2.2.2.2.2.2.2.2 position valid
  rw [effect] at live
  cases original_slot : slot input position with
  | none => simp [original_slot, transition] at live
  | some original =>
    have original_inside := inside position original valid original_slot
    rw [original_slot] at live
    simp only [transition] at live
    split_ifs at live <;> simp_all
    all_goals subst final
    all_goals simp only [U16.ofNat, UScalar.ofNat, UScalar.ofNatCore_val_eq]
    all_goals omega

def DropSuccessful (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (original : film.Drop) (work : film.Work)
    (value : film.advance.AdvancedDrop) : Prop :=
  value.drop = (transition pane law wind (some original)).drop ∧
  value.runoff_nl.val = (transition pane law wind (some original)).runoff ∧
  value.evaporated_nl.val = (transition pane law wind (some original)).evaporated ∧
  WorkStep work value.work (transition pane law wind (some original)).moved.toNat ∧
  work.moves.val + (transition pane law wind (some original)).moved.toNat ≤ allowance.val

def DropRefused (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (original : film.Drop) (work : film.Work) (refusal : film.Refusal) : Prop :=
  Eligible pane law wind (some original) ∧ work.moves = allowance ∧ refusal = ⟨.Moves, work⟩

def DropReturned (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (original : film.Drop) (work : film.Work) :
    core.result.Result film.advance.AdvancedDrop film.Refusal → Prop
  | .Ok value => DropSuccessful pane law wind allowance original work value
  | .Err refusal => DropRefused pane law wind allowance original work refusal

private theorem work_same (work : film.Work) : WorkStep work work 0 := ⟨rfl, rfl, rfl, by simp⟩

/-- A proof-only factor for the two identical generated motion branches. -/
private def motion (drop : film.Drop) (pane : film.Pane) (wind : film.Wind)
    (speed volume lost : U32) (work : film.Work) : Result film.advance.AdvancedDrop := do
  let moves ← work.moves + 1#u32
  let x ← UScalar.hcast .I32 drop.x + core.convert.num.FromI32I16.from wind.drift
  let y ← core.convert.num.FromU32U16.from drop.y + speed
  if x < 0#i32 then ok ⟨none, volume, lost, {work with moves}⟩
  else if x ≥ UScalar.hcast .I32 pane.cols then ok ⟨none, volume, lost, {work with moves}⟩
  else if y ≥ core.convert.num.FromU32U16.from pane.rows then ok ⟨none, volume, lost, {work with moves}⟩
  else ok ⟨some {drop with x := IScalar.hcast .U16 x, y := UScalar.cast .U16 y, volume_nl := volume},
    0#u32, lost, {work with moves}⟩

private theorem motion_spec (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (original : film.Drop) (work : film.Work) (lost : U32)
    (loss_value : lost.val = loss law original)
    (nonzero : (remainder law original).val ≠ 0)
    (sliding : law.critical_nl.val ≤ (remainder law original).val)
    (moving : ¬ ((speed law original).val = 0 ∧ wind.drift.val = 0))
    (available : work.moves.val < allowance.val) :
    ∃ value, motion original pane wind
      (core.convert.num.FromU32U16.from (speed law original)) (remainder law original) lost work = ok value ∧
      DropSuccessful pane law wind allowance original work value := by
  obtain ⟨moves, moves_called, moves_value⟩ := spec_imp_exists
    (U32.add_spec (x := work.moves) (y := 1#u32) (by scalar_tac))
  have charged : WorkStep work {work with moves} 1 := ⟨rfl, rfl, rfl, by simpa using moves_value⟩
  have cx : (UScalar.hcast .I32 original.x).val = (original.x.val : Int) := by
    simpa only [lift, spec_ok] using (UScalar.hcast_inBounds_spec .I32 original.x (by scalar_tac))
  have cc : (UScalar.hcast .I32 pane.cols).val = (pane.cols.val : Int) := by
    simpa only [lift, spec_ok] using (UScalar.hcast_inBounds_spec .I32 pane.cols (by scalar_tac))
  obtain ⟨x, x_called, x_value⟩ := spec_imp_exists
    (I32.add_spec (x := UScalar.hcast .I32 original.x)
      (y := core.convert.num.FromI32I16.from wind.drift) (by scalar_tac) (by scalar_tac))
  have xv : x.val = destinationX wind original := by simpa only [cx, destinationX,
    core.convert.num.FromI32I16.from_val_eq] using x_value
  obtain ⟨y, y_called, y_value⟩ := spec_imp_exists
    (U32.add_spec (x := core.convert.num.FromU32U16.from original.y)
      (y := core.convert.num.FromU32U16.from (speed law original)) (by scalar_tac))
  have yv : y.val = destinationY law original := by simpa only [destinationY,
    core.convert.num.FromU32U16.from_val_eq] using y_value
  have effect : transition pane law wind (some original) =
      if inside : 0 ≤ destinationX wind original ∧ destinationX wind original < pane.cols.val ∧ destinationY law original < pane.rows.val then
        ⟨some {original with
          volume_nl := remainder law original
          x := U16.ofNat (destinationX wind original).toNat (by change (destinationX wind original).toNat ≤ 65535; have h := pane.cols.hmax; change pane.cols.val < 65536 at h; omega)
          y := U16.ofNat (destinationY law original) (by change destinationY law original ≤ 65535; have h := pane.rows.hmax; change pane.rows.val < 65536 at h; omega)}, 0, loss law original, true⟩
      else ⟨none, (remainder law original).val, loss law original, true⟩ := by
    simp only [transition, if_neg nonzero, if_neg (by omega : ¬ (remainder law original).val < law.critical_nl.val), if_neg moving]
  have debit : work.moves.val + 1 ≤ allowance.val := by omega
  by_cases left : x < 0#i32
  · have outside : ¬ (0 ≤ destinationX wind original ∧ destinationX wind original < pane.cols.val ∧ destinationY law original < pane.rows.val) := by change x.val < 0 at left; rw [← xv]; omega
    refine ⟨⟨none, remainder law original, lost, {work with moves}⟩, ?_, ?_⟩
    · simp only [motion, moves_called, x_called, y_called, bind_tc_ok, if_pos left]
    · simpa only [DropSuccessful, effect, dif_neg outside, loss_value, Bool.toNat_true] using
        (show True ∧ True ∧ True ∧ WorkStep work {work with moves} 1 ∧ work.moves.val + 1 ≤ allowance.val from ⟨trivial, trivial, trivial, charged, debit⟩)
  · by_cases right : x ≥ UScalar.hcast .I32 pane.cols
    · have outside : ¬ (0 ≤ destinationX wind original ∧ destinationX wind original < pane.cols.val ∧ destinationY law original < pane.rows.val) := by change (UScalar.hcast .I32 pane.cols).val ≤ x.val at right; rw [cc, xv] at right; omega
      refine ⟨⟨none, remainder law original, lost, {work with moves}⟩, ?_, ?_⟩
      · simp only [motion, moves_called, x_called, y_called, bind_tc_ok, if_neg left, if_pos right]
      · simpa only [DropSuccessful, effect, dif_neg outside, loss_value, Bool.toNat_true] using
          (show True ∧ True ∧ True ∧ WorkStep work {work with moves} 1 ∧ work.moves.val + 1 ≤ allowance.val from ⟨trivial, trivial, trivial, charged, debit⟩)
    · by_cases bottom : y ≥ core.convert.num.FromU32U16.from pane.rows
      · have outside : ¬ (0 ≤ destinationX wind original ∧ destinationX wind original < pane.cols.val ∧ destinationY law original < pane.rows.val) := by change (core.convert.num.FromU32U16.from pane.rows).val ≤ y.val at bottom; simp only [core.convert.num.FromU32U16.from_val_eq, yv] at bottom; omega
        refine ⟨⟨none, remainder law original, lost, {work with moves}⟩, ?_, ?_⟩
        · simp only [motion, moves_called, x_called, y_called, bind_tc_ok, if_neg left, if_neg right, if_pos bottom]
        · simpa only [DropSuccessful, effect, dif_neg outside, loss_value, Bool.toNat_true] using
            (show True ∧ True ∧ True ∧ WorkStep work {work with moves} 1 ∧ work.moves.val + 1 ≤ allowance.val from ⟨trivial, trivial, trivial, charged, debit⟩)
      · have inside : 0 ≤ destinationX wind original ∧ destinationX wind original < pane.cols.val ∧ destinationY law original < pane.rows.val := by
          change ¬ x.val < 0 at left
          change ¬ (UScalar.hcast .I32 pane.cols).val ≤ x.val at right
          change ¬ (core.convert.num.FromU32U16.from pane.rows).val ≤ y.val at bottom
          simp only [cc, xv] at left right
          simp only [core.convert.num.FromU32U16.from_val_eq, yv] at bottom
          omega
        have cast_x : (IScalar.hcast .U16 x).val = (destinationX wind original).toNat := by
          have value := IScalar.hcast_inBounds_spec .U16 x (by rw [xv]; simp only [UScalar.max_UScalarTy_U16_eq, U16.max_eq]; have h := pane.cols.hmax; change pane.cols.val < 65536 at h; omega)
          simp only [lift, spec_ok, xv] at value
          omega
        have cast_y : (UScalar.cast .U16 y).val = destinationY law original := by
          simpa only [lift, spec_ok, yv] using (UScalar.cast_inBounds_spec .U16 y (by rw [yv]; simp only [UScalar.max_UScalarTy_U16_eq, U16.max_eq]; have h := pane.rows.hmax; change pane.rows.val < 65536 at h; omega))
        refine ⟨⟨some {original with x := IScalar.hcast .U16 x, y := UScalar.cast .U16 y, volume_nl := remainder law original}, 0#u32, lost, {work with moves}⟩, ?_, ?_⟩
        · simp only [motion, moves_called, x_called, y_called, bind_tc_ok, if_neg left, if_neg right, if_neg bottom]
        · simp only [DropSuccessful, effect, dif_pos inside, loss_value, Bool.toNat_true]
          refine ⟨?_, rfl, trivial, charged, debit⟩
          congr 2
          · apply UScalar.eq_of_val_eq; simpa using cast_x
          · apply UScalar.eq_of_val_eq; simpa using cast_y

theorem advance_drop_spec (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (original : film.Drop) (work : film.Work)
    (admitted : work.moves.val ≤ allowance.val) :
    ∃ returned, film.advance.advance_drop original pane law wind allowance work = ok returned ∧
      DropReturned pane law wind allowance original work returned := by
  obtain ⟨lost, loss_called, loss_equal⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_U32.spec original.volume_nl law.evaporation_nl_per_tick)
  have loss_value : lost.val = loss law original := by rw [loss_equal]; simp [loss]
  obtain ⟨remaining, sub_called, sub_value, _⟩ := spec_imp_exists
    (U32.sub_spec (x := original.volume_nl) (y := lost) (by rw [loss_value]; exact Nat.min_le_left _ _))
  have remaining_eq : remaining = remainder law original := by
    apply UScalar.eq_of_val_eq
    simpa only [remainder, U32.ofNat, UScalar.ofNat, UScalar.ofNatCore_val_eq, loss_value] using sub_value
  rw [remaining_eq] at sub_called
  by_cases zero : (remainder law original).val = 0
  · have test : remainder law original = 0#u32 := by scalar_tac
    have effect : transition pane law wind (some original) = ⟨none, 0, loss law original, false⟩ := by simp only [transition, if_pos zero]
    refine ⟨.Ok ⟨none, 0#u32, lost, work⟩, ?_, ?_⟩
    · simp only [film.advance.advance_drop, loss_called, sub_called, bind_tc_ok, if_pos test]
    · change DropSuccessful pane law wind allowance original work _
      unfold DropSuccessful
      rw [effect]
      exact ⟨rfl, rfl, loss_value, work_same work, by simpa using admitted⟩
  · have test : remainder law original ≠ 0#u32 := by scalar_tac
    by_cases pinned : (remainder law original).val < law.critical_nl.val
    · have critical : ¬ remainder law original ≥ law.critical_nl := by scalar_tac
      have effect : transition pane law wind (some original) =
          ⟨some {original with volume_nl := remainder law original}, 0, loss law original, false⟩ := by
        simp only [transition, if_neg zero, if_pos pinned]
      refine ⟨.Ok ⟨some {original with volume_nl := remainder law original}, 0#u32, lost, work⟩, ?_, ?_⟩
      · simp only [film.advance.advance_drop, loss_called, sub_called, bind_tc_ok, if_neg test, if_neg critical]
      · change DropSuccessful pane law wind allowance original work _
        unfold DropSuccessful
        rw [effect]
        exact ⟨rfl, rfl, loss_value, work_same work, by simpa using admitted⟩
    · have sliding : law.critical_nl.val ≤ (remainder law original).val := by omega
      have critical : remainder law original ≥ law.critical_nl := sliding
      by_cases still : (speed law original).val = 0 ∧ wind.drift.val = 0
      · have no_speed : (Band.lookup law (remainder law original)).slide_cells_per_tick = 0#u16 := by change speed law original = 0#u16; scalar_tac
        have no_wind : wind.drift = 0#i16 := by scalar_tac
        have effect : transition pane law wind (some original) =
            ⟨some {original with volume_nl := remainder law original}, 0, loss law original, false⟩ := by
          simp only [transition, if_neg zero, if_neg pinned, if_pos still]
        refine ⟨.Ok ⟨some {original with volume_nl := remainder law original}, 0#u32, lost, work⟩, ?_, ?_⟩
        · simp only [film.advance.advance_drop, loss_called, sub_called, bind_tc_ok, if_neg test,
            if_pos critical, Band.band_eq, no_speed, no_wind, bne_self_eq_false, Bool.false_eq_true, if_false]
        · change DropSuccessful pane law wind allowance original work _
          unfold DropSuccessful
          rw [effect]
          exact ⟨rfl, rfl, loss_value, work_same work, by simpa using admitted⟩
      · have source : film.advance.advance_drop original pane law wind allowance work =
            if work.moves = allowance then ok (core.result.Result.Err (film.Refusal.mk .Moves work))
            else (do
              let value ← motion original pane wind (core.convert.num.FromU32U16.from (speed law original))
                (remainder law original) lost work
              ok (core.result.Result.Ok value)) := by
          simp only [film.advance.advance_drop, loss_called, sub_called, bind_tc_ok,
            if_neg test, if_pos critical, Band.band_eq, bne_iff_ne]
          by_cases fast : (Band.lookup law (remainder law original)).slide_cells_per_tick ≠ 0#u16
          · simp only [if_pos fast]
            simp only [motion, speed, lift, bind_tc_ok, bind_assoc_eq]
            split
            · rfl
            · simp only [bind_eq_iff]
              intro moves _ x _ y _
              split_ifs <;> rfl
          · have windy : wind.drift ≠ 0#i16 := by
              have ss : (speed law original).val = 0 := by change (Band.lookup law (remainder law original)).slide_cells_per_tick.val = 0; scalar_tac
              scalar_tac
            simp only [if_neg fast, if_pos windy]
            simp only [motion, speed, lift, bind_tc_ok, bind_assoc_eq]
            split
            · rfl
            · simp only [bind_eq_iff]
              intro moves _ x _ y _
              split_ifs <;> rfl
        have eligible : Eligible pane law wind (some original) := by
          unfold Eligible
          simp only [transition, if_neg zero, if_neg pinned, if_neg still]
          split <;> rfl
        by_cases exhausted : work.moves = allowance
        · exact ⟨.Err ⟨.Moves, work⟩, by rw [source, if_pos exhausted], eligible, exhausted, rfl⟩
        · have available : work.moves.val < allowance.val := by scalar_tac
          obtain ⟨value, called, specification⟩ := motion_spec pane law wind allowance original work lost
            loss_value zero sliding still available
          exact ⟨.Ok value, by simp only [source, if_neg exhausted, called, bind_tc_ok], specification⟩

private theorem work_unique {before first second : film.Work} {debit : Nat}
    (a : WorkStep before first debit) (b : WorkStep before second debit) : first = second := by
  cases first
  cases second
  simp only [film.Work.mk.injEq]
  exact ⟨a.arrivals.trans b.arrivals.symm, a.merges.trans b.merges.symm,
    UScalar.eq_of_val_eq (a.moves.trans b.moves.symm), a.pairs.trans b.pairs.symm⟩

private theorem drop_returned_unique {pane law wind allowance original work first second}
    (a : DropReturned pane law wind allowance original work first)
    (b : DropReturned pane law wind allowance original work second) : first = second := by
  cases first with
  | Ok first =>
    cases second with
    | Ok second =>
      apply congrArg core.result.Result.Ok
      cases first
      cases second
      simp only [film.advance.AdvancedDrop.mk.injEq]
      exact ⟨a.1.trans b.1.symm, UScalar.eq_of_val_eq (a.2.1.trans b.2.1.symm),
        UScalar.eq_of_val_eq (a.2.2.1.trans b.2.2.1.symm), work_unique a.2.2.2.1 b.2.2.2.1⟩
    | Err refusal =>
      have moved := b.1
      have exhausted := congrArg UScalar.val b.2.1
      have available := a.2.2.2.2
      simp only [Eligible] at moved
      rw [moved] at available
      simp only [Bool.toNat_true] at available
      omega
  | Err first =>
    cases second with
    | Ok second =>
      have moved := a.1
      have exhausted := congrArg UScalar.val a.2.1
      have available := b.2.2.2.2
      simp only [Eligible] at moved
      rw [moved] at available
      simp only [Bool.toNat_true] at available
      omega
    | Err second => exact congrArg core.result.Result.Err (a.2.2.trans b.2.2.symm)

theorem advance_drop_return_iff (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (original : film.Drop) (work : film.Work)
    (admitted : work.moves.val ≤ allowance.val)
    (returned : core.result.Result film.advance.AdvancedDrop film.Refusal) :
    film.advance.advance_drop original pane law wind allowance work = ok returned ↔
      DropReturned pane law wind allowance original work returned := by
  obtain ⟨witness, called, specification⟩ := advance_drop_spec pane law wind allowance original work admitted
  constructor
  · intro actual
    have equal := Result.ok.inj (called.symm.trans actual)
    exact equal ▸ specification
  · intro desired
    exact called.trans (congrArg ok (drop_returned_unique specification desired))

private theorem read_slot {N : Usize} (drops : Drops N) (index : Usize)
    (bound : index.val < N.val) : Array.index_usize drops index = ok (slot drops index.val) := by
  obtain ⟨found, called, equal⟩ := spec_imp_exists
    (Array.index_usize_spec drops index (by simpa using bound))
  have valid : index.val < drops.val.length := by simpa using bound
  rw [equal] at called
  simpa only [slot, getElem!_pos drops.val index.val valid] using called

private theorem update_eq {N : Usize} (drops : Drops N) (index : Usize)
    (value : Option film.Drop) (bound : index.val < N.val) :
    Array.update drops index value = ok (drops.set index value) := by
  obtain ⟨updated, called, equal⟩ := spec_imp_exists
    (Array.update_spec drops index value (by simpa using bound))
  simpa only [equal] using called

private theorem increment_usize (word : Usize) (bound : word.val < 64) :
    ∃ next, word + 1#usize = ok next ∧ next.val = word.val + 1 := by
  obtain ⟨next, called, equal⟩ := spec_imp_exists
    (Usize.add_spec (x := word) (y := 1#usize) (by scalar_tac))
  exact ⟨next, called, by simpa using equal⟩

private theorem body_skip {N : Usize} (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (drops : Drops N) (work : film.Work) (runoff evaporated : U64)
    (index next : Usize) (active : index.val < N.val) (empty : slot drops index.val = none)
    (advanced : index + 1#usize = ok next) :
    film.advance.evaluate_loop.body pane law wind allowance drops work runoff evaporated index =
      ok (.cont (drops, work, runoff, evaporated, next)) := by
  have condition : index < N := active
  simp only [film.advance.evaluate_loop.body, if_pos condition, read_slot drops index active,
    empty, bind_tc_ok, advanced]

private theorem body_success {N : Usize} (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (drops : Drops N) (work : film.Work) (runoff evaporated next_runoff next_evaporated : U64)
    (index next : Usize) (original : film.Drop) (value : film.advance.AdvancedDrop)
    (active : index.val < N.val) (present : slot drops index.val = some original)
    (called : film.advance.advance_drop original pane law wind allowance work = ok (.Ok value))
    (runoff_added : runoff + core.convert.num.FromU64U32.from value.runoff_nl = ok next_runoff)
    (evaporated_added : evaporated + core.convert.num.FromU64U32.from value.evaporated_nl = ok next_evaporated)
    (advanced : index + 1#usize = ok next) :
    film.advance.evaluate_loop.body pane law wind allowance drops work runoff evaporated index =
      ok (.cont (drops.set index value.drop, value.work, next_runoff, next_evaporated, next)) := by
  have condition : index < N := active
  simp only [film.advance.evaluate_loop.body, if_pos condition, read_slot drops index active,
    present, bind_tc_ok, called, core.result.Result.Insts.CoreOpsTry.branch,
    lift, runoff_added, evaporated_added, update_eq drops index value.drop active, advanced]

private theorem body_refused {N : Usize} (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (drops : Drops N) (work : film.Work) (runoff evaporated : U64)
    (index : Usize) (original : film.Drop) (refusal : film.Refusal)
    (active : index.val < N.val) (present : slot drops index.val = some original)
    (called : film.advance.advance_drop original pane law wind allowance work = ok (.Err refusal)) :
    film.advance.evaluate_loop.body pane law wind allowance drops work runoff evaporated index =
      ok (.done (.Err refusal)) := by
  have condition : index < N := active
  simp only [film.advance.evaluate_loop.body, if_pos condition, read_slot drops index active,
    present, bind_tc_ok, called, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

private theorem body_finished {N : Usize} (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (drops : Drops N) (work : film.Work) (runoff evaporated : U64)
    (index : Usize) (finished : N.val ≤ index.val) :
    film.advance.evaluate_loop.body pane law wind allowance drops work runoff evaporated index =
      ok (.done (.Ok ⟨drops, runoff, evaporated, work⟩)) := by
  have condition : ¬ index < N := Nat.not_lt.mpr finished
  simp only [film.advance.evaluate_loop.body, if_neg condition]

private theorem ledger_safety {N pane law wind allowance input drops work runoff evaporated index}
    (capacity : N.val ≤ 64)
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index)
    (active : index.val < N.val) (original : film.Drop) (value : film.advance.AdvancedDrop)
    (success : DropSuccessful pane law wind allowance original work value) :
    runoff.val + value.runoff_nl.val ≤ U64.max ∧ evaporated.val + value.evaporated_nl.val ≤ U64.max := by
  have bounds := prefix_bounds history
  have conservation := transition_ledger pane law wind (some original)
  have original_bound : original.volume_nl.val ≤ U32.max := by scalar_tac
  rw [success.2.1, success.2.2.1]
  rw [U64.max_eq]
  have ledger_bound := bounds.ledger_le
  rw [U32.max_eq] at ledger_bound original_bound
  simp only [amount] at conservation
  constructor <;> omega

private theorem prefix_skip {N pane law wind allowance input drops work runoff evaporated index next}
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index)
    (active : index.val < N.val) (empty : slot drops index.val = none)
    (advanced : next.val = index.val + 1) :
    Prefix N pane law wind allowance input drops work runoff evaporated next := by
  have bounds := prefix_bounds history
  have effect : transition pane law wind (slot drops index.val) = ⟨none, 0, 0, false⟩ := by simp [empty, transition]
  have unchanged : drops.set index none = drops := by
    have same := Array.set_getElem!_eq drops index
    change drops.set index (slot drops index.val) = drops at same
    simpa only [empty] using same
  have extended := Prefix.step history active
    (by rw [effect]; simpa using bounds.allowance_le)
    (by rw [effect]; exact work_same work)
    (next_runoff := runoff) (next_evaporated := evaporated)
    (by rw [effect]; simp) (by rw [effect]; simp) advanced
  simpa only [effect, unchanged] using extended

theorem loop_spec (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) (capacity : N.val ≤ 64)
    (drops : Drops N) (work : film.Work) (runoff evaporated : U64) (index : Usize)
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index) :
    film.advance.evaluate_loop drops pane law wind allowance work runoff evaporated index
      ⦃ returned => Returned N pane law wind allowance input returned ⦄ := by
  unfold film.advance.evaluate_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, index) => N.val - index.val)
    (inv := fun (drops, work, runoff, evaporated, index) => Prefix N pane law wind allowance input drops work runoff evaporated index)
    (post := Returned N pane law wind allowance input)
    (body := fun (drops, work, runoff, evaporated, index) => film.advance.evaluate_loop.body pane law wind allowance drops work runoff evaporated index)
    (x := (drops, work, runoff, evaporated, index))
  · rintro ⟨current, charged, drained, lost, position⟩ prior
    dsimp only
    have bounds := prefix_bounds prior
    by_cases active : position.val < N.val
    · obtain ⟨next, advanced, next_value⟩ := increment_usize position (by omega)
      cases present : slot current position.val with
      | none =>
        rw [body_skip pane law wind allowance current charged drained lost position next active present advanced]
        simp only [spec_ok]
        exact ⟨prefix_skip prior active present next_value, by omega⟩
      | some original =>
        obtain ⟨returned, called, specification⟩ := advance_drop_spec pane law wind allowance original charged bounds.allowance_le
        cases returned with
        | Ok value =>
          have safe := ledger_safety capacity prior active original value specification
          obtain ⟨next_lost, lost_added, lost_value⟩ := spec_imp_exists
            (U64.add_spec (x := lost) (y := core.convert.num.FromU64U32.from value.evaporated_nl)
              (by simpa only [core.convert.num.FromU64U32.from_val_eq] using safe.2))
          obtain ⟨next_drained, drained_added, drained_value⟩ := spec_imp_exists
            (U64.add_spec (x := drained) (y := core.convert.num.FromU64U32.from value.runoff_nl)
              (by simpa only [core.convert.num.FromU64U32.from_val_eq] using safe.1))
          rw [body_success pane law wind allowance current charged drained lost next_drained next_lost position next original value
            active present called drained_added lost_added advanced]
          simp only [spec_ok]
          rw [specification.1]
          have extended : Prefix N pane law wind allowance input
              (current.set position (transition pane law wind (slot current position.val)).drop)
              value.work next_drained next_lost next := Prefix.step prior active
                (by simpa only [present] using specification.2.2.2.2)
                (by simpa only [present] using specification.2.2.2.1)
                (by simpa only [present, core.convert.num.FromU64U32.from_val_eq, specification.2.1] using drained_value)
                (by simpa only [present, core.convert.num.FromU64U32.from_val_eq, specification.2.2.1] using lost_value) next_value
          exact ⟨by simpa only [present] using extended, by omega⟩
        | Err refusal =>
          rw [body_refused pane law wind allowance current charged drained lost position original refusal active present called]
          simp only [spec_ok]
          exact ⟨current, charged, drained, lost, position, original, prior, active, present, specification⟩
    · rw [body_finished pane law wind allowance current charged drained lost position (by omega)]
      simp only [spec_ok]
      exact ⟨position, prior, by have h := bounds.index_le; omega⟩
  · exact history

theorem evaluate_spec (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) (capacity : N.val ≤ 64) :
    ∃ returned, film.advance.evaluate input pane law wind allowance = ok returned ∧
      Returned N pane law wind allowance input returned := by
  have initial : film.Work.Insts.CoreDefaultDefault.default = ok initialWork := rfl
  simp only [film.advance.evaluate, initial, bind_tc_ok]
  exact spec_imp_exists (loop_spec N pane law wind allowance input capacity input initialWork
    0#u64 0#u64 0#usize Prefix.initial)

private theorem loop_cont {N pane law wind allowance drops work runoff evaporated index
    next_drops next_work next_runoff next_evaporated next_index}
    (body : film.advance.evaluate_loop.body pane law wind allowance drops work runoff evaporated index =
      ok (.cont (next_drops, next_work, next_runoff, next_evaporated, next_index))) :
    film.advance.evaluate_loop (N := N) drops pane law wind allowance work runoff evaporated index =
      film.advance.evaluate_loop next_drops pane law wind allowance next_work next_runoff next_evaporated next_index := by
  unfold film.advance.evaluate_loop
  rw [loop.eq_def]
  simp only [body]

private theorem loop_done {N pane law wind allowance drops work runoff evaporated index returned}
    (body : film.advance.evaluate_loop.body pane law wind allowance drops work runoff evaporated index =
      ok (.done returned)) :
    film.advance.evaluate_loop (N := N) drops pane law wind allowance work runoff evaporated index = ok returned := by
  unfold film.advance.evaluate_loop
  rw [loop.eq_def]
  simp only [body]

private theorem increment_eq {word next : Usize} (bound : word.val < 64)
    (advance : next.val = word.val + 1) : word + 1#usize = ok next := by
  obtain ⟨actual, called, value⟩ := increment_usize word bound
  have equal := UScalar.eq_of_val_eq (value.trans advance.symm)
  simpa only [equal] using called

private theorem add_ledger_eq (before after : U64) (addition : U32)
    (safe : before.val + addition.val ≤ U64.max)
    (value : after.val = before.val + addition.val) :
    before + core.convert.num.FromU64U32.from addition = ok after := by
  obtain ⟨actual, called, actual_value⟩ := spec_imp_exists
    (U64.add_spec (x := before) (y := core.convert.num.FromU64U32.from addition)
      (by simpa only [core.convert.num.FromU64U32.from_val_eq] using safe))
  have equal : actual = after := UScalar.eq_of_val_eq (by
    simpa only [core.convert.num.FromU64U32.from_val_eq, value] using actual_value)
  simpa only [equal] using called

theorem prefix_source {N pane law wind allowance input drops work runoff evaporated index}
    (capacity : N.val ≤ 64)
    (history : Prefix N pane law wind allowance input drops work runoff evaporated index) :
    film.advance.evaluate input pane law wind allowance =
      film.advance.evaluate_loop drops pane law wind allowance work runoff evaporated index := by
  induction history with
  | initial => rfl
  | @step drops work runoff evaporated index next charged next_runoff next_evaporated prior active available charged_work runoff_value evaporated_value advanced ih =>
    have bounds := prefix_bounds prior
    have added := increment_eq (by omega : index.val < 64) advanced
    cases present : slot drops index.val with
    | none =>
      simp only [present, transition, Bool.toNat_false, Nat.add_zero] at charged_work runoff_value evaporated_value
      have work_equal := work_unique charged_work (work_same work)
      have runoff_equal : next_runoff = runoff := UScalar.eq_of_val_eq runoff_value
      have evaporated_equal : next_evaporated = evaporated := UScalar.eq_of_val_eq evaporated_value
      have unchanged : drops.set index none = drops := by
        have same := Array.set_getElem!_eq drops index
        change drops.set index (slot drops index.val) = drops at same
        simpa only [present] using same
      simpa only [present, transition, work_equal, runoff_equal, evaporated_equal, unchanged] using
        ih.trans (loop_cont (body_skip pane law wind allowance drops work runoff evaporated index next active present added))
    | some original =>
      obtain ⟨returned, called, specification⟩ := advance_drop_spec pane law wind allowance original work bounds.allowance_le
      cases returned with
      | Ok value =>
        have work_equal : value.work = charged := work_unique specification.2.2.2.1 (by simpa only [present] using charged_work)
        have safe := ledger_safety capacity prior active original value specification
        have drained := add_ledger_eq runoff next_runoff value.runoff_nl safe.1
          (by simpa only [present, specification.2.1] using runoff_value)
        have lost := add_ledger_eq evaporated next_evaporated value.evaporated_nl safe.2
          (by simpa only [present, specification.2.2.1] using evaporated_value)
        simpa only [present, specification.1, work_equal] using
          ih.trans (loop_cont (body_success pane law wind allowance drops work runoff evaporated next_runoff next_evaporated
            index next original value active present called drained lost added))
      | Err refusal =>
        have moved := specification.1
        have exhausted := congrArg UScalar.val specification.2.1
        simp only [Eligible] at moved
        rw [present, moved] at available
        simp only [Bool.toNat_true] at available
        omega

theorem returned_source {N pane law wind allowance input returned}
    (capacity : N.val ≤ 64) (specification : Returned N pane law wind allowance input returned) :
    film.advance.evaluate input pane law wind allowance = ok returned := by
  cases returned with
  | Ok value =>
    obtain ⟨index, history, finished⟩ := specification
    exact (prefix_source capacity history).trans
      (loop_done (body_finished pane law wind allowance value.drops value.work value.runoff_nl value.evaporated_nl index (by omega)))
  | Err refusal =>
    obtain ⟨drops, work, runoff, evaporated, index, original, history, active, present,
      eligible, exhausted, equal⟩ := specification
    have admitted := (prefix_bounds history).allowance_le
    have called := (advance_drop_return_iff pane law wind allowance original work admitted (.Err refusal)).mpr
      ⟨eligible, exhausted, equal⟩
    exact (prefix_source capacity history).trans
      (loop_done (body_refused pane law wind allowance drops work runoff evaporated index original refusal active present called))

theorem returned_unique {N pane law wind allowance input first second}
    (capacity : N.val ≤ 64) (a : Returned N pane law wind allowance input first)
    (b : Returned N pane law wind allowance input second) : first = second :=
  Result.ok.inj ((returned_source capacity a).symm.trans (returned_source capacity b))

theorem evaluate_returns (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) (capacity : N.val ≤ 64) (returned : Outcome N)
    (actual : film.advance.evaluate input pane law wind allowance = ok returned) :
    Returned N pane law wind allowance input returned := by
  obtain ⟨witness, called, specification⟩ := evaluate_spec N pane law wind allowance input capacity
  have equal := Result.ok.inj (called.symm.trans actual)
  exact equal ▸ specification

theorem evaluate_return_iff (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) (capacity : N.val ≤ 64) (returned : Outcome N) :
    film.advance.evaluate input pane law wind allowance = ok returned ↔
      Returned N pane law wind allowance input returned :=
  ⟨evaluate_returns N pane law wind allowance input capacity returned, returned_source capacity⟩

theorem evaluate_no_failure (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) (capacity : N.val ≤ 64) (error : Error) :
    film.advance.evaluate input pane law wind allowance ≠ fail error := by
  obtain ⟨returned, actual, _⟩ := evaluate_spec N pane law wind allowance input capacity
  rw [actual]
  simp

theorem evaluate_no_divergence (N : Usize) (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (allowance : U32) (input : Drops N) (capacity : N.val ≤ 64) :
    film.advance.evaluate input pane law wind allowance ≠ div := by
  obtain ⟨returned, actual, _⟩ := evaluate_spec N pane law wind allowance input capacity
  rw [actual]
  simp

def meaning (drop : film.Drop) : Navier.Film.Drop :=
  ⟨drop.x.val, drop.y.val, drop.volume_nl.val, drop.born.val⟩

def paneMeaning (pane : film.Pane) : Navier.Film.Pane := ⟨pane.cols.val, pane.rows.val⟩

def lawMeaning (law : film.FilmLaw) : Navier.Film.Law :=
  ⟨law.critical_nl.val, law.evaporation_nl_per_tick.val, law.bands.val.map Band.meaning⟩

def windMeaning (wind : film.Wind) : Navier.Film.Wind :=
  ⟨(-wind.drift.val).toNat, wind.drift.val.toNat⟩

def effectMeaning (effect : Effect) : Navier.Film.Update :=
  ⟨effect.drop.map meaning, effect.runoff, effect.evaporated, effect.moved⟩

theorem speed_post_evaporation (law : film.FilmLaw) (original : film.Drop)
    (covered : Band.Covered law (remainder law original)) :
    (speed law original).val = Navier.Film.speedAt
      (original.volume_nl.val - min original.volume_nl.val law.evaporation_nl_per_tick.val)
      (lawMeaning law).bands := by
  simpa [speed, remainder, loss, lawMeaning] using Band.lookup_speedAt law (remainder law original) covered

private theorem wind_parts (wind : film.Wind) (original : film.Drop) :
    (destinationX wind original).toNat = original.x.val + wind.drift.val.toNat - (-wind.drift.val).toNat ∧
    ((-wind.drift.val).toNat ≤ original.x.val + wind.drift.val.toNat ↔ 0 ≤ destinationX wind original) ∧
    (wind.drift.val = 0 ↔ (-wind.drift.val).toNat = 0 ∧ wind.drift.val.toNat = 0) := by
  unfold destinationX
  omega

theorem transition_semantics (pane : film.Pane) (law : film.FilmLaw) (wind : film.Wind)
    (original : film.Drop) (covered : Band.Covered law (remainder law original)) :
    effectMeaning (transition pane law wind (some original)) =
      Navier.Film.advance (paneMeaning pane) (lawMeaning law) (windMeaning wind) (meaning original) := by
  have volume : (remainder law original).val = original.volume_nl.val - loss law original := by simp [remainder]
  have selected : (speed law original).val =
      Navier.Film.speedAt (remainder law original).val (law.bands.val.map Band.meaning) :=
    Band.lookup_speedAt law (remainder law original) covered
  have parts := wind_parts wind original
  have guard : (0 ≤ destinationX wind original ∧ destinationX wind original < pane.cols.val ∧ destinationY law original < pane.rows.val) ↔
      ((-wind.drift.val).toNat ≤ original.x.val + wind.drift.val.toNat ∧
        original.x.val + wind.drift.val.toNat - (-wind.drift.val).toNat < pane.cols.val ∧ destinationY law original < pane.rows.val) := by
    rw [← parts.1, parts.2.1]
    omega
  simp only [Navier.Film.advance, paneMeaning, lawMeaning, windMeaning, meaning]
  change effectMeaning (transition pane law wind (some original)) =
    (let lost := loss law original
     let remaining := (remainder law original).val
     if remaining = 0 then ⟨none, 0, lost, false⟩
     else if remaining < law.critical_nl.val then ⟨some (meaning {original with volume_nl := remainder law original}), 0, lost, false⟩
     else if Navier.Film.speedAt remaining (law.bands.val.map Band.meaning) = 0 ∧
         (-wind.drift.val).toNat = 0 ∧ wind.drift.val.toNat = 0 then
       ⟨some (meaning {original with volume_nl := remainder law original}), 0, lost, false⟩
     else if (-wind.drift.val).toNat ≤ original.x.val + wind.drift.val.toNat ∧
         Navier.Film.inside (paneMeaning pane)
           ⟨original.x.val + wind.drift.val.toNat - (-wind.drift.val).toNat,
             original.y.val + Navier.Film.speedAt remaining (law.bands.val.map Band.meaning), remaining, original.born.val⟩ then
       ⟨some ⟨original.x.val + wind.drift.val.toNat - (-wind.drift.val).toNat,
         original.y.val + Navier.Film.speedAt remaining (law.bands.val.map Band.meaning), remaining, original.born.val⟩, 0, lost, true⟩
     else ⟨none, remaining, lost, true⟩)
  simp only [transition, effectMeaning, destinationY, selected, volume, ← parts.2.2, Navier.Film.inside,
    paneMeaning, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp_all [meaning, destinationY, U16.ofNat, UScalar.ofNat, UScalar.ofNatCore_val_eq]

theorem successful_manual_slots {N pane law wind allowance input value}
    (success : Successful N pane law wind allowance input value) (covering : Band.Covering law)
    (position : Nat) (valid : position < N.val) (original : film.Drop)
    (present : slot input position = some original) :
    (slot value.drops position).map meaning =
      (Navier.Film.advance (paneMeaning pane) (lawMeaning law) (windMeaning wind) (meaning original)).drop := by
  have effect := (successful_properties success).2.2.2.2.2.2.2.2 position valid
  rw [effect, present]
  exact congrArg Navier.Film.Update.drop (transition_semantics pane law wind original (covering _))

theorem successful_no_revival {N pane law wind allowance input value}
    (success : Successful N pane law wind allowance input value)
    (position : Nat) (valid : position < N.val) (empty : slot input position = none) :
    slot value.drops position = none := by
  obtain ⟨_, history, _⟩ := success
  exact prefix_no_revival history position valid empty

theorem successful_birth {N pane law wind allowance input value}
    (success : Successful N pane law wind allowance input value)
    (position : Nat) (valid : position < N.val) (original final : film.Drop)
    (before : slot input position = some original) (after : slot value.drops position = some final) :
    final.born = original.born := by
  obtain ⟨_, history, _⟩ := success
  exact prefix_birth history position valid original final before after

def outcomeWork {N : Usize} : Outcome N → film.Work
  | .Ok value => value.work
  | .Err refusal => refusal.work

theorem returned_work_bounds {N pane law wind allowance input returned}
    (specification : Returned N pane law wind allowance input returned) :
    (outcomeWork returned).arrivals = 0#u32 ∧ (outcomeWork returned).merges = 0#u32 ∧
    (outcomeWork returned).pair_checks = 0#u32 ∧
    (outcomeWork returned).moves.val ≤ min allowance.val N.val := by
  cases returned with
  | Ok value =>
    have properties := successful_properties specification
    exact ⟨properties.2.1, properties.2.2.1, properties.2.2.2.1, properties.2.2.2.2.1⟩
  | Err refusal =>
    have properties := refused_prefix_properties specification
    refine ⟨properties.2.1, properties.2.2.1, properties.2.2.2.1, ?_⟩
    change refusal.work.moves.val ≤ min allowance.val N.val
    rw [properties.2.2.2.2.1]
    exact Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_of_lt properties.2.2.2.2.2.1⟩

end Navier.SourceProofs.Film.Advance


/-- info: 'Navier.SourceProofs.Film.Advance.transition_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.transition_ledger

/-- info: 'Navier.SourceProofs.Film.Advance.prefix_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.prefix_bounds

/-- info: 'Navier.SourceProofs.Film.Advance.prefix_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.prefix_slots

/-- info: 'Navier.SourceProofs.Film.Advance.prefix_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.prefix_sums

/-- info: 'Navier.SourceProofs.Film.Advance.prefix_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.prefix_ledger

/-- info: 'Navier.SourceProofs.Film.Advance.prefix_no_revival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.prefix_no_revival

/-- info: 'Navier.SourceProofs.Film.Advance.prefix_birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.prefix_birth

/-- info: 'Navier.SourceProofs.Film.Advance.successful_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.successful_properties

/-- info: 'Navier.SourceProofs.Film.Advance.refused_prefix_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.refused_prefix_properties

/-- info: 'Navier.SourceProofs.Film.Advance.transition_survivor_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.transition_survivor_inside

/-- info: 'Navier.SourceProofs.Film.Advance.successful_survivors_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.successful_survivors_inside

/-- info: 'Navier.SourceProofs.Film.Advance.advance_drop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.advance_drop_spec

/-- info: 'Navier.SourceProofs.Film.Advance.advance_drop_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.advance_drop_return_iff

/-- info: 'Navier.SourceProofs.Film.Advance.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.loop_spec

/-- info: 'Navier.SourceProofs.Film.Advance.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.evaluate_spec

/-- info: 'Navier.SourceProofs.Film.Advance.prefix_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.prefix_source

/-- info: 'Navier.SourceProofs.Film.Advance.returned_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.returned_source

/-- info: 'Navier.SourceProofs.Film.Advance.returned_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.returned_unique

/-- info: 'Navier.SourceProofs.Film.Advance.evaluate_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.evaluate_returns

/-- info: 'Navier.SourceProofs.Film.Advance.evaluate_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.evaluate_return_iff

/-- info: 'Navier.SourceProofs.Film.Advance.evaluate_no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.evaluate_no_failure

/-- info: 'Navier.SourceProofs.Film.Advance.evaluate_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.evaluate_no_divergence

/-- info: 'Navier.SourceProofs.Film.Advance.speed_post_evaporation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.speed_post_evaporation

/-- info: 'Navier.SourceProofs.Film.Advance.transition_semantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.transition_semantics

/-- info: 'Navier.SourceProofs.Film.Advance.successful_manual_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.successful_manual_slots

/-- info: 'Navier.SourceProofs.Film.Advance.successful_no_revival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.successful_no_revival

/-- info: 'Navier.SourceProofs.Film.Advance.successful_birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.successful_birth

/-- info: 'Navier.SourceProofs.Film.Advance.returned_work_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Advance.returned_work_bounds
