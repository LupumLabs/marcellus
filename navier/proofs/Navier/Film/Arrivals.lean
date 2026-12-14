import Navier.Film.Rain

/-! Ordered arrival admission, with a completed-prefix array and exact refusal debit. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource

namespace Navier.SourceProofs.Film.Arrivals

abbrev Drops (N : Usize) := Array (Option film.Drop) N
abbrev Value (N : Usize) := film.arrivals.Arrived N
abbrev Outcome (N : Usize) := core.result.Result (Value N) film.Refusal

def slot {N : Usize} (drops : Drops N) (position : Nat) : Option film.Drop :=
  drops.val[position]!

def amount : Option film.Drop → Nat
  | none => 0
  | some drop => drop.volume_nl.val

def totalVolume {N : Usize} (drops : Drops N) : Nat := (drops.val.map amount).sum

def occupied : Option film.Drop → Nat
  | none => 0
  | some _ => 1

def liveCount {N : Usize} (drops : Drops N) : Nat := (drops.val.map occupied).sum

def initialWork (moves : U32) : film.Work := ⟨0#u32, 0#u32, moves, 0#u32⟩

def Scanned {N : Usize} (drops : Drops N) (position : Nat) : Prop :=
  position ≤ N.val ∧ ∀ earlier, earlier < position → slot drops earlier ≠ none

def FirstFree {N : Usize} (drops : Drops N) (position : Nat) : Prop :=
  position < N.val ∧ slot drops position = none ∧
    ∀ earlier, earlier < position → slot drops earlier ≠ none

def Full {N : Usize} (drops : Drops N) : Prop :=
  ∀ position, position < N.val → slot drops position ≠ none

def Found {N : Usize} (drops : Drops N) (position : Nat) : Prop :=
  Scanned drops position ∧ (position = N.val ∨ slot drops position = none)

structure Charge (before after : film.Work) : Prop where
  arrivals : after.arrivals.val = before.arrivals.val + 1
  merges : after.merges = before.merges
  moves : after.moves = before.moves
  pairs : after.pair_checks = before.pair_checks

def AdmissionSuccessful {N : Usize} (drops : Drops N) (allowance : U32)
    (work : film.Work) (value : film.arrivals.Admission) : Prop :=
  work.arrivals.val < allowance.val ∧ FirstFree drops value.slot.val ∧ Charge work value.work

def AdmissionRefused {N : Usize} (drops : Drops N) (allowance : U32)
    (work : film.Work) (refusal : film.Refusal) : Prop :=
  (work.arrivals = allowance ∧ refusal = ⟨.Arrivals, work⟩) ∨
  (work.arrivals.val < allowance.val ∧ Full drops ∧
    Charge work refusal.work ∧ refusal.reason = .Capacity)

def AdmissionReturned {N : Usize} (drops : Drops N) (allowance : U32)
    (work : film.Work) : core.result.Result film.arrivals.Admission film.Refusal → Prop
  | .Ok value => AdmissionSuccessful drops allowance work value
  | .Err refusal => AdmissionRefused drops allowance work refusal

private theorem read_slot {N : Usize} (drops : Drops N) (position : Usize)
    (active : position.val < N.val) : Array.index_usize drops position = ok (slot drops position.val) := by
  obtain ⟨found, called, equal⟩ := spec_imp_exists
    (Array.index_usize_spec drops position (by simpa using active))
  have valid : position.val < drops.val.length := by simpa using active
  rw [equal] at called
  simpa only [slot, getElem!_pos drops.val position.val valid] using called

private theorem increment_usize (position : Usize) (active : position.val < 64) :
    ∃ next, position + 1#usize = ok next ∧ next.val = position.val + 1 := by
  obtain ⟨next, called, equal⟩ := spec_imp_exists
    (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
  exact ⟨next, called, by simpa using equal⟩

private theorem search_body_spec {N : Usize} (drops : Drops N) (capacity : N.val ≤ 64)
    (position : Usize) (scanned : Scanned drops position.val) :
    film.arrivals.admit_loop.body drops position
      ⦃ flow => match flow with
        | .cont next => Scanned drops next.val ∧ position.val < next.val
        | .done found => Found drops found.val ⦄ := by
  by_cases active : position.val < N.val
  · have condition : position < N := active
    cases present : slot drops position.val with
    | none =>
      simp only [film.arrivals.admit_loop.body, if_pos condition, read_slot drops position active,
        present, bind_tc_ok, core.option.Option.is_some]
      exact ⟨scanned, Or.inr present⟩
    | some drop =>
      obtain ⟨next, called, advanced⟩ := increment_usize position (by omega)
      simp only [film.arrivals.admit_loop.body, if_pos condition, read_slot drops position active,
        present, bind_tc_ok, core.option.Option.is_some, called]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro earlier before
      by_cases same : earlier = position.val
      · simp only [same, present, ne_eq, reduceCtorEq, not_false_eq_true]
      · exact scanned.2 earlier (by omega)
  · have condition : ¬ position < N := active
    simp only [film.arrivals.admit_loop.body, if_neg condition, spec_ok]
    exact ⟨scanned, Or.inl (by have h := scanned.1; omega)⟩

theorem search_spec {N : Usize} (drops : Drops N) (capacity : N.val ≤ 64)
    (position : Usize) (scanned : Scanned drops position.val) :
    film.arrivals.admit_loop drops position ⦃ found => Found drops found.val ⦄ := by
  unfold film.arrivals.admit_loop
  apply loop.spec_decr_nat
    (measure := fun (position : Usize) => N.val - position.val)
    (inv := fun (position : Usize) => Scanned drops position.val)
    (post := fun (found : Usize) => Found drops found.val)
  · intro current prior
    apply spec_mono (search_body_spec drops capacity current prior)
    intro flow specification
    cases flow with
    | cont next => exact ⟨specification.1, by have h := specification.1.1; omega⟩
    | done found => exact specification
  · exact scanned

theorem found_unique {N : Usize} {drops : Drops N} {first second : Nat}
    (a : Found drops first) (b : Found drops second) : first = second := by
  have first_bound := a.1.1
  have second_bound := b.1.1
  by_contra different
  rcases lt_or_gt_of_ne different with before | after
  · have present := b.1.2 first before
    rcases a.2 with full | empty
    · omega
    · exact present empty
  · have present := a.1.2 second after
    rcases b.2 with full | empty
    · omega
    · exact present empty

private theorem found_free {N : Usize} {drops : Drops N} {position : Nat}
    (found : Found drops position) (available : position ≠ N.val) : FirstFree drops position := by
  refine ⟨by have h := found.1.1; omega, ?_, found.1.2⟩
  exact found.2.resolve_left available

private theorem first_free_found {N : Usize} {drops : Drops N} {position : Nat}
    (free : FirstFree drops position) : Found drops position :=
  ⟨⟨Nat.le_of_lt free.1, free.2.2⟩, Or.inr free.2.1⟩

private theorem full_found {N : Usize} {drops : Drops N} (full : Full drops) :
    Found drops N.val := ⟨⟨Nat.le_refl _, full⟩, Or.inl rfl⟩

theorem admit_spec {N : Usize} (drops : Drops N) (capacity : N.val ≤ 64)
    (allowance : U32) (work : film.Work) (admitted : work.arrivals.val ≤ allowance.val) :
    ∃ returned, film.arrivals.admit drops allowance work = ok returned ∧
      AdmissionReturned drops allowance work returned := by
  by_cases exhausted : work.arrivals = allowance
  · exact ⟨.Err ⟨.Arrivals, work⟩, by simp only [film.arrivals.admit, if_pos exhausted],
      Or.inl ⟨exhausted, rfl⟩⟩
  · have available : work.arrivals.val < allowance.val := by scalar_tac
    obtain ⟨arrivals, charged, value⟩ := spec_imp_exists
      (U32.add_spec (x := work.arrivals) (y := 1#u32) (by scalar_tac))
    have charge : Charge work {work with arrivals} := ⟨by simpa using value, rfl, rfl, rfl⟩
    obtain ⟨position, searched, found⟩ := spec_imp_exists
      (search_spec drops capacity 0#usize ⟨by simp, by intro earlier before; simp at before⟩)
    by_cases full : position = N
    · have complete : Full drops := by
        have equal := congrArg UScalar.val full
        exact fun earlier before => found.1.2 earlier (by simpa only [equal] using before)
      exact ⟨.Err ⟨.Capacity, {work with arrivals}⟩,
        by simp only [film.arrivals.admit, if_neg exhausted, charged, bind_tc_ok, searched, if_pos full],
        Or.inr ⟨available, complete, charge, rfl⟩⟩
    · have distinct : position.val ≠ N.val := by scalar_tac
      exact ⟨.Ok ⟨position, {work with arrivals}⟩,
        by simp only [film.arrivals.admit, if_neg exhausted, charged, bind_tc_ok, searched, if_neg full],
        available, found_free found distinct, charge⟩

private theorem charge_unique {before first second : film.Work}
    (a : Charge before first) (b : Charge before second) : first = second := by
  have arrivals := UScalar.eq_of_val_eq (a.arrivals.trans b.arrivals.symm)
  have merges := a.merges.trans b.merges.symm
  have moves := a.moves.trans b.moves.symm
  have pairs := a.pairs.trans b.pairs.symm
  cases first; cases second
  simp_all

theorem admission_returned_unique {N : Usize} {drops : Drops N} {allowance : U32}
    {work : film.Work} {first second : core.result.Result film.arrivals.Admission film.Refusal}
    (a : AdmissionReturned drops allowance work first) (b : AdmissionReturned drops allowance work second) :
    first = second := by
  cases first with
  | Ok first =>
    cases second with
    | Ok second =>
      have same := found_unique (first_free_found a.2.1) (first_free_found b.2.1)
      have work_same := charge_unique a.2.2 b.2.2
      have slot_same := UScalar.eq_of_val_eq same
      cases first; cases second
      simp_all
    | Err second =>
      rcases b with exhausted | capacity
      · have h := congrArg UScalar.val exhausted.1; have h2 := a.1; omega
      · exact False.elim (capacity.2.1 first.slot.val a.2.1.1 a.2.1.2.1)
  | Err first =>
    cases second with
    | Ok second =>
      rcases a with exhausted | capacity
      · have h := congrArg UScalar.val exhausted.1; have h2 := b.1; omega
      · exact False.elim (capacity.2.1 second.slot.val b.2.1.1 b.2.1.2.1)
    | Err second =>
      rcases a with exhausted | capacity <;> rcases b with exhausted' | capacity'
      · exact congrArg core.result.Result.Err (exhausted.2.trans exhausted'.2.symm)
      · have h := congrArg UScalar.val exhausted.1; have h2 := capacity'.1; omega
      · have h := congrArg UScalar.val exhausted'.1; have h2 := capacity.1; omega
      · have reason_same := capacity.2.2.2.trans capacity'.2.2.2.symm
        have work_same := charge_unique capacity.2.2.1 capacity'.2.2.1
        cases first; cases second
        simp_all

theorem admit_return_iff {N : Usize} (drops : Drops N) (capacity : N.val ≤ 64)
    (allowance : U32) (work : film.Work) (admitted : work.arrivals.val ≤ allowance.val)
    (returned : core.result.Result film.arrivals.Admission film.Refusal) :
    film.arrivals.admit drops allowance work = ok returned ↔ AdmissionReturned drops allowance work returned := by
  obtain ⟨witness, called, specification⟩ := admit_spec drops capacity allowance work admitted
  constructor
  · intro actual
    exact Result.ok.inj (called.symm.trans actual) ▸ specification
  · intro desired
    exact called.trans (congrArg ok (admission_returned_unique specification desired))

/-- Each attempted draw extends the history once; refusals never extend it. -/
inductive Prefix (N : Usize) (attempts : Nat) (draw : U32 → Option film.Drop)
    (allowance moves : U32) (input : Drops N) : Drops N → film.Work → U64 → U32 → Prop where
  | initial : Prefix N attempts draw allowance moves input input (initialWork moves) 0#u64 0#u32
  | skip {drops work arrived index next}
      (prior : Prefix N attempts draw allowance moves input drops work arrived index)
      (active : index.val < attempts)
      (absent : draw index = none)
      (advanced : next.val = index.val + 1) :
      Prefix N attempts draw allowance moves input drops work arrived next
  | insert {drops work arrived index next place charged next_arrived drop}
      (prior : Prefix N attempts draw allowance moves input drops work arrived index)
      (active : index.val < attempts)
      (produced : draw index = some drop)
      (available : work.arrivals.val < allowance.val)
      (free : FirstFree drops place.val)
      (charged_work : Charge work charged)
      (arrived_value : next_arrived.val = arrived.val + drop.volume_nl.val)
      (advanced : next.val = index.val + 1) :
      Prefix N attempts draw allowance moves input (drops.set place (some drop)) charged next_arrived next

def RunSuccessful (N : Usize) (attempts : Nat) (draw : U32 → Option film.Drop)
    (allowance moves : U32) (input : Drops N) (value : Value N) : Prop :=
  ∃ index, Prefix N attempts draw allowance moves input value.drops value.work value.arrived_nl index ∧
    index.val = attempts

/-- Only work and the reason are returned. The completed-prefix array is proof evidence. -/
def RunRefused (N : Usize) (attempts : Nat) (draw : U32 → Option film.Drop)
    (allowance moves : U32) (input : Drops N) (refusal : film.Refusal) : Prop :=
  ∃ drops work arrived index drop,
    Prefix N attempts draw allowance moves input drops work arrived index ∧
    index.val < attempts ∧ draw index = some drop ∧ AdmissionRefused drops allowance work refusal

def RunReturned (N : Usize) (attempts : Nat) (draw : U32 → Option film.Drop)
    (allowance moves : U32) (input : Drops N) : Outcome N → Prop
  | .Ok value => RunSuccessful N attempts draw allowance moves input value
  | .Err refusal => RunRefused N attempts draw allowance moves input refusal

structure Bounds (attempts : Nat) (allowance moves : U32) (work : film.Work)
    (arrived : U64) (index : U32) : Prop where
  index_le : index.val ≤ attempts
  allowance_le : work.arrivals.val ≤ allowance.val
  visited_le : work.arrivals.val ≤ index.val
  merges : work.merges = 0#u32
  moves : work.moves = moves
  pairs : work.pair_checks = 0#u32
  ledger_le : arrived.val ≤ work.arrivals.val * U32.max

theorem prefix_bounds {N attempts draw allowance moves input drops work arrived index}
    (history : Prefix N attempts draw allowance moves input drops work arrived index) :
    Bounds attempts allowance moves work arrived index := by
  induction history with
  | initial => constructor <;> simp [initialWork]
  | skip prior active absent advanced ih =>
    exact ⟨by omega, ih.allowance_le, by have h := ih.visited_le; omega,
      ih.merges, ih.moves, ih.pairs, ih.ledger_le⟩
  | @insert drops work arrived index next place charged next_arrived drop prior active produced available free charged_work arrived_value advanced ih =>
    have volume_bound : drop.volume_nl.val ≤ U32.max := by scalar_tac
    constructor
    · omega
    · rw [charged_work.arrivals]; omega
    · rw [charged_work.arrivals]; have h := ih.visited_le; omega
    · exact charged_work.merges.trans ih.merges
    · exact charged_work.moves.trans ih.moves
    · exact charged_work.pairs.trans ih.pairs
    · rw [arrived_value, charged_work.arrivals, Nat.add_mul, Nat.one_mul]
      have h := ih.ledger_le
      omega

private theorem slot_set {N : Usize} (drops : Drops N) (place : Usize)
    (value : Option film.Drop) (active : place.val < N.val) (position : Nat) :
    slot (drops.set place value) position = if position = place.val then value else slot drops position := by
  by_cases same : position = place.val
  · simp only [if_pos same]
    simpa only [slot, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_eq drops place position value ⟨same.symm, by simpa [same] using active⟩
  · simp only [if_neg same]
    simpa only [slot, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_ne drops place position value (Ne.symm same)

private theorem sum_set_balance (weight : Option film.Drop → Nat) (drops : List (Option film.Drop))
    (place : Nat) (value : Option film.Drop) (active : place < drops.length) :
    ((drops.set place value).map weight).sum + weight drops[place]! =
      (drops.map weight).sum + weight value := by
  induction drops generalizing place with
  | nil => simp at active
  | cons head tail ih =>
    cases place with
    | zero => simp; omega
    | succ place =>
      have equation := ih place (by simpa using active)
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem!_cons_succ]
      omega

theorem prefix_ledger {N attempts draw allowance moves input drops work arrived index}
    (history : Prefix N attempts draw allowance moves input drops work arrived index) :
    totalVolume input + arrived.val = totalVolume drops := by
  induction history with
  | initial => simp
  | skip prior active absent advanced ih => exact ih
  | @insert drops work arrived index next place charged next_arrived drop prior active produced available free charged_work arrived_value advanced ih =>
    have balance := sum_set_balance amount drops.val place.val (some drop) (by simpa using free.1)
    change totalVolume (drops.set place (some drop)) + amount (slot drops place.val) =
      totalVolume drops + amount (some drop) at balance
    simp only [free.2.1, amount, Nat.add_zero] at balance
    rw [arrived_value]
    omega

theorem prefix_count {N attempts draw allowance moves input drops work arrived index}
    (history : Prefix N attempts draw allowance moves input drops work arrived index) :
    liveCount drops = liveCount input + work.arrivals.val := by
  induction history with
  | initial => simp [initialWork]
  | skip prior active absent advanced ih => exact ih
  | @insert drops work arrived index next place charged next_arrived drop prior active produced available free charged_work arrived_value advanced ih =>
    have balance := sum_set_balance occupied drops.val place.val (some drop) (by simpa using free.1)
    change liveCount (drops.set place (some drop)) + occupied (slot drops place.val) =
      liveCount drops + occupied (some drop) at balance
    simp only [free.2.1, occupied, Nat.add_zero] at balance
    rw [charged_work.arrivals]
    omega

theorem liveCount_le {N : Usize} (drops : Drops N) : liveCount drops ≤ N.val := by
  suffices bound : (drops.val.map occupied).sum ≤ drops.val.length by simpa [liveCount] using bound
  generalize drops.val = values
  induction values with
  | nil => simp
  | cons value rest ih =>
    have single : occupied value ≤ 1 := by cases value <;> simp [occupied]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem prefix_capacity {N attempts draw allowance moves input drops work arrived index}
    (history : Prefix N attempts draw allowance moves input drops work arrived index) :
    liveCount input + work.arrivals.val ≤ N.val := by
  rw [← prefix_count history]
  exact liveCount_le drops

theorem prefix_preserves_present {N attempts draw allowance moves input drops work arrived index}
    (history : Prefix N attempts draw allowance moves input drops work arrived index)
    (position : Nat) (original : film.Drop) (present : slot input position = some original) :
    slot drops position = some original := by
  induction history with
  | initial => exact present
  | skip prior active absent advanced ih => exact ih
  | @insert drops work arrived index next place charged next_arrived drop prior active produced available free charged_work arrived_value advanced ih =>
    have distinct : position ≠ place.val := by
      intro same
      rw [same, free.2.1] at ih
      contradiction
    rw [slot_set drops place _ free.1 position, if_neg distinct]
    exact ih

theorem prefix_origin {N attempts draw allowance moves input drops work arrived index}
    (history : Prefix N attempts draw allowance moves input drops work arrived index)
    (position : Nat) (final : film.Drop) (present : slot drops position = some final) :
    slot input position = some final ∨
      ∃ attempted, attempted.val < index.val ∧ draw attempted = some final := by
  induction history with
  | initial => exact Or.inl present
  | skip prior active absent advanced ih =>
    rcases ih present with original | ⟨attempted, before, generated⟩
    · exact Or.inl original
    · exact Or.inr ⟨attempted, by omega, generated⟩
  | @insert drops work arrived index next place charged next_arrived drop prior active produced available free charged_work arrived_value advanced ih =>
    rw [slot_set drops place _ free.1 position] at present
    by_cases same : position = place.val
    · rw [if_pos same] at present
      have equal := Option.some.inj present
      exact Or.inr ⟨index, by omega, by simpa only [equal] using produced⟩
    · rw [if_neg same] at present
      rcases ih present with original | ⟨attempted, before, generated⟩
      · exact Or.inl original
      · exact Or.inr ⟨attempted, by omega, generated⟩

theorem prefix_slot_shape {N attempts draw allowance moves input drops work arrived index}
    (history : Prefix N attempts draw allowance moves input drops work arrived index) (position : Nat) :
    slot drops position = slot input position ∨
      ∃ attempted drop, attempted.val < index.val ∧ draw attempted = some drop ∧
        slot input position = none ∧ slot drops position = some drop := by
  cases original : slot input position with
  | none =>
    cases final : slot drops position with
    | none => exact Or.inl rfl
    | some drop =>
      rcases prefix_origin history position drop final with before | ⟨attempted, active, produced⟩
      · rw [original] at before
        contradiction
      · exact Or.inr ⟨attempted, drop, active, produced, rfl, rfl⟩
  | some drop =>
    exact Or.inl (prefix_preserves_present history position drop original)

private theorem increment_u32 (index : U32) (active : index.val < 64) :
    ∃ next, index + 1#u32 = ok next ∧ next.val = index.val + 1 := by
  obtain ⟨next, called, equal⟩ := spec_imp_exists
    (U32.add_spec (x := index) (y := 1#u32) (by scalar_tac))
  exact ⟨next, called, by simpa using equal⟩

private theorem update_eq {N : Usize} (drops : Drops N) (place : Usize)
    (value : Option film.Drop) (active : place.val < N.val) :
    Array.update drops place value = ok (drops.set place value) := by
  obtain ⟨updated, called, equal⟩ := spec_imp_exists
    (Array.update_spec drops place value (by simpa using active))
  simpa only [equal] using called

private theorem body_skip {N : Usize} (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance : U32) (drops : Drops N) (work : film.Work) (arrived : U64)
    (index next : U32) (active : index.val < source.law.rain.attempts.val)
    (absent : film.DropRegister.rain source seed tick index = ok none)
    (advanced : index + 1#u32 = ok next) :
    film.arrivals.evaluate_loop.body source seed tick allowance drops work arrived index =
      ok (.cont (drops, work, arrived, next)) := by
  have condition : index < core.convert.num.FromU32U8.from source.law.rain.attempts := by
    change index.val < _
    simpa only [core.convert.num.FromU32U8.from_val_eq] using active
  simp only [film.arrivals.evaluate_loop.body, lift, bind_tc_ok, if_pos condition, absent, advanced]

private theorem body_success {N : Usize} (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance : U32) (drops : Drops N) (work : film.Work)
    (arrived next_arrived : U64) (index next : U32) (drop : film.Drop) (value : film.arrivals.Admission)
    (active : index.val < source.law.rain.attempts.val)
    (produced : film.DropRegister.rain source seed tick index = ok (some drop))
    (called : film.arrivals.admit drops allowance work = ok (.Ok value))
    (free : FirstFree drops value.slot.val)
    (added : arrived + core.convert.num.FromU64U32.from drop.volume_nl = ok next_arrived)
    (advanced : index + 1#u32 = ok next) :
    film.arrivals.evaluate_loop.body source seed tick allowance drops work arrived index =
      ok (.cont (drops.set value.slot (some drop), value.work, next_arrived, next)) := by
  have condition : index < core.convert.num.FromU32U8.from source.law.rain.attempts := by
    change index.val < _
    simpa only [core.convert.num.FromU32U8.from_val_eq] using active
  simp only [film.arrivals.evaluate_loop.body, lift, bind_tc_ok, if_pos condition, produced,
    called, core.result.Result.Insts.CoreOpsTry.branch, update_eq drops value.slot (some drop) free.1,
    added, advanced]

private theorem body_refused {N : Usize} (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance : U32) (drops : Drops N) (work : film.Work) (arrived : U64)
    (index : U32) (drop : film.Drop) (refusal : film.Refusal)
    (active : index.val < source.law.rain.attempts.val)
    (produced : film.DropRegister.rain source seed tick index = ok (some drop))
    (called : film.arrivals.admit drops allowance work = ok (.Err refusal)) :
    film.arrivals.evaluate_loop.body source seed tick allowance drops work arrived index =
      ok (.done (.Err refusal)) := by
  have condition : index < core.convert.num.FromU32U8.from source.law.rain.attempts := by
    change index.val < _
    simpa only [core.convert.num.FromU32U8.from_val_eq] using active
  simp only [film.arrivals.evaluate_loop.body, lift, bind_tc_ok, if_pos condition, produced,
    called, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

private theorem body_finished {N : Usize} (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance : U32) (drops : Drops N) (work : film.Work) (arrived : U64)
    (index : U32) (finished : source.law.rain.attempts.val ≤ index.val) :
    film.arrivals.evaluate_loop.body source seed tick allowance drops work arrived index =
      ok (.done (.Ok ⟨drops, arrived, work⟩)) := by
  have condition : ¬ index < core.convert.num.FromU32U8.from source.law.rain.attempts := by
    change ¬ index.val < _
    simpa only [core.convert.num.FromU32U8.from_val_eq] using Nat.not_lt.mpr finished
  simp only [film.arrivals.evaluate_loop.body, lift, bind_tc_ok, if_neg condition]

private theorem ledger_safety {N attempts draw allowance moves input drops work arrived index}
    (attempt_bound : attempts ≤ 64)
    (history : Prefix N attempts draw allowance moves input drops work arrived index)
    (active : index.val < attempts) (drop : film.Drop) :
    arrived.val + drop.volume_nl.val ≤ U64.max := by
  have bounds := prefix_bounds history
  have volume_bound : drop.volume_nl.val ≤ U32.max := by scalar_tac
  have arrivals_bound : work.arrivals.val < 64 := by have h := bounds.visited_le; omega
  have sum_bound := bounds.ledger_le
  rw [U32.max_eq] at volume_bound sum_bound
  rw [U64.max_eq]
  omega

theorem run_loop_spec (N : Usize) (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance moves : U32) (input : Drops N) (capacity : N.val ≤ 64)
    (draw : U32 → Option film.Drop)
    (draw_eq : ∀ index, film.DropRegister.rain source seed tick index = ok (draw index))
    (attempt_bound : source.law.rain.attempts.val ≤ 64)
    (drops : Drops N) (work : film.Work) (arrived : U64) (index : U32)
    (history : Prefix N source.law.rain.attempts.val draw allowance moves input drops work arrived index) :
    film.arrivals.evaluate_loop drops source seed tick allowance work arrived index
      ⦃ returned => RunReturned N source.law.rain.attempts.val draw allowance moves input returned ⦄ := by
  unfold film.arrivals.evaluate_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, index) => source.law.rain.attempts.val - index.val)
    (inv := fun (drops, work, arrived, index) => Prefix N source.law.rain.attempts.val draw allowance moves input drops work arrived index)
    (post := RunReturned N source.law.rain.attempts.val draw allowance moves input)
    (body := fun (drops, work, arrived, index) => film.arrivals.evaluate_loop.body source seed tick allowance drops work arrived index)
    (x := (drops, work, arrived, index))
  · rintro ⟨current, charged, volume, position⟩ prior
    dsimp only
    have bounds := prefix_bounds prior
    by_cases active : position.val < source.law.rain.attempts.val
    · obtain ⟨next, advanced, next_value⟩ := increment_u32 position (by omega)
      cases produced : draw position with
      | none =>
        have called : film.DropRegister.rain source seed tick position = ok none := by rw [draw_eq, produced]
        rw [body_skip source seed tick allowance current charged volume position next active called advanced]
        simp only [spec_ok]
        exact ⟨Prefix.skip prior active produced next_value, by omega⟩
      | some drop =>
        have generated : film.DropRegister.rain source seed tick position = ok (some drop) := by rw [draw_eq, produced]
        obtain ⟨returned, called, specification⟩ := admit_spec current capacity allowance charged bounds.allowance_le
        cases returned with
        | Ok value =>
          obtain ⟨next_volume, added, volume_value⟩ := spec_imp_exists
            (U64.add_spec (x := volume) (y := core.convert.num.FromU64U32.from drop.volume_nl)
              (by simpa only [core.convert.num.FromU64U32.from_val_eq] using ledger_safety attempt_bound prior active drop))
          rw [body_success source seed tick allowance current charged volume next_volume position next drop value
            active generated called specification.2.1 added advanced]
          simp only [spec_ok]
          exact ⟨Prefix.insert prior active produced specification.1 specification.2.1 specification.2.2
            (by simpa only [core.convert.num.FromU64U32.from_val_eq] using volume_value) next_value, by omega⟩
        | Err refusal =>
          rw [body_refused source seed tick allowance current charged volume position drop refusal active generated called]
          simp only [spec_ok]
          exact ⟨current, charged, volume, position, drop, prior, active, produced, specification⟩
    · rw [body_finished source seed tick allowance current charged volume position (by omega)]
      simp only [spec_ok]
      exact ⟨position, prior, by have h := bounds.index_le; omega⟩
  · exact history

theorem run_evaluate_spec (N : Usize) (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance moves : U32) (input : Drops N) (capacity : N.val ≤ 64)
    (draw : U32 → Option film.Drop)
    (draw_eq : ∀ index, film.DropRegister.rain source seed tick index = ok (draw index))
    (attempt_bound : source.law.rain.attempts.val ≤ 64) :
    ∃ returned, film.arrivals.evaluate input source seed tick allowance moves = ok returned ∧
      RunReturned N source.law.rain.attempts.val draw allowance moves input returned := by
  have initial : film.Work.Insts.CoreDefaultDefault.default = ok (initialWork 0#u32) := rfl
  simp only [film.arrivals.evaluate, initial, bind_tc_ok]
  exact spec_imp_exists (run_loop_spec N source seed tick allowance moves input capacity draw draw_eq attempt_bound
    input (initialWork moves) 0#u64 0#u32 Prefix.initial)

private theorem loop_cont {N source seed tick allowance drops work arrived index
    next_drops next_work next_arrived next_index}
    (body : film.arrivals.evaluate_loop.body source seed tick allowance drops work arrived index =
      ok (.cont (next_drops, next_work, next_arrived, next_index))) :
    film.arrivals.evaluate_loop (N := N) drops source seed tick allowance work arrived index =
      film.arrivals.evaluate_loop next_drops source seed tick allowance next_work next_arrived next_index := by
  unfold film.arrivals.evaluate_loop
  rw [loop.eq_def]
  simp only [body]

private theorem loop_done {N source seed tick allowance drops work arrived index returned}
    (body : film.arrivals.evaluate_loop.body source seed tick allowance drops work arrived index =
      ok (.done returned)) :
    film.arrivals.evaluate_loop (N := N) drops source seed tick allowance work arrived index = ok returned := by
  unfold film.arrivals.evaluate_loop
  rw [loop.eq_def]
  simp only [body]

private theorem increment_eq {index next : U32} (active : index.val < 64)
    (advance : next.val = index.val + 1) : index + 1#u32 = ok next := by
  obtain ⟨actual, called, value⟩ := increment_u32 index active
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

theorem run_prefix_source {N : Usize} {source : film.DropRegister N} {seed tick allowance moves input
    draw drops work arrived index}
    (capacity : N.val ≤ 64)
    (draw_eq : ∀ index, film.DropRegister.rain source seed tick index = ok (draw index))
    (attempt_bound : source.law.rain.attempts.val ≤ 64)
    (history : Prefix N source.law.rain.attempts.val draw allowance moves input drops work arrived index) :
    film.arrivals.evaluate input source seed tick allowance moves =
      film.arrivals.evaluate_loop drops source seed tick allowance work arrived index := by
  induction history with
  | initial => rfl
  | @skip drops work arrived index next prior active absent advanced ih =>
    have generated : film.DropRegister.rain source seed tick index = ok none := by rw [draw_eq, absent]
    exact ih.trans (loop_cont (body_skip source seed tick allowance drops work arrived index next active generated
      (increment_eq (by omega) advanced)))
  | @insert drops work arrived index next place charged next_arrived drop prior active produced available free charged_work arrived_value advanced ih =>
    have bounds := prefix_bounds prior
    have generated : film.DropRegister.rain source seed tick index = ok (some drop) := by rw [draw_eq, produced]
    have called : film.arrivals.admit drops allowance work = ok (.Ok ⟨place, charged⟩) :=
      (admit_return_iff drops capacity allowance work bounds.allowance_le (.Ok ⟨place, charged⟩)).mpr
        ⟨available, free, charged_work⟩
    have added := add_ledger_eq arrived next_arrived drop.volume_nl
      (ledger_safety attempt_bound prior active drop) arrived_value
    exact ih.trans (loop_cont (body_success source seed tick allowance drops work arrived next_arrived index next drop
      ⟨place, charged⟩ active generated called free added (increment_eq (by omega) advanced)))

theorem run_returned_source {N : Usize} {source : film.DropRegister N}
    {seed tick allowance moves input draw returned}
    (capacity : N.val ≤ 64)
    (draw_eq : ∀ index, film.DropRegister.rain source seed tick index = ok (draw index))
    (attempt_bound : source.law.rain.attempts.val ≤ 64)
    (specification : RunReturned N source.law.rain.attempts.val draw allowance moves input returned) :
    film.arrivals.evaluate input source seed tick allowance moves = ok returned := by
  cases returned with
  | Ok value =>
    obtain ⟨index, history, finished⟩ := specification
    exact (run_prefix_source capacity draw_eq attempt_bound history).trans
      (loop_done (body_finished source seed tick allowance value.drops value.work value.arrived_nl index (by omega)))
  | Err refusal =>
    obtain ⟨drops, work, arrived, index, drop, history, active, produced, denied⟩ := specification
    have generated : film.DropRegister.rain source seed tick index = ok (some drop) := by rw [draw_eq, produced]
    have called : film.arrivals.admit drops allowance work = ok (.Err refusal) :=
      (admit_return_iff drops capacity allowance work (prefix_bounds history).allowance_le (.Err refusal)).mpr denied
    exact (run_prefix_source capacity draw_eq attempt_bound history).trans
      (loop_done (body_refused source seed tick allowance drops work arrived index drop refusal active generated called))

theorem run_returned_unique {N : Usize} {source : film.DropRegister N}
    {seed tick allowance moves input draw first second}
    (capacity : N.val ≤ 64)
    (draw_eq : ∀ index, film.DropRegister.rain source seed tick index = ok (draw index))
    (attempt_bound : source.law.rain.attempts.val ≤ 64)
    (a : RunReturned N source.law.rain.attempts.val draw allowance moves input first)
    (b : RunReturned N source.law.rain.attempts.val draw allowance moves input second) : first = second :=
  Result.ok.inj ((run_returned_source capacity draw_eq attempt_bound a).symm.trans
    (run_returned_source capacity draw_eq attempt_bound b))

theorem run_evaluate_returns (N : Usize) (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance moves : U32) (input : Drops N) (capacity : N.val ≤ 64)
    (draw : U32 → Option film.Drop)
    (draw_eq : ∀ index, film.DropRegister.rain source seed tick index = ok (draw index))
    (attempt_bound : source.law.rain.attempts.val ≤ 64) (returned : Outcome N)
    (actual : film.arrivals.evaluate input source seed tick allowance moves = ok returned) :
    RunReturned N source.law.rain.attempts.val draw allowance moves input returned := by
  obtain ⟨witness, called, specification⟩ := run_evaluate_spec N source seed tick allowance moves input capacity draw draw_eq attempt_bound
  exact Result.ok.inj (called.symm.trans actual) ▸ specification

theorem prefix_earlier_available {N attempts draw allowance moves input drops work arrived index}
    (history : Prefix N attempts draw allowance moves input drops work arrived index)
    (attempted : U32) (before : attempted.val < index.val) :
    ∃ previous charged volume,
      Prefix N attempts draw allowance moves input previous charged volume attempted ∧
      (draw attempted ≠ none → charged.arrivals.val < allowance.val ∧
        ∃ place : Usize, FirstFree previous place.val) := by
  induction history with
  | initial => simp at before
  | @skip drops work arrived index next prior active absent advanced ih =>
    by_cases same : attempted.val = index.val
    · have equal : attempted = index := UScalar.eq_of_val_eq same
      subst attempted
      exact ⟨drops, work, arrived, prior, by simp only [absent, ne_eq, not_true_eq_false, false_implies]⟩
    · exact ih (by omega)
  | @insert drops work arrived index next place charged next_arrived drop prior active produced available free charged_work arrived_value advanced ih =>
    by_cases same : attempted.val = index.val
    · have equal : attempted = index := UScalar.eq_of_val_eq same
      subst attempted
      exact ⟨drops, work, arrived, prior, fun _ => ⟨available, place, free⟩⟩
    · exact ih (by omega)

/-- A total natural-index view; all correspondence prefixes lie below 64. -/
def attemptWord (index : Nat) : U32 :=
  U32.ofNat (index % 4294967296) (by
    change index % 4294967296 ≤ 4294967295
    have bounded := Nat.mod_lt index (by decide : 0 < 4294967296)
    omega)

private theorem attemptWord_scalar (index : U32) : attemptWord index.val = index := by
  apply UScalar.eq_of_val_eq
  have bounded : index.val < 4294967296 := by scalar_tac
  simp only [attemptWord, U32.ofNat, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt bounded]

def processedArrivals (draw : U32 → Option film.Drop) : Nat → Nat
  | 0 => 0
  | index + 1 => processedArrivals draw index + occupied (draw (attemptWord index))

def processedVolume (draw : U32 → Option film.Drop) : Nat → Nat
  | 0 => 0
  | index + 1 => processedVolume draw index + amount (draw (attemptWord index))

theorem prefix_sums {N attempts draw allowance moves input drops work arrived index}
    (history : Prefix N attempts draw allowance moves input drops work arrived index) :
    work.arrivals.val = processedArrivals draw index.val ∧
      arrived.val = processedVolume draw index.val := by
  induction history with
  | initial => simp [initialWork, processedArrivals, processedVolume]
  | @skip drops work arrived index next prior active absent advanced ih =>
    simpa only [advanced, processedArrivals, processedVolume, attemptWord_scalar,
      absent, occupied, amount, Nat.add_zero] using ih
  | @insert drops work arrived index next place charged next_arrived drop prior active produced available free charged_work arrived_value advanced ih =>
    simp only [charged_work.arrivals, arrived_value, advanced, processedArrivals, processedVolume,
      attemptWord_scalar, produced, occupied, amount, ih.1, ih.2, and_self]

theorem full_liveCount {N : Usize} {drops : Drops N} (full : Full drops) : liveCount drops = N.val := by
  suffices equal : (drops.val.map occupied).sum = drops.val.length by simpa [liveCount] using equal
  have all_full : ∀ position, position < drops.val.length → drops.val[position]! ≠ none := by
    intro position before
    exact full position (by simpa using before)
  generalize drops.val = values at all_full ⊢
  induction values with
  | nil => simp
  | cons head tail ih =>
    have present := all_full 0 (by simp)
    have occupied_head : occupied head = 1 := by cases head <;> simp_all [occupied]
    have rest := ih (by
      intro position before
      simpa using all_full (position + 1) (by simpa using before))
    simp only [List.map_cons, List.sum_cons, List.length_cons, occupied_head, rest]
    omega

structure RunSuccessProperties (N : Usize) (attempts : Nat) (draw : U32 → Option film.Drop)
    (allowance moves : U32) (input : Drops N) (value : Value N) : Prop where
  volume_balance : totalVolume input + value.arrived_nl.val = totalVolume value.drops
  inserted_count : liveCount value.drops = liveCount input + value.work.arrivals.val
  arrivals_le : value.work.arrivals.val ≤ min allowance.val (min attempts N.val)
  moves : value.work.moves = moves
  merges : value.work.merges = 0#u32
  pairs : value.work.pair_checks = 0#u32
  volume_le : value.arrived_nl.val ≤ min attempts N.val * U32.max
  arrivals_sum : value.work.arrivals.val = processedArrivals draw attempts
  volume_sum : value.arrived_nl.val = processedVolume draw attempts
  retained : ∀ position original, slot input position = some original → slot value.drops position = some original
  origin : ∀ position final, slot value.drops position = some final →
    slot input position = some final ∨ ∃ attempted, attempted.val < attempts ∧ draw attempted = some final

theorem run_successful_properties {N attempts draw allowance moves input value}
    (success : RunSuccessful N attempts draw allowance moves input value) :
    RunSuccessProperties N attempts draw allowance moves input value := by
  obtain ⟨index, history, finished⟩ := success
  have bounds := prefix_bounds history
  have count := prefix_capacity history
  have sums := prefix_sums history
  have arrival_bound : value.work.arrivals.val ≤ min attempts N.val :=
    Nat.le_min.mpr ⟨by have h := bounds.visited_le; omega, by omega⟩
  exact ⟨prefix_ledger history, prefix_count history,
    Nat.le_min.mpr ⟨bounds.allowance_le, arrival_bound⟩, bounds.moves, bounds.merges, bounds.pairs,
    bounds.ledger_le.trans (Nat.mul_le_mul_right U32.max arrival_bound),
    finished ▸ sums.1, finished ▸ sums.2,
    fun position original present => prefix_preserves_present history position original present,
    by intro position final present; simpa only [finished] using prefix_origin history position final present⟩

structure RunRefusalProperties (N : Usize) (attempts : Nat) (draw : U32 → Option film.Drop)
    (allowance carried : U32) (input : Drops N) (refusal : film.Refusal) : Prop where
  moves : refusal.work.moves = carried
  merges : refusal.work.merges = 0#u32
  pairs : refusal.work.pair_checks = 0#u32
  arrivals_le : refusal.work.arrivals.val ≤ min allowance.val attempts
  reason : refusal.reason = .Arrivals ∨ refusal.reason = .Capacity
  boundary : ∃ drops work arrived index drop,
    Prefix N attempts draw allowance carried input drops work arrived index ∧
    index.val < attempts ∧ draw index = some drop ∧
    totalVolume input + arrived.val = totalVolume drops ∧
    work.arrivals.val = processedArrivals draw index.val ∧ arrived.val = processedVolume draw index.val ∧
    ((refusal.reason = .Arrivals ∧ refusal.work = work ∧ work.arrivals = allowance) ∨
      (refusal.reason = .Capacity ∧ Charge work refusal.work ∧ work.arrivals.val < allowance.val ∧
        Full drops ∧ liveCount input + work.arrivals.val = N.val)) ∧
    ∀ earlier : U32, earlier.val < index.val →
      ∃ previous charged volume,
        Prefix N attempts draw allowance carried input previous charged volume earlier ∧
        (draw earlier ≠ none → charged.arrivals.val < allowance.val ∧ ∃ place : Usize, FirstFree previous place.val)

theorem run_refused_properties {N attempts draw allowance moves input refusal}
    (refused : RunRefused N attempts draw allowance moves input refusal) :
    RunRefusalProperties N attempts draw allowance moves input refusal := by
  obtain ⟨drops, work, arrived, index, drop, history, active, produced, denied⟩ := refused
  have bounds := prefix_bounds history
  have sums := prefix_sums history
  rcases denied with exhausted | capacity
  · obtain ⟨budget, equal⟩ := exhausted
    subst refusal
    refine ⟨bounds.moves, bounds.merges, bounds.pairs,
      Nat.le_min.mpr ⟨bounds.allowance_le, by change work.arrivals.val ≤ attempts; have h := bounds.visited_le; omega⟩,
      Or.inl rfl, drops, work, arrived, index, drop, history, active, produced,
      prefix_ledger history, sums.1, sums.2, Or.inl ⟨rfl, rfl, budget⟩, ?_⟩
    exact fun earlier before => prefix_earlier_available history earlier before
  · obtain ⟨available, full, charge, reason⟩ := capacity
    have count := prefix_count history
    have complete := full_liveCount full
    refine ⟨charge.moves.trans bounds.moves, charge.merges.trans bounds.merges, charge.pairs.trans bounds.pairs,
      Nat.le_min.mpr ⟨by rw [charge.arrivals]; omega,
        by rw [charge.arrivals]; have h := bounds.visited_le; omega⟩,
      Or.inr reason, drops, work, arrived, index, drop, history, active, produced,
      prefix_ledger history, sums.1, sums.2, Or.inr ⟨reason, charge, available, full, by omega⟩, ?_⟩
    exact fun earlier before => prefix_earlier_available history earlier before

def draw {N : Usize} (source : film.DropRegister N) (seed : film.Seed) (tick : film.Tick) :
    U32 → Option film.Drop := Rain.produce source.pane source.law.rain seed tick

def Successful (N : Usize) (source : film.DropRegister N) (seed : film.Seed) (tick : film.Tick)
    (allowance moves : U32) (input : Drops N) (value : Value N) : Prop :=
  RunSuccessful N source.law.rain.attempts.val (draw source seed tick) allowance moves input value

def Refused (N : Usize) (source : film.DropRegister N) (seed : film.Seed) (tick : film.Tick)
    (allowance moves : U32) (input : Drops N) (refusal : film.Refusal) : Prop :=
  RunRefused N source.law.rain.attempts.val (draw source seed tick) allowance moves input refusal

def Returned (N : Usize) (source : film.DropRegister N) (seed : film.Seed) (tick : film.Tick)
    (allowance moves : U32) (input : Drops N) : Outcome N → Prop
  | .Ok value => Successful N source seed tick allowance moves input value
  | .Err refusal => Refused N source seed tick allowance moves input refusal

theorem evaluate_spec (N : Usize) (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance moves : U32) (input : Drops N) (capacity : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) :
    ∃ returned, film.arrivals.evaluate input source seed tick allowance moves = ok returned ∧
      Returned N source seed tick allowance moves input returned := by
  obtain ⟨returned, called, specification⟩ := run_evaluate_spec N source seed tick allowance moves input capacity
    (draw source seed tick) (fun index => Rain.public_eq source seed tick index admitted) admitted.attempts_le
  refine ⟨returned, called, ?_⟩
  cases returned <;> exact specification

theorem returned_source {N source seed tick allowance moves input returned}
    (capacity : N.val ≤ 64) (admitted : Rain.Admitted source.pane source.law.rain)
    (specification : Returned N source seed tick allowance moves input returned) :
    film.arrivals.evaluate input source seed tick allowance moves = ok returned := by
  apply run_returned_source capacity (fun index => Rain.public_eq source seed tick index admitted) admitted.attempts_le
  cases returned <;> exact specification

theorem returned_unique {N source seed tick allowance moves input first second}
    (capacity : N.val ≤ 64) (admitted : Rain.Admitted source.pane source.law.rain)
    (a : Returned N source seed tick allowance moves input first)
    (b : Returned N source seed tick allowance moves input second) : first = second :=
  Result.ok.inj ((returned_source capacity admitted a).symm.trans (returned_source capacity admitted b))

theorem evaluate_returns (N : Usize) (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance moves : U32) (input : Drops N) (capacity : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) (returned : Outcome N)
    (actual : film.arrivals.evaluate input source seed tick allowance moves = ok returned) :
    Returned N source seed tick allowance moves input returned := by
  obtain ⟨witness, called, specification⟩ := evaluate_spec N source seed tick allowance moves input capacity admitted
  exact Result.ok.inj (called.symm.trans actual) ▸ specification

theorem evaluate_return_iff (N : Usize) (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance moves : U32) (input : Drops N) (capacity : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) (returned : Outcome N) :
    film.arrivals.evaluate input source seed tick allowance moves = ok returned ↔
      Returned N source seed tick allowance moves input returned :=
  ⟨evaluate_returns N source seed tick allowance moves input capacity admitted returned, returned_source capacity admitted⟩

theorem evaluate_no_failure (N : Usize) (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance moves : U32) (input : Drops N) (capacity : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) (error : Error) :
    film.arrivals.evaluate input source seed tick allowance moves ≠ fail error := by
  obtain ⟨returned, called, _⟩ := evaluate_spec N source seed tick allowance moves input capacity admitted
  rw [called]
  simp

theorem evaluate_no_divergence (N : Usize) (source : film.DropRegister N) (seed : film.Seed)
    (tick : film.Tick) (allowance moves : U32) (input : Drops N) (capacity : N.val ≤ 64)
    (admitted : Rain.Admitted source.pane source.law.rain) :
    film.arrivals.evaluate input source seed tick allowance moves ≠ div := by
  obtain ⟨returned, called, _⟩ := evaluate_spec N source seed tick allowance moves input capacity admitted
  rw [called]
  simp

theorem successful_properties {N source seed tick allowance moves input value}
    (success : Successful N source seed tick allowance moves input value) :
    RunSuccessProperties N source.law.rain.attempts.val (draw source seed tick) allowance moves input value :=
  run_successful_properties success

theorem refused_properties {N source seed tick allowance moves input refusal}
    (refused : Refused N source seed tick allowance moves input refusal) :
    RunRefusalProperties N source.law.rain.attempts.val (draw source seed tick) allowance moves input refusal :=
  run_refused_properties refused

theorem successful_arrived_bound {N source seed tick allowance moves input value}
    (success : Successful N source seed tick allowance moves input value)
    (admitted : Rain.Admitted source.pane source.law.rain) : value.arrived_nl.val ≤ 64 * U32.max := by
  have properties := successful_properties success
  exact properties.volume_le.trans (Nat.mul_le_mul_right U32.max
    ((Nat.min_le_left _ _).trans admitted.attempts_le))

theorem successful_preserves_present {N source seed tick allowance moves input value}
    (success : Successful N source seed tick allowance moves input value)
    (position : Nat) (original : film.Drop) (present : slot input position = some original) :
    slot value.drops position = some original := (successful_properties success).retained position original present

theorem successful_generated_birth {N source seed tick allowance moves input value}
    (success : Successful N source seed tick allowance moves input value)
    (admitted : Rain.Admitted source.pane source.law.rain)
    (position : Nat) (final : film.Drop) (empty : slot input position = none)
    (present : slot value.drops position = some final) : final.born = tick := by
  rcases (successful_properties success).origin position final present with original | ⟨index, _, produced⟩
  · rw [empty] at original
    contradiction
  · exact (Rain.produced_valid admitted produced).2.2.2.2.2

def ValidDrop (pane : film.Pane) (drop : film.Drop) : Prop :=
  drop.x.val < pane.cols.val ∧ drop.y.val < pane.rows.val ∧ 0 < drop.volume_nl.val

def ValidInput {N : Usize} (pane : film.Pane) (drops : Drops N) : Prop :=
  ∀ position drop, position < N.val → slot drops position = some drop → ValidDrop pane drop

theorem successful_valid {N source seed tick allowance moves input value}
    (success : Successful N source seed tick allowance moves input value)
    (admitted : Rain.Admitted source.pane source.law.rain)
    (valid : ValidInput source.pane input) : ValidInput source.pane value.drops := by
  intro position final active present
  rcases (successful_properties success).origin position final present with original | ⟨index, _, produced⟩
  · exact valid position final active original
  · have generated := Rain.produced_valid admitted produced
    exact ⟨generated.1, generated.2.1, generated.2.2.2.2.1⟩

theorem successful_slot_shape {N source seed tick allowance moves input value}
    (success : Successful N source seed tick allowance moves input value) (position : Nat) :
    slot value.drops position = slot input position ∨
      ∃ attempted drop, attempted.val < source.law.rain.attempts.val ∧ draw source seed tick attempted = some drop ∧
        slot input position = none ∧ slot value.drops position = some drop := by
  obtain ⟨index, history, finished⟩ := success
  simpa only [finished] using prefix_slot_shape history position

theorem refused_arrivals_bound {N source seed tick allowance moves input refusal}
    (refused : Refused N source seed tick allowance moves input refusal)
    (admitted : Rain.Admitted source.pane source.law.rain) :
    refusal.work.arrivals.val ≤ min allowance.val 64 := by
  have bound := (refused_properties refused).arrivals_le
  exact Nat.le_min.mpr ⟨bound.trans (Nat.min_le_left _ _),
    (bound.trans (Nat.min_le_right _ _)).trans admitted.attempts_le⟩

theorem refused_arrivals_charge {N source seed tick allowance moves input refusal}
    (refused : Refused N source seed tick allowance moves input refusal)
    (reason : refusal.reason = .Arrivals) : refusal.work.arrivals = allowance := by
  obtain ⟨drops, work, arrived, index, drop, history, active, produced, ledger, arrivals_sum, volume_sum, boundary, earlier⟩ :=
    (refused_properties refused).boundary
  rcases boundary with exhausted | capacity
  · rw [exhausted.2.1]
    exact exhausted.2.2
  · have impossible := capacity.1
    rw [reason] at impossible
    contradiction

theorem refused_capacity_charge {N source seed tick allowance moves input refusal}
    (refused : Refused N source seed tick allowance moves input refusal)
    (reason : refusal.reason = .Capacity) :
    ∃ index : U32, index.val < source.law.rain.attempts.val ∧
      refusal.work.arrivals.val = processedArrivals (draw source seed tick) index.val + 1 ∧
      liveCount input + processedArrivals (draw source seed tick) index.val = N.val := by
  obtain ⟨drops, work, arrived, index, drop, history, active, produced, ledger, arrivals_sum, volume_sum, boundary, earlier⟩ :=
    (refused_properties refused).boundary
  rcases boundary with exhausted | capacity
  · have impossible := exhausted.1
    rw [reason] at impossible
    contradiction
  · exact ⟨index, active, by rw [capacity.2.1.arrivals, arrivals_sum],
      by simpa only [arrivals_sum] using capacity.2.2.2.2⟩

theorem admit_no_failure {N : Usize} (drops : Drops N) (capacity : N.val ≤ 64)
    (allowance : U32) (work : film.Work) (admitted : work.arrivals.val ≤ allowance.val) (error : Error) :
    film.arrivals.admit drops allowance work ≠ fail error := by
  obtain ⟨returned, called, _⟩ := admit_spec drops capacity allowance work admitted
  rw [called]
  simp

theorem admit_no_divergence {N : Usize} (drops : Drops N) (capacity : N.val ≤ 64)
    (allowance : U32) (work : film.Work) (admitted : work.arrivals.val ≤ allowance.val) :
    film.arrivals.admit drops allowance work ≠ div := by
  obtain ⟨returned, called, _⟩ := admit_spec drops capacity allowance work admitted
  rw [called]
  simp
end Navier.SourceProofs.Film.Arrivals


/-- info: 'Navier.SourceProofs.Film.Arrivals.search_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.search_spec

/-- info: 'Navier.SourceProofs.Film.Arrivals.found_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.found_unique

/-- info: 'Navier.SourceProofs.Film.Arrivals.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.admit_spec

/-- info: 'Navier.SourceProofs.Film.Arrivals.admission_returned_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.admission_returned_unique

/-- info: 'Navier.SourceProofs.Film.Arrivals.admit_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.admit_return_iff

/-- info: 'Navier.SourceProofs.Film.Arrivals.prefix_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.prefix_bounds

/-- info: 'Navier.SourceProofs.Film.Arrivals.prefix_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.prefix_ledger

/-- info: 'Navier.SourceProofs.Film.Arrivals.prefix_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.prefix_count

/-- info: 'Navier.SourceProofs.Film.Arrivals.liveCount_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.liveCount_le

/-- info: 'Navier.SourceProofs.Film.Arrivals.prefix_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.prefix_capacity

/-- info: 'Navier.SourceProofs.Film.Arrivals.prefix_preserves_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.prefix_preserves_present

/-- info: 'Navier.SourceProofs.Film.Arrivals.prefix_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.prefix_origin

/-- info: 'Navier.SourceProofs.Film.Arrivals.prefix_slot_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.prefix_slot_shape

/-- info: 'Navier.SourceProofs.Film.Arrivals.run_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.run_loop_spec

/-- info: 'Navier.SourceProofs.Film.Arrivals.run_evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.run_evaluate_spec

/-- info: 'Navier.SourceProofs.Film.Arrivals.run_prefix_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.run_prefix_source

/-- info: 'Navier.SourceProofs.Film.Arrivals.run_returned_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.run_returned_source

/-- info: 'Navier.SourceProofs.Film.Arrivals.run_returned_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.run_returned_unique

/-- info: 'Navier.SourceProofs.Film.Arrivals.run_evaluate_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.run_evaluate_returns

/-- info: 'Navier.SourceProofs.Film.Arrivals.prefix_earlier_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.prefix_earlier_available

/-- info: 'Navier.SourceProofs.Film.Arrivals.prefix_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.prefix_sums

/-- info: 'Navier.SourceProofs.Film.Arrivals.full_liveCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.full_liveCount

/-- info: 'Navier.SourceProofs.Film.Arrivals.run_successful_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.run_successful_properties

/-- info: 'Navier.SourceProofs.Film.Arrivals.run_refused_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.run_refused_properties

/-- info: 'Navier.SourceProofs.Film.Arrivals.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.evaluate_spec

/-- info: 'Navier.SourceProofs.Film.Arrivals.returned_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.returned_source

/-- info: 'Navier.SourceProofs.Film.Arrivals.returned_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.returned_unique

/-- info: 'Navier.SourceProofs.Film.Arrivals.evaluate_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.evaluate_returns

/-- info: 'Navier.SourceProofs.Film.Arrivals.evaluate_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.evaluate_return_iff

/-- info: 'Navier.SourceProofs.Film.Arrivals.evaluate_no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.evaluate_no_failure

/-- info: 'Navier.SourceProofs.Film.Arrivals.evaluate_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.evaluate_no_divergence

/-- info: 'Navier.SourceProofs.Film.Arrivals.successful_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.successful_properties

/-- info: 'Navier.SourceProofs.Film.Arrivals.refused_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.refused_properties

/-- info: 'Navier.SourceProofs.Film.Arrivals.successful_arrived_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.successful_arrived_bound

/-- info: 'Navier.SourceProofs.Film.Arrivals.successful_preserves_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.successful_preserves_present

/-- info: 'Navier.SourceProofs.Film.Arrivals.successful_generated_birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.successful_generated_birth

/-- info: 'Navier.SourceProofs.Film.Arrivals.successful_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.successful_valid

/-- info: 'Navier.SourceProofs.Film.Arrivals.successful_slot_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.successful_slot_shape

/-- info: 'Navier.SourceProofs.Film.Arrivals.refused_arrivals_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.refused_arrivals_bound

/-- info: 'Navier.SourceProofs.Film.Arrivals.refused_arrivals_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.refused_arrivals_charge

/-- info: 'Navier.SourceProofs.Film.Arrivals.refused_capacity_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.refused_capacity_charge

/-- info: 'Navier.SourceProofs.Film.Arrivals.admit_no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.admit_no_failure

/-- info: 'Navier.SourceProofs.Film.Arrivals.admit_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (info, error, drop warning, whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Arrivals.admit_no_divergence
