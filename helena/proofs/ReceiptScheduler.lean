import Std

set_option autoImplicit false

/-!
At a fixed cut there are n distinct, one-shot pushes. Slot i publishes receipt i
when it succeeds. A seed is an already-issued receipt at the same occurrence.
Its producer push is still outstanding. Requirements are fixed and conjunctive.
Refusal or terminal failure interrupts execution of a computed order.
-/

namespace Helena.ReceiptScheduler

structure Graph (n : Nat) where
  seeded : Fin n → Bool
  needs : Fin n → List (Fin n)

abbrev Slots (n : Nat) := List (Fin n)

variable {n : Nat}

private def remove (v : Fin n) (xs : Slots n) := xs.filter (· != v)

private theorem mem_remove {v w : Fin n} {xs : Slots n} :
    w ∈ remove v xs ↔ w ∈ xs ∧ w ≠ v := by simp [remove]

private theorem shorter {v : Fin n} {xs : Slots n} (h : v ∈ xs) :
    (remove v xs).length < xs.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨v, h, by simp⟩

def missing (g : Graph n) (pending : Slots n) (producer : Fin n) : Bool :=
  pending.contains producer && !g.seeded producer

def ready (g : Graph n) (pending : Slots n) (v : Fin n) : Bool :=
  ((g.needs v).find? (missing g pending)).isNone

theorem ready_iff (g : Graph n) (pending : Slots n) (v : Fin n) :
    ready g pending v = true ↔
    ∀ r ∈ g.needs v, r ∈ pending → g.seeded r = true := by
  simp [ready, missing, Option.isNone_iff_eq_none, List.find?_eq_none]

/-- Replay checks membership before removal. A slot outside pending was
previously pushed when replay started at all slots. -/
def replay (g : Graph n) (pending : Slots n) : Slots n → Option (Slots n)
  | [] => some pending
  | v :: rest =>
    if v ∈ pending ∧ ready g pending v = true then replay g (remove v pending) rest else none

def edge (g : Graph n) (pending : Slots n) (producer consumer : Fin n) : Bool :=
  (g.needs consumer).contains producer && missing g pending producer

/-- A cycle lists producers before their consumers. The last slot points
back to the first. An empty tail denotes a self-loop. -/
structure Cycle (n : Nat) where
  first : Fin n
  tail : Slots n
  deriving DecidableEq, Repr

def chain (rel : Fin n → Fin n → Bool) (start : Fin n) : Slots n → Bool
  | [] => true
  | x :: xs => rel start x && chain rel x xs

def checkCycle (g : Graph n) (pending : Slots n) (c : Cycle n) : Bool :=
  decide (c.first :: c.tail).Nodup && chain (edge g pending) c.first (c.tail ++ [c.first])

inductive Answer (n : Nat) where
  | order (pushes : Slots n)
  | blocked (pushes : Slots n) (cycle : Cycle n)
  deriving DecidableEq, Repr

def verifyFrom (g : Graph n) (pending : Slots n) : Answer n → Bool
  | .order pushes => replay g pending pushes == some []
  | .blocked pushes cycle =>
    match replay g pending pushes with
    | some left => checkCycle g left cycle
    | none => false

def verify (g : Graph n) := verifyFrom g (List.finRange n)

private theorem cut_chain (rel : Fin n → Fin n → Bool) {goal : Fin n}
    (trail : Slots n) (origin : Fin n) (hit : goal ∈ trail) (links : chain rel origin trail = true) :
    chain rel origin (trail.takeWhile (· != goal) ++ [goal]) = true := by
  induction trail generalizing origin with
  | nil => simp at hit
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp links
    by_cases equal : head = goal
    · subst head
      simpa [chain] using first
    · have later : goal ∈ tail := (List.mem_cons.mp hit).resolve_left (Ne.symm equal)
      simpa [List.takeWhile_cons, equal, chain, first] using ih head later rest

private def takeCycle (rel : Fin n → Fin n → Bool) (start : Fin n) (trail : Slots n)
    (hit : start ∈ trail) (distinct : trail.Nodup) (path : chain rel start trail = true) :
    {c : Cycle n // (c.first :: c.tail).Nodup ∧ chain rel c.first (c.tail ++ [c.first]) = true} :=
  let segment := trail.takeWhile (· != start)
  have fresh : start ∉ segment := by
    intro hm
    have h := List.all_eq_true.mp (List.all_takeWhile (l := trail) (p := (· != start))) start hm
    simp at h
  ⟨⟨start, segment⟩,
    List.nodup_cons.mpr ⟨fresh, (List.takeWhile_sublist _).nodup distinct⟩,
    cut_chain rel trail start hit path⟩

/-- At a stuck cut every pending consumer has an actual, unissued producer. -/
private def predecessor (g : Graph n) (pending : Slots n)
    (stuck : pending.find? (ready g pending) = none) (consumer : Fin n) (hc : consumer ∈ pending) :
    {p : Fin n // edge g pending p consumer = true ∧ p ∈ pending} :=
  match found : (g.needs consumer).find? (missing g pending) with
  | none => False.elim (List.find?_eq_none.mp stuck consumer hc (by simp [ready, found]))
  | some p =>
    have member := List.mem_of_find?_eq_some found
    have absent := List.find?_some found
    ⟨p, by simp [edge, member, absent],
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp absent).1⟩

/-- On an unvisited predecessor the remaining search space strictly shrinks.
On the first repetition, trim the trail to the simple cyclic segment. -/
private def chase (g : Graph n) (pending : Slots n)
    (stuck : pending.find? (ready g pending) = none)
    (steps : Nat) (unseen : Slots n) (cur : Fin n) (trail : Slots n) (member : cur ∈ pending)
    (distinct : (cur :: trail).Nodup) (path : chain (edge g pending) cur trail = true)
    (cover : ∀ x ∈ pending, x ∈ cur :: trail ∨ x ∈ unseen) (room : unseen.length ≤ steps) :
    {c : Cycle n // checkCycle g pending c = true} :=
  let ⟨p, ep, hp⟩ := predecessor g pending stuck cur member
  if hit : p ∈ cur :: trail then
    let ⟨c, simple, closed⟩ := takeCycle (edge g pending) p (cur :: trail)
      hit distinct (by simp [chain, ep, path])
    ⟨c, by simp [checkCycle, simple, closed]⟩
  else
    have left : p ∈ unseen := (cover p hp).resolve_left hit
    have decreases := shorter left
    match steps with
    | 0 => False.elim (by omega)
    | k+1 =>
      chase g pending stuck k (remove p unseen) p (cur :: trail) hp
        (List.nodup_cons.mpr ⟨hit, distinct⟩) (by simp [chain, ep, path]) (by
          intro x hx
          by_cases same : x = p
          · exact Or.inl (List.mem_cons.mpr (Or.inl same))
          · rcases cover x hx with old | unvisited
            · exact Or.inl (List.mem_cons_of_mem _ old)
            · exact Or.inr (mem_remove.mpr ⟨unvisited, same⟩)) (by omega)
termination_by structural steps

private def prepend (v : Fin n) : Answer n → Answer n
  | .order xs => .order (v :: xs)
  | .blocked xs c => .blocked (v :: xs) c

private theorem verify_prepend (g : Graph n) (pending : Slots n) (v : Fin n)
    (hm : v ∈ pending) (hr : ready g pending v = true) (a : Answer n) :
    verifyFrom g pending (prepend v a) = verifyFrom g (remove v pending) a := by
  cases a <;> simp [prepend, verifyFrom, replay, hm, hr]

private def solve (g : Graph n) (steps : Nat) (pending : Slots n) (room : pending.length ≤ steps) :
    {a : Answer n // verifyFrom g pending a = true} :=
  match pending with
  | [] => ⟨.order [], rfl⟩
  | head :: tail =>
    let todo := head :: tail
    match picked : todo.find? (ready g todo) with
    | some v =>
      have member := List.mem_of_find?_eq_some picked
      have active := List.find?_some picked
      have decreases := shorter member
      match steps with
      | 0 => False.elim (by simp at room)
      | k+1 =>
        let ⟨a, ok⟩ := solve g k (remove v todo) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le decreases room))
        ⟨prepend v a, (verify_prepend g todo v member active a).trans ok⟩
    | none =>
      let ⟨c, ok⟩ := chase g todo picked todo.length todo head [] (by simp [todo])
        (by simp) rfl (fun _ hx => Or.inr hx) (Nat.le_refl _)
      ⟨.blocked [] c, ok⟩
termination_by structural steps

def schedule (g : Graph n) : Answer n := (solve g n (List.finRange n) (by simp)).val

theorem schedule_checked (g : Graph n) : verify g (schedule g) = true :=
  (solve g n (List.finRange n) (by simp)).property

/-- Independent, chronological meaning of an order. The done list counts
pushes, separate from the seeded receipts. -/
def LegalPrefix (g : Graph n) (done : Slots n) : Slots n → Prop
  | [] => True
  | v :: rest => v ∉ done ∧ (∀ r ∈ g.needs v, g.seeded r = true ∨ r ∈ done) ∧
      LegalPrefix g (v :: done) rest

def Complete (g : Graph n) (pushes : Slots n) : Prop :=
  LegalPrefix g [] pushes ∧ ∀ v : Fin n, v ∈ pushes

private theorem replay_legal (g : Graph n) (pushes pending done : Slots n)
    (partition : ∀ x, x ∈ pending ↔ x ∉ done) :
    (replay g pending pushes).isSome = true ↔ LegalPrefix g done pushes := by
  induction pushes generalizing pending done with
  | nil => simp [replay, LegalPrefix]
  | cons v rest ih =>
    have parts : ∀ x, x ∈ remove v pending ↔ x ∉ v :: done := by
      intro x
      simp [mem_remove, partition, and_comm]
    have readyPublic : ready g pending v = true ↔ ∀ r ∈ g.needs v, g.seeded r = true ∨ r ∈ done := by
      rw [ready_iff]
      constructor
      · intro ok r required
        by_cases doneR : r ∈ done
        · exact Or.inr doneR
        · exact Or.inl (ok r required ((partition r).mpr doneR))
      · intro ok r required pendingR
        exact (ok r required).resolve_right ((partition r).mp pendingR)
    unfold replay LegalPrefix
    split
    next valid =>
      rw [ih _ _ parts]
      exact ⟨fun h => ⟨(partition v).mp valid.1, readyPublic.mp valid.2, h⟩, fun h => h.2.2⟩
    next invalid =>
      constructor
      · intro impossible; contradiction
      · intro valid
        exact False.elim (invalid ⟨(partition v).mpr valid.1, readyPublic.mpr valid.2.1⟩)

private theorem remaining_iff (g : Graph n) (pushes pending left : Slots n) (slot : Fin n)
    (ran : replay g pending pushes = some left) :
    slot ∈ left ↔ slot ∈ pending ∧ slot ∉ pushes := by
  induction pushes generalizing pending with
  | nil => simp [replay] at ran; subst left; simp
  | cons v rest ih =>
    rw [replay] at ran
    split at ran
    next => simp [ih _ ran, mem_remove, and_assoc]
    next => contradiction

private theorem initial_partition (slot : Fin n) : slot ∈ List.finRange n ↔ slot ∉ ([] : Slots n) := by
  simp

theorem verify_order_iff (g : Graph n) (pushes : Slots n) :
    verify g (.order pushes) = true ↔ Complete g pushes := by
  change (replay g (List.finRange n) pushes == some []) = true ↔ _
  rw [beq_iff_eq]
  have legal := replay_legal g pushes (List.finRange n) [] initial_partition
  constructor
  · intro ran
    refine ⟨legal.mp (by simp [ran]), ?_⟩
    intro x
    by_cases occurs : x ∈ pushes
    · exact occurs
    · exact False.elim (List.not_mem_nil
        ((remaining_iff g _ _ _ x ran).mpr ⟨List.mem_finRange x, occurs⟩))
  · rintro ⟨valid, all⟩
    have succeeds := legal.mpr valid
    cases ran : replay g (List.finRange n) pushes with
    | none => simp [ran] at succeeds
    | some left =>
      cases left with
      | nil => rfl
      | cons x xs =>
        exact False.elim (((remaining_iff g _ _ _ x ran).mp List.mem_cons_self).2 (all x))

private theorem chain_incoming (rel : Fin n → Fin n → Bool) (origin : Fin n) (tail : Slots n)
    (linked : chain rel origin tail = true) (v : Fin n) (inside : v ∈ tail) :
    ∃ p ∈ origin :: tail, rel p v = true := by
  induction tail generalizing origin with
  | nil => simp at inside
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp linked
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨origin, List.mem_cons_self, first⟩
    · obtain ⟨p, hp, edgeAt⟩ := ih head rest later
      exact ⟨p, List.mem_cons_of_mem _ hp, edgeAt⟩

private theorem chain_sources_missing (g : Graph n) (pending : Slots n) (origin last : Fin n)
    (middle : Slots n) (linked : chain (edge g pending) origin (middle ++ [last]) = true) :
    ∀ v ∈ origin :: middle, missing g pending v = true := by
  induction middle generalizing origin with
  | nil =>
    intro v member
    have same : v = origin := by simpa using member
    subst v
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp linked).1).2
  | cons head middle ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp linked
    intro v member
    rcases List.mem_cons.mp member with rfl | later
    · exact (Bool.and_eq_true_iff.mp first).2
    · exact ih head rest v later

private theorem each_blocked (g : Graph n) (pending : Slots n) (c : Cycle n)
    (ok : checkCycle g pending c = true) :
    ∀ v ∈ c.first :: c.tail, ∃ p ∈ c.first :: c.tail, p ∈ g.needs v ∧ g.seeded p = false := by
  intro v member
  have linked := (Bool.and_eq_true_iff.mp ok).2
  have inside : v ∈ c.tail ++ [c.first] := by simpa [or_comm] using member
  obtain ⟨p, hp, actualEdge⟩ := chain_incoming _ c.first _ linked v inside
  have memberP : p ∈ c.first :: c.tail := by simpa [or_left_comm, or_comm, or_assoc] using hp
  have facts : p ∈ g.needs v ∧ p ∈ pending ∧ g.seeded p = false := by
    simpa [edge, missing] using actualEdge
  exact ⟨p, memberP, facts.1, facts.2.2⟩

/-- No legal prefix can schedule the first member of a set in which every
member requires a still-unseeded receipt from within that set. -/
private theorem avoids (g : Graph n) (members pushes done : Slots n)
    (blocked : ∀ v ∈ members, ∃ p ∈ members, p ∈ g.needs v ∧ g.seeded p = false)
    (away : ∀ v ∈ members, v ∉ done) (legal : LegalPrefix g done pushes) :
    ∀ v ∈ members, v ∉ pushes := by
  induction pushes generalizing done with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨_, enabled, suffix⟩ := legal
    have outside : x ∉ members := by
      intro inside
      obtain ⟨p, hp, needed, unseeded⟩ := blocked x inside
      rcases enabled p needed with seeded | earlier
      · simp [unseeded] at seeded
      · exact away p hp earlier
    have stillAway : ∀ v ∈ members, v ∉ x :: done := by
      intro v member
      have other : v ≠ x := fun e => outside (e ▸ member)
      simp [other, away v member]
    intro v member
    have other : v ≠ x := fun e => outside (e ▸ member)
    simp [other, ih _ stillAway suffix v member]

theorem cycle_excludes_every_order (g : Graph n) (pending : Slots n) (c : Cycle n)
    (ok : checkCycle g pending c = true) (pushes : Slots n) : ¬ Complete g pushes := by
  rintro ⟨legal, all⟩
  have absent := avoids g (c.first :: c.tail) pushes [] (each_blocked g pending c ok)
    (by simp) legal c.first List.mem_cons_self
  exact absent (all c.first)

theorem verified_blocked (g : Graph n) (pushes : Slots n) (c : Cycle n)
    (ok : verify g (.blocked pushes c) = true) :
    LegalPrefix g [] pushes ∧ ∃ pending, replay g (List.finRange n) pushes = some pending ∧
      checkCycle g pending c = true ∧ ∀ order, ¬ Complete g order := by
  cases ran : replay g (List.finRange n) pushes with
  | none => simp [verify, verifyFrom, ran] at ok
  | some pending =>
    have checked : checkCycle g pending c = true := by simpa [verify, verifyFrom, ran] using ok
    exact ⟨(replay_legal g pushes _ [] initial_partition).mp (by simp [ran]), _, rfl, checked,
      cycle_excludes_every_order g pending c checked⟩

/-- Every receipt on a verified cycle is absent from the initial seeds and from
the publications made by the supplied prefix. -/
theorem blocked_receipts_unissued (g : Graph n) (pushes : Slots n) (c : Cycle n)
    (ok : verify g (.blocked pushes c) = true) (v : Fin n) (member : v ∈ c.first :: c.tail) :
    g.seeded v = false ∧ v ∉ pushes := by
  obtain ⟨_, pending, ran, checked, _⟩ := verified_blocked g pushes c ok
  have absent := chain_sources_missing g pending c.first c.first c.tail
    (Bool.and_eq_true_iff.mp checked).2 v member
  have facts : v ∈ pending ∧ g.seeded v = false := by simpa [missing] using absent
  exact ⟨facts.2, ((remaining_iff g pushes _ _ v ran).mp facts.1).2⟩

theorem dichotomy (g : Graph n) :
    (∃ order, schedule g = .order order ∧ Complete g order) ∨
    (∃ pushes c, schedule g = .blocked pushes c ∧ verify g (.blocked pushes c) = true ∧
      ∀ order, ¬ Complete g order) := by
  cases result : schedule g with
  | order xs =>
    have ok := result ▸ schedule_checked g
    exact Or.inl ⟨xs, rfl, (verify_order_iff g xs).mp ok⟩
  | blocked xs c =>
    have ok := result ▸ schedule_checked g
    obtain ⟨_, _, _, _, excludes⟩ := verified_blocked g xs c ok
    exact Or.inr ⟨xs, c, rfl, ok, excludes⟩

namespace Examples

/-- Left is slot 0, right is slot 1. Only the left head can be pre-issued. -/
def heldPair (earlyLeft : Bool) : Graph 2 :=
  ⟨fun v => earlyLeft && v == 0, fun v => if v == 0 then [1] else [0]⟩

theorem mutual_held_deadlock : schedule (heldPair false) = .blocked [] ⟨0, [1]⟩ := by decide +kernel
theorem mutual_held_seeded : schedule (heldPair true) = .order [1, 0] := by decide +kernel

def emptyGraph : Graph 0 := ⟨fun _ => false, fun _ => []⟩
def selfLoop : Graph 1 := ⟨fun _ => false, fun _ => [0]⟩
def linearChain : Graph 3 :=
  ⟨fun _ => false, fun v => if v == 0 then [2] else if v == 1 then [0] else []⟩
def readyAndStuck : Graph 3 :=
  ⟨fun _ => false, fun v => if v == 0 then [] else if v == 1 then [2] else [1]⟩
def leadsIntoCycle : Graph 3 :=
  ⟨fun _ => false, fun v => if v == 1 then [2] else [1]⟩
def directedTriangle : Graph 3 :=
  ⟨fun _ => false, fun v => if v == 0 then [1] else if v == 1 then [2] else [0]⟩

theorem basic_schedules :
    schedule emptyGraph = .order [] ∧
    schedule linearChain = .order [2, 0, 1] ∧
    schedule selfLoop = .blocked [] ⟨0, []⟩ ∧
    schedule readyAndStuck = .blocked [0] ⟨1, [2]⟩ ∧
    schedule leadsIntoCycle = .blocked [] ⟨1, [2]⟩ ∧
    schedule directedTriangle = .blocked [] ⟨0, [2, 1]⟩ := by decide +kernel

theorem rejects_bad_certificates :
    verify (heldPair true) (.order [1]) = false ∧
    verify (heldPair true) (.order [1, 1, 0]) = false ∧
    verify (heldPair true) (.order [0, 1]) = false ∧
    verify (heldPair true) (.blocked [] ⟨0, [1]⟩) = false ∧
    verify (heldPair true) (.blocked [1] ⟨0, [1]⟩) = false ∧
    verify (heldPair false) (.blocked [0] ⟨0, [1]⟩) = false ∧
    verify directedTriangle (.blocked [] ⟨0, [1, 2]⟩) = false ∧
    verify (heldPair false) (.blocked [] ⟨0, [1, 0, 1]⟩) = false := by decide

end Examples

end Helena.ReceiptScheduler

/-- info: 'Helena.ReceiptScheduler.ready_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.ready_iff

/-- info: 'Helena.ReceiptScheduler.schedule_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.schedule_checked

/-- info: 'Helena.ReceiptScheduler.verify_order_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.verify_order_iff

/-- info: 'Helena.ReceiptScheduler.cycle_excludes_every_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.cycle_excludes_every_order

/-- info: 'Helena.ReceiptScheduler.verified_blocked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.verified_blocked

/-- info: 'Helena.ReceiptScheduler.blocked_receipts_unissued' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.blocked_receipts_unissued

/-- info: 'Helena.ReceiptScheduler.dichotomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.dichotomy

/-- info: 'Helena.ReceiptScheduler.Examples.mutual_held_deadlock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.Examples.mutual_held_deadlock

/-- info: 'Helena.ReceiptScheduler.Examples.mutual_held_seeded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.Examples.mutual_held_seeded

/-- info: 'Helena.ReceiptScheduler.Examples.basic_schedules' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.Examples.basic_schedules

/-- info: 'Helena.ReceiptScheduler.Examples.rejects_bad_certificates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Helena.ReceiptScheduler.Examples.rejects_bad_certificates
