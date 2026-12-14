import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation

/-! A finite deterministic two-counter program and two independent validators of
one shared edge word. The halting location has no outgoing edge. Each validator
keeps one natural number, including after rejection. -/

namespace Navier.ObservationCertificates.GuardedVariance.TwoCounter

/-- Ordinary instruction locations and a distinguished halt, represented by `none`. -/
abbrev Location (n : ℕ) := Option (Fin n)

/-- Counter `false` is A and `true` is B. Both jumps of a test are explicit. -/
inductive Instruction (n : ℕ) where
  | inc (side : Bool) (target : Location n)
  | test (side : Bool) (zeroTarget positiveTarget : Location n)

structure Program (n : ℕ) where
  start : Location n
  code : Fin n → Instruction n

namespace Instruction

variable {n : ℕ}

def side : Instruction n → Bool
  | .inc j _ | .test j _ _ => j

/-- Increment has one label. A test has two labels even if its targets coincide. -/
def Choice : Instruction n → Type
  | .inc _ _ => Unit
  | .test _ _ _ => Bool

instance (i : Instruction n) : Fintype i.Choice := by
  cases i <;> unfold Choice <;> infer_instance

instance (i : Instruction n) : DecidableEq i.Choice := by
  cases i <;> unfold Choice <;> infer_instance

def choose : (i : Instruction n) → ℕ → i.Choice
  | .inc _ _, _ => ()
  | .test _ _ _, k => decide (k = 0)

def target : (i : Instruction n) → i.Choice → Location n
  | .inc _ t, _ => t
  | .test _ z p, b => if b = true then z else p

end Instruction

/-- The instruction determines which edge labels exist at each program location. -/
abbrev Edge {n : ℕ} (P : Program n) := (s : Fin n) × (P.code s).Choice

inductive Change where
  | up | stay | down

def Change.onNat : Change → ℕ → ℕ
  | .up, v => v + 1
  | .stay, v => v
  | .down, v => v - 1

inductive Operation where
  | increment | zero | decrement

def Operation.enabled : Operation → Bool → Bool
  | .increment, _ => true
  | .zero, oldZero => oldZero
  | .decrement, oldZero => !oldZero

def Operation.change : Operation → Change
  | .increment => .up
  | .zero => .stay
  | .decrement => .down

def Instruction.operation {n : ℕ} : (i : Instruction n) → i.Choice → Operation
  | .inc _ _, _ => .increment
  | .test _ _ _, b => if b = true then .zero else .decrement

private theorem Instruction.enabled_iff {n : ℕ} (i : Instruction n) (b : i.Choice) (v : ℕ) :
    (i.operation b).enabled (decide (v = 0)) = true ↔ b = i.choose v := by
  cases i with
  | inc => cases b; simp [operation, Operation.enabled, choose]
  | test => cases b <;> by_cases h : v = 0 <;> simp [operation, Operation.enabled, choose, h]

namespace Edge

variable {n : ℕ} {P : Program n}

def side (e : Edge P) : Bool := (P.code e.1).side

def operation (e : Edge P) : Operation := (P.code e.1).operation e.2

def target (e : Edge P) : Location n := (P.code e.1).target e.2

end Edge

structure Config (n : ℕ) where
  pc : Location n
  value : Bool → ℕ

def initial {n : ℕ} (P : Program n) (a b : ℕ) : Config n :=
  ⟨P.start, fun side => if side then b else a⟩

variable {n : ℕ} (P : Program n)

/-- Whole-machine transition checked against a supplied label. The machine
updates the named counter only, after checking the instruction and old value. -/
def advance (x : Config n) (e : Edge P) : Option (Config n) :=
  if x.pc = some e.1 ∧ e.operation.enabled (decide (x.value e.side = 0)) then
    some ⟨e.target, fun j => if j = e.side then e.operation.change.onNat (x.value j) else x.value j⟩
  else none

theorem advance_exists_iff (x : Config n) (s : Fin n) (b : (P.code s).Choice) :
    (∃ y, advance P x ⟨s, b⟩ = some y) ↔
      x.pc = some s ∧ b = (P.code s).choose (x.value (P.code s).side) := by
  constructor
  · rintro ⟨y, h⟩
    unfold advance at h
    split at h
    next ok => exact ⟨ok.1, (Instruction.enabled_iff _ _ _).mp ok.2⟩
    next => contradiction
  · rintro ⟨pc, choice⟩
    unfold advance
    rw [if_pos ⟨pc, (Instruction.enabled_iff _ _ _).mpr choice⟩]
    exact ⟨_, rfl⟩

/-- Autonomous machine execution chooses its own edge from the current instruction. -/
def next (x : Config n) : Option (Config n) :=
  x.pc.bind fun s => advance P x ⟨s, (P.code s).choose (x.value (P.code s).side)⟩

theorem step_iff_next (x y : Config n) : (∃ e : Edge P, advance P x e = some y) ↔
    next P x = some y := by
  constructor
  · rintro ⟨⟨s, b⟩, h⟩
    obtain ⟨pc, choice⟩ := (advance_exists_iff P x s b).mp ⟨y, h⟩
    simpa only [next, pc, Option.bind_some, ← choice] using h
  · intro h
    cases pc : x.pc with
    | none => simp [next, pc] at h
    | some s =>
      refine ⟨⟨s, (P.code s).choose (x.value (P.code s).side)⟩, ?_⟩
      simpa only [next, pc, Option.bind_some] using h

theorem next_none_iff (x : Config n) : next P x = none ↔ x.pc = none := by
  cases pc : x.pc with
  | none => simp [next, pc]
  | some s =>
    obtain ⟨y, h⟩ := (advance_exists_iff P x s ((P.code s).choose (x.value (P.code s).side))).mpr
      ⟨pc, rfl⟩
    simp [next, pc, h]

/-- A trace checks each candidate label against the whole machine. -/
inductive Trace : Config n → List (Edge P) → Config n → Prop where
  | nil (x : Config n) : Trace x [] x
  | cons {x y z : Config n} {e : Edge P} {w : List (Edge P)}
      (step : advance P x e = some y) (tail : Trace y w z) : Trace x (e :: w) z

/-- The outer `none` is permanent rejection. A live validator may itself be at
the program's halting location. The counter is retained in either case. -/
structure Validator (n : ℕ) where
  position : Option (Location n)
  counter : ℕ

def project (side : Bool) (x : Config n) : Validator n := ⟨some x.pc, x.value side⟩

def rejected (v : ℕ) : Validator n := ⟨none, v⟩

def accepts (s : Validator n) : Bool := decide (s.position = some none)

/-- Executable local table row. Its inputs are finite control, the common edge
and one Boolean. The row never reads the other counter. -/
def validatorRow (side : Bool) (e : Edge P) (position : Option (Location n)) (oldZero : Bool) :
    Option (Location n) × Change :=
  if position = some (some e.1) then
    if side = e.side then
      if e.operation.enabled oldZero then (some e.target, e.operation.change) else (none, .stay)
    else (some e.target, .stay)
  else (none, .stay)

def validate (side : Bool) (s : Validator n) (e : Edge P) : Validator n :=
  let row := validatorRow P side e s.position (decide (s.counter = 0))
  ⟨row.1, row.2.onNat s.counter⟩

def runValidator (side : Bool) (w : List (Edge P)) (s : Validator n) : Validator n :=
  w.foldl (validate P side) s

theorem validate_wrong_source (side : Bool) (s : Validator n) (e : Edge P)
    (wrong : s.position ≠ some (some e.1)) : validate P side s e = rejected s.counter := by
  simp [validate, validatorRow, wrong, rejected, Change.onNat]

theorem validate_wrong_branch (s : Validator n) (e : Edge P)
    (wrong : e.operation.enabled (decide (s.counter = 0)) = false) :
    validate P e.side s e = rejected s.counter := by
  by_cases h : s.position = some (some e.1) <;>
    simp [validate, validatorRow, h, wrong, rejected, Change.onNat]

theorem runValidator_rejected (side : Bool) (w : List (Edge P)) (v : ℕ) :
    runValidator P side w (rejected v) = rejected v := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change runValidator P side w (validate P side (rejected v) e) = _
    rw [validate_wrong_source P side _ e (by simp [rejected])]
    exact ih

private theorem validate_of_advance (x y : Config n) (e : Edge P) (h : advance P x e = some y)
    (side : Bool) : validate P side (project side x) e = project side y := by
  unfold advance at h
  split at h
  next allowed =>
    rcases allowed with ⟨pc, guard⟩
    cases Option.some.inj h
    by_cases owns : side = e.side
    · subst side
      simp [validate, validatorRow, project, pc, guard]
    · simp [validate, validatorRow, project, pc, owns, Change.onNat]
  next => contradiction

private theorem rejected_of_advance_none (x : Config n) (e : Edge P) (h : advance P x e = none) :
    ∃ side, validate P side (project side x) e = rejected (x.value side) := by
  refine ⟨e.side, ?_⟩
  by_cases pc : x.pc = some e.1
  · have guard : e.operation.enabled (decide (x.value e.side = 0)) = false := by
      cases g : e.operation.enabled (decide (x.value e.side = 0)) <;> simp_all [advance]
    exact validate_wrong_branch P _ e guard
  · exact validate_wrong_source P _ _ e (by simpa [project] using pc)

private theorem eq_of_project (x y : Config n)
    (same : ∀ side, project side x = project side y) : x = y := by
  have loc : x.pc = y.pc := Option.some.inj (congrArg Validator.position (same false))
  have val : x.value = y.value := funext fun j => congrArg Validator.counter (same j)
  cases x; cases y; simp_all

/-- Surviving validators recover both actual counters and the actual final
location. A rejected validator can never satisfy a live endpoint equality. -/
theorem trace_iff_validators (x y : Config n) (w : List (Edge P)) :
    Trace P x w y ↔ ∀ side, runValidator P side w (project side x) = project side y := by
  induction w generalizing x with
  | nil =>
    constructor
    · intro h; cases h; intro _; rfl
    · intro h; cases eq_of_project x y h; exact .nil _
  | cons e w ih =>
    cases h : advance P x e with
    | none =>
      obtain ⟨side, fails⟩ := rejected_of_advance_none P x e h
      constructor
      · intro tr
        cases tr with | cons step _ => simp_all
      · intro all
        have eq := all side
        change runValidator P side w (validate P side (project side x) e) = project side y at eq
        rw [fails, runValidator_rejected] at eq
        have impossible := congrArg Validator.position eq
        simp [rejected, project] at impossible
    | some z =>
      have valid (side : Bool) := validate_of_advance P x z e h side
      constructor
      · intro tr side
        cases tr with
        | cons step tail =>
          cases Option.some.inj (h.symm.trans step)
          change runValidator P side w (validate P side (project side x) e) = _
          rw [valid]
          exact (ih z).mp tail side
      · intro all
        apply Trace.cons h ((ih z).mpr ?_)
        intro side
        have eq := all side
        change runValidator P side w (validate P side (project side x) e) = _ at eq
        rwa [valid] at eq

/-- Simultaneous acceptance of this very word is equivalent to a genuine
halting trace. The empty word accepts exactly at an initially halted program. -/
theorem accepts_both_iff_trace (x : Config n) (w : List (Edge P)) :
    (∀ side, accepts (runValidator P side w (project side x)) = true) ↔
      ∃ y, Trace P x w y ∧ y.pc = none := by
  constructor
  · intro both
    let y : Config n := ⟨none, fun side => (runValidator P side w (project side x)).counter⟩
    refine ⟨y, (trace_iff_validators P x y w).mpr ?_, rfl⟩
    intro side
    have h := of_decide_eq_true (both side)
    change (runValidator P side w (project side x)).position = some none at h
    cases hv : runValidator P side w (project side x) with
    | mk pos v => simp_all [project, y]
  · rintro ⟨y, trace, halting⟩ side
    rw [(trace_iff_validators P x y w).mp trace side]
    simp [accepts, project, halting]

theorem truncated_trace (x y : Config n) (w : List (Edge P)) (trace : Trace P x w y)
    (active : y.pc ≠ none) (side : Bool) : accepts (runValidator P side w (project side x)) = false := by
  rw [(trace_iff_validators P x y w).mp trace side]
  simp [accepts, project, active]

/-- The source problem uses the autonomous successor and its ordinary finite
reachability relation, with no supplied label word. -/
def Halts (x : Config n) : Prop :=
  ∃ y, Relation.ReflTransGen (fun u v => next P u = some v) x y ∧ y.pc = none

theorem trace_exists_iff_reachable (x y : Config n) :
    (∃ w, Trace P x w y) ↔ Relation.ReflTransGen (fun u v => next P u = some v) x y := by
  constructor
  · rintro ⟨w, tr⟩
    induction tr with
    | nil => exact .refl
    | cons step _ ih => exact .head ((step_iff_next P _ _).mp ⟨_, step⟩) ih
  · intro reach
    induction reach using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], .nil _⟩
    | head step _ ih =>
      obtain ⟨w, tail⟩ := ih
      obtain ⟨e, label⟩ := (step_iff_next P _ _).mpr step
      exact ⟨e :: w, .cons label tail⟩

theorem halts_iff_exists_accepted_word (x : Config n) : Halts P x ↔
    ∃ w, ∀ side, accepts (runValidator P side w (project side x)) = true := by
  constructor
  · rintro ⟨y, reachable, pc⟩
    obtain ⟨w, trace⟩ := (trace_exists_iff_reachable P x y).mpr reachable
    exact ⟨w, (accepts_both_iff_trace P x w).mpr ⟨y, trace, pc⟩⟩
  · rintro ⟨w, both⟩
    obtain ⟨y, trace, pc⟩ := (accepts_both_iff_trace P x w).mp both
    exact ⟨y, (trace_exists_iff_reachable P x y).mp ⟨w, trace⟩, pc⟩

end Navier.ObservationCertificates.GuardedVariance.TwoCounter
