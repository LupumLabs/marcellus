import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

/-! Integer drop-law specification. This is not extracted Rust correspondence,
    a continuum film model, or a theorem about Wasmtime fuel. -/
namespace Navier.Film

structure Drop where
  x : Nat
  y : Nat
  volume : Nat
  born : Nat
  deriving DecidableEq, Repr

structure Pane where
  cols : Nat
  rows : Nat
  deriving DecidableEq

def inside (pane : Pane) (drop : Drop) : Bool :=
  drop.x < pane.cols && drop.y < pane.rows

structure Band where
  ceiling : Nat
  speed : Nat
  deriving DecidableEq

/-- The first inclusive ceiling owns the band; admitted laws cover all words. -/
def speedAt (volume : Nat) : List Band → Nat
  | [] => 0
  | band :: rest => if volume ≤ band.ceiling then band.speed else speedAt volume rest

structure Law where
  critical : Nat
  evaporation : Nat
  bands : List Band

/-- A signed injected displacement, represented without subtraction underflow. -/
structure Wind where
  left : Nat
  right : Nat

structure Update where
  drop : Option Drop
  runoff : Nat
  evaporated : Nat
  moved : Bool

/-- Evaporation first, then one pinned-or-sliding update. All crossed edges drain. -/
def advance (pane : Pane) (law : Law) (wind : Wind) (drop : Drop) : Update :=
  let lost := min drop.volume law.evaporation
  let volume := drop.volume - lost
  if volume = 0 then ⟨none, 0, lost, false⟩ else
  let remaining := { drop with volume := volume }
  if volume < law.critical then ⟨some remaining, 0, lost, false⟩ else
  let speed := speedAt volume law.bands
  if speed = 0 ∧ wind.left = 0 ∧ wind.right = 0 then ⟨some remaining, 0, lost, false⟩ else
  let moved := { remaining with x := drop.x + wind.right - wind.left, y := drop.y + speed }
  if wind.left ≤ drop.x + wind.right ∧ inside pane moved then
    ⟨some moved, 0, lost, true⟩
  else ⟨none, volume, lost, true⟩

def amount (drop : Option Drop) : Nat := drop.map Drop.volume |>.getD 0

theorem advance_ledger (pane : Pane) (law : Law) (wind : Wind) (drop : Drop) :
    let result := advance pane law wind drop
    drop.volume = amount result.drop + result.runoff + result.evaporated := by
  have h := Nat.min_le_left drop.volume law.evaporation
  simp only [advance]
  split
  · simp only [amount, Option.map, Option.getD]; omega
  · split
    · dsimp [amount]; omega
    · split
      · dsimp [amount]; omega
      · split <;> dsimp [amount] <;> omega

/-- The earlier canonical centre survives; merging adds water, never radius words. -/
def merge (anchor other : Drop) : Drop :=
  { anchor with volume := anchor.volume + other.volume, born := min anchor.born other.born }

theorem merge_ledger (anchor other : Drop) :
    (merge anchor other).volume = anchor.volume + other.volume := rfl

theorem merge_anchor (anchor other : Drop) :
    (merge anchor other).x = anchor.x ∧ (merge anchor other).y = anchor.y := ⟨rfl, rfl⟩

/-- Euclidean centre distance in whole pane cells. -/
def near (radius : Nat) (a b : Drop) : Bool :=
  let dx := (a.x - b.x) + (b.x - a.x)
  let dy := (a.y - b.y) + (b.y - a.y)
  dx * dx + dy * dy ≤ radius * radius

inductive MergeRefusal where
  | budget
  | volume
  deriving DecidableEq

/-- One lexicographically selected pair. The anchor never changes position. -/
def inspectPair (radius remaining : Nat) (a b : Drop) :
    Except MergeRefusal (Drop × Option Drop × Nat) :=
  if near radius a b then
    if remaining = 0 then .error .budget
    else if a.volume + b.volume > 2^32 - 1 then .error .volume
    else .ok (merge a b, none, remaining - 1)
  else .ok (a, some b, remaining)

def nextTick (previous : Option Nat) (requested : Nat) : Bool :=
  match previous with
  | none => requested < 2^64
  | some last => requested = last + 1 && requested < 2^64

theorem terminal_tick_refuses (requested : Nat) :
    nextTick (some (2^64 - 1)) requested = false := by
  simp only [nextTick, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

structure Budget where
  arrivals : Nat
  merges : Nat
  moves : Nat

structure Work where
  arrivals : Nat
  merges : Nat
  moves : Nat
  pairs : Nat

def withinBudget (budget : Budget) (work : Work) : Prop :=
  work.arrivals ≤ budget.arrivals ∧ work.merges ≤ budget.merges ∧ work.moves ≤ budget.moves

/-- Pair inspection is independent of successful merge allowance. -/
def pairBound : Nat → Nat
  | 0 => 0
  | n + 1 => n + pairBound n

theorem sixty_four_pair_bound : pairBound 64 = 2016 := by decide +kernel

structure Ledger where
  onPane : Nat
  arrived : Nat
  runoff : Nat
  evaporated : Nat
  deriving DecidableEq

def Balanced (state : Ledger) : Prop :=
  state.arrived = state.onPane + state.runoff + state.evaporated

inductive Transfer where
  | arrival (volume : Nat)
  | runoff (volume : Nat)
  | evaporation (volume : Nat)
  deriving DecidableEq

def transfer (state : Ledger) : Transfer → Option Ledger
  | .arrival v => some { state with onPane := state.onPane + v, arrived := state.arrived + v }
  | .runoff v => if v ≤ state.onPane then
      some { state with onPane := state.onPane - v, runoff := state.runoff + v } else none
  | .evaporation v => if v ≤ state.onPane then
      some { state with onPane := state.onPane - v, evaporated := state.evaporated + v } else none

theorem transfer_balanced (before after : Ledger) (event : Transfer)
    (balance : Balanced before) (accepted : transfer before event = some after) : Balanced after := by
  cases event <;> simp only [transfer] at accepted
  · cases accepted; simp only [Balanced] at *; omega
  · split at accepted
    · cases accepted; simp only [Balanced] at *; omega
    · contradiction
  · split at accepted
    · cases accepted; simp only [Balanced] at *; omega
    · contradiction

def applyTransfers (state : Ledger) : List Transfer → Option Ledger
  | [] => some state
  | event :: rest => (transfer state event).bind (fun next => applyTransfers next rest)

theorem transfers_balanced (events : List Transfer) (before after : Ledger)
    (balance : Balanced before) (accepted : applyTransfers before events = some after) : Balanced after := by
  induction events generalizing before with
  | nil => simp only [applyTransfers] at accepted; cases accepted; exact balance
  | cons event rest ih =>
    simp only [applyTransfers] at accepted
    cases h : transfer before event with
    | none => simp [h] at accepted
    | some next =>
      simp only [h, Option.bind_some] at accepted
      exact ih next (transfer_balanced before next event balance h) accepted

/-- Failure leaves the source untouched; only a fully prepared result is installed. -/
def commitOrKeep (source : Ledger) (candidate : Option Ledger) : Ledger := candidate.getD source

theorem refusal_unchanged (source : Ledger) : commitOrKeep source none = source := rfl

theorem accepted_ledger (events : List Transfer) (source : Ledger) (balance : Balanced source) :
    Balanced (commitOrKeep source (applyTransfers source events)) := by
  cases h : applyTransfers source events with
  | none => exact balance
  | some target => exact transfers_balanced events source target balance h

/-- A restored state and the same driver sequence are definitionally the same run. -/
def replay {State Driver : Type} (step : State → Driver → State) (source : State) (drivers : List Driver) : State :=
  drivers.foldl step source

theorem replay_equal {State Driver : Type} (step : State → Driver → State)
    (source restored : State) (same : restored = source) (drivers : List Driver) :
    replay step restored drivers = replay step source drivers := by cases same; rfl

end Navier.Film
