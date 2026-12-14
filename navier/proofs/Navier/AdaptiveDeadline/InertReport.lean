import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A rational control for an inert block of report-selected spectator remeshes.
The first comparison fixes the suffix mode. Later comparisons read the reached
spectator stock and update public interval registers. The suffix has two
observations, and its transfer depends on the difference between split halves. -/

namespace Navier.AdaptiveDeadline.InertReport

set_option autoImplicit false

inductive Side where
  | left
  | right
  deriving DecidableEq

/-- The weak comparison owns equality. -/
def reportSide (reading threshold : ℚ) : Side :=
  if reading < threshold then .left else .right

/-- Left endpoints are included. The flag records ownership of the right endpoint. -/
structure Interval where
  lower : ℚ
  upper : ℚ
  upperClosed : Bool
  ordered : lower < upper

namespace Interval

def Contains (i : Interval) (x : ℚ) : Prop :=
  i.lower ≤ x ∧ (x < i.upper ∨ (i.upperClosed = true ∧ x = i.upper))

def midpoint (i : Interval) : ℚ :=
  (i.lower + i.upper) / 2

theorem lower_lt_midpoint (i : Interval) : i.lower < i.midpoint := by
  unfold midpoint
  linarith only [i.ordered]

theorem midpoint_lt_upper (i : Interval) : i.midpoint < i.upper := by
  unfold midpoint
  linarith only [i.ordered]

def half (i : Interval) : Side → Interval
  | .left => ⟨i.lower, i.midpoint, false, i.lower_lt_midpoint⟩
  | .right => ⟨i.midpoint, i.upper, i.upperClosed, i.midpoint_lt_upper⟩

theorem contains_upper_iff (i : Interval) : i.Contains i.upper ↔ i.upperClosed = true := by
  simp [Contains, i.ordered.le]

theorem contains_left_iff (i : Interval) {x : ℚ} :
    (i.half .left).Contains x ↔ i.Contains x ∧ x < i.midpoint := by
  simp only [Contains, half, Bool.false_eq_true, false_and, or_false]
  constructor
  · rintro ⟨lower, beforeMidpoint⟩
    exact ⟨⟨lower, .inl (beforeMidpoint.trans i.midpoint_lt_upper)⟩, beforeMidpoint⟩
  · rintro ⟨⟨lower, _⟩, beforeMidpoint⟩
    exact ⟨lower, beforeMidpoint⟩

theorem contains_right_iff (i : Interval) {x : ℚ} :
    (i.half .right).Contains x ↔ i.Contains x ∧ i.midpoint ≤ x := by
  constructor
  · rintro ⟨afterMidpoint, upper⟩
    exact ⟨⟨i.lower_lt_midpoint.le.trans afterMidpoint, upper⟩, afterMidpoint⟩
  · rintro ⟨⟨_, upper⟩, afterMidpoint⟩
    exact ⟨afterMidpoint, upper⟩

/-- For the reported side, the child contains exactly the parent points
satisfying that comparison, including its owned boundary. -/
theorem contains_report_iff (i : Interval) {x : ℚ} :
    (i.half (reportSide x i.midpoint)).Contains x ↔ i.Contains x := by
  by_cases left : x < i.midpoint
  · rw [reportSide, if_pos left, contains_left_iff]
    exact and_iff_left left
  · rw [reportSide, if_neg left, contains_right_iff]
    exact and_iff_left (le_of_not_gt left)

theorem midpoint_ownership (i : Interval) :
    reportSide i.midpoint i.midpoint = .right ∧
      ¬ (i.half .left).Contains i.midpoint ∧ (i.half .right).Contains i.midpoint := by
  refine ⟨by simp [reportSide], ?_, ?_⟩
  · exact fun found => (lt_irrefl i.midpoint) (i.contains_left_iff.mp found).2
  · exact i.contains_right_iff.mpr
      ⟨⟨i.lower_lt_midpoint.le, .inl i.midpoint_lt_upper⟩, le_rfl⟩

end Interval

inductive Spectator where
  | coarse (amount : ℚ)
  | split (first second : ℚ)

namespace Spectator

def stock : Spectator → ℚ
  | .coarse amount => amount
  | .split first second => first + second

def imbalance : Spectator → ℚ
  | .coarse _ => 0
  | .split first second => first - second

/-- A left report selects the coarse chart and a right report selects the split chart. -/
def remesh : Spectator → Side → Spectator
  | .coarse amount, .left => .coarse amount
  | .coarse amount, .right => .split (amount / 2) (amount / 2)
  | .split first second, .left => .coarse (first + second)
  | .split first second, .right => .split first second

theorem remesh_stock (spectator : Spectator) (side : Side) :
    (spectator.remesh side).stock = spectator.stock := by
  cases spectator <;> cases side <;> simp [remesh, stock]

theorem remesh_balanced (spectator : Spectator) (side : Side)
    (balanced : spectator.imbalance = 0) : (spectator.remesh side).imbalance = 0 := by
  cases spectator <;> cases side <;> simp_all [remesh, imbalance]

end Spectator

inductive Label where
  | a
  | b
  deriving DecidableEq

def Side.coveringLabel : Side → Label
  | .left => .b
  | .right => .a

/-- Both probe stocks start at two and are observed against threshold three.
The mode picks the receiving probe. The declared transfer reads the imbalance. -/
def Side.suffixScore (mode : Side) (imbalance : ℚ) (label : Label) : ℚ :=
  let transfer := 2 - 2 * imbalance
  if label = mode.coveringLabel then transfer - 1 else -transfer - 1

def spectatorAmount (x : ℚ) : ℚ :=
  1 + x / 2

theorem amount_report (x threshold : ℚ) :
    reportSide (spectatorAmount x) (spectatorAmount threshold) = reportSide x threshold := by
  have comparison : spectatorAmount x < spectatorAmount threshold ↔ x < threshold := by
    unfold spectatorAmount
    constructor <;> intro strict <;> linarith only [strict]
  simp only [reportSide, comparison]

structure State where
  mode : Side
  interval : Interval
  spectator : Spectator

namespace State

structure Realizes (s : State) (x : ℚ) : Prop where
  inside : s.interval.Contains x
  stock : s.spectator.stock = spectatorAmount x
  balanced : s.spectator.imbalance = 0

def report (s : State) : Side :=
  reportSide s.spectator.stock (spectatorAmount s.interval.midpoint)

def advance (s : State) : State :=
  let side := s.report
  ⟨s.mode, s.interval.half side, s.spectator.remesh side⟩

def run (s : State) : ℕ → State
  | 0 => s
  | n + 1 => (s.run n).advance

theorem report_of_stock (s : State) {x : ℚ}
    (stock : s.spectator.stock = spectatorAmount x) :
    s.report = reportSide x s.interval.midpoint := by
  rw [report, stock, amount_report]

theorem advance_realizes (s : State) {x : ℚ} (h : s.Realizes x) :
    s.advance.Realizes x := by
  refine ⟨?_, (s.spectator.remesh_stock s.report).trans h.stock,
    s.spectator.remesh_balanced s.report h.balanced⟩
  change (s.interval.half s.report).Contains x
  rw [s.report_of_stock h.stock, Interval.contains_report_iff]
  exact h.inside

theorem advance_midpoint (s : State) (h : s.Realizes s.interval.midpoint) :
    s.report = .right ∧ s.advance.interval.Contains s.interval.midpoint := by
  have right := (s.report_of_stock h.stock).trans s.interval.midpoint_ownership.1
  exact ⟨right, (s.advance_realizes h).inside⟩

theorem run_realizes (s : State) (n : ℕ) {x : ℚ} (h : s.Realizes x) :
    (s.run n).Realizes x := by
  induction n with
  | zero => exact h
  | succ n ih => exact (s.run n).advance_realizes ih

theorem run_mode (s : State) (n : ℕ) : (s.run n).mode = s.mode := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

def suffixReads (s : State) : List (Label × ℚ) :=
  [(.a, s.mode.suffixScore s.spectator.imbalance .a),
   (.b, s.mode.suffixScore s.spectator.imbalance .b)]

/-- Every reached state has the same two enabled observations and scores as
the block entry. With zero imbalance those reads depend only on the mode. -/
theorem run_suffix_reads (s : State) (n : ℕ) {x : ℚ} (h : s.Realizes x) :
    (s.run n).suffixReads = s.suffixReads := by
  simp only [suffixReads, s.run_mode n, (s.run_realizes n h).balanced, h.balanced]

theorem covering_read (s : State) (balanced : s.spectator.imbalance = 0) :
    (s.mode.coveringLabel, 1) ∈ s.suffixReads := by
  cases mode : s.mode <;> norm_num [suffixReads, mode, balanced, Side.suffixScore,
    Side.coveringLabel]

private def domain : Interval :=
  ⟨-1, 1, true, by norm_num⟩

/-- Block entry after the first sign report. The spectator is still coarse. -/
def initial (x : ℚ) : State :=
  let stock := spectatorAmount x
  let mode := reportSide stock (spectatorAmount domain.midpoint)
  ⟨mode, domain.half mode, .coarse stock⟩

theorem initial_mode (x : ℚ) : (initial x).mode = reportSide x 0 := by
  rw [initial, amount_report]
  norm_num [domain, Interval.midpoint]

theorem initial_realizes {x : ℚ} (lower : -1 ≤ x) (upper : x ≤ 1) :
    (initial x).Realizes x := by
  refine ⟨?_, rfl, rfl⟩
  change (domain.half (reportSide (spectatorAmount x) (spectatorAmount domain.midpoint))).Contains x
  rw [amount_report, Interval.contains_report_iff]
  exact ⟨lower, (lt_or_eq_of_le upper).imp id (fun equal => ⟨rfl, equal⟩)⟩

theorem run_upper_endpoint (s : State) (n : ℕ) {x : ℚ}
    (h : s.Realizes x) (atUpper : s.interval.upper = x) :
    (s.run n).interval.upper = x := by
  induction n with
  | zero => exact atUpper
  | succ n ih =>
      have noLeft : ¬ x < (s.run n).interval.midpoint := by
        rw [← ih]
        exact not_lt_of_gt (s.run n).interval.midpoint_lt_upper
      change ((s.run n).interval.half (s.run n).report).upper = x
      rw [(s.run n).report_of_stock (s.run_realizes n h).stock, reportSide, if_neg noLeft]
      exact ih

end State

/-- The deterministic block completes at any finite depth while retaining the
original material point and the exact pair of suffix reads. -/
theorem arbitrary_depth (n : ℕ) {x : ℚ} (lower : -1 ≤ x) (upper : x ≤ 1) :
    let entry := State.initial x
    let reached := entry.run n
    reached.Realizes x ∧ reached.mode = entry.mode ∧ reached.suffixReads = entry.suffixReads ∧
      (entry.mode.coveringLabel, 1) ∈ reached.suffixReads := by
  dsimp only
  have initial := State.initial_realizes lower upper
  have reads := (State.initial x).run_suffix_reads n initial
  exact ⟨(State.initial x).run_realizes n initial, (State.initial x).run_mode n, reads,
    reads.symm ▸ (State.initial x).covering_read initial.balanced⟩

theorem left_mode_control (n : ℕ) {x : ℚ} (lower : -1 ≤ x) (negative : x < 0) :
    ((State.initial x).run n).suffixReads = [(.a, -3), (.b, 1)] := by
  have h := State.initial_realizes lower (by linarith only [negative] : x ≤ 1)
  rw [(State.initial x).run_suffix_reads n h, State.suffixReads, State.initial_mode, h.balanced]
  norm_num [reportSide, negative, Side.suffixScore, Side.coveringLabel]
  decide

theorem right_mode_control (n : ℕ) {x : ℚ} (nonnegative : 0 ≤ x) (upper : x ≤ 1) :
    ((State.initial x).run n).suffixReads = [(.a, 1), (.b, -3)] := by
  have h := State.initial_realizes (by linarith only [nonnegative] : -1 ≤ x) upper
  rw [(State.initial x).run_suffix_reads n h, State.suffixReads, State.initial_mode, h.balanced]
  norm_num [reportSide, not_lt_of_ge nonnegative, Side.suffixScore, Side.coveringLabel]
  decide

/-- The closed top endpoint remains owned at every depth. -/
theorem includes_one (n : ℕ) :
    let interval := ((State.initial 1).run n).interval
    interval.upper = 1 ∧ interval.upperClosed = true ∧ interval.Contains 1 := by
  dsimp only
  have initial := State.initial_realizes (x := 1) (by norm_num) le_rfl
  have entryUpper : (State.initial 1).interval.upper = 1 := by
    norm_num [State.initial, State.domain, Interval.midpoint, spectatorAmount, reportSide,
      Interval.half]
  have upper := (State.initial 1).run_upper_endpoint n initial entryUpper
  have inside := ((State.initial 1).run_realizes n initial).inside
  exact ⟨upper, (Interval.contains_upper_iff _).mp (upper.symm ▸ inside), inside⟩

/-- The first two reports for one half both choose right, including the second report's tie. -/
theorem halfway_split :
    let entry := State.initial (1 / 2)
    entry.mode = .right ∧ entry.report = .right ∧
      (entry.run 1).spectator = .split (5 / 8) (5 / 8) := by
  norm_num [State.initial, State.domain, State.report, State.run, State.advance, reportSide,
    spectatorAmount, Interval.half, Interval.midpoint, Spectator.remesh, Spectator.stock]

/-- info: 'Navier.AdaptiveDeadline.InertReport.State.advance_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms State.advance_midpoint

/-- info: 'Navier.AdaptiveDeadline.InertReport.arbitrary_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arbitrary_depth

/-- info: 'Navier.AdaptiveDeadline.InertReport.left_mode_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms left_mode_control

/-- info: 'Navier.AdaptiveDeadline.InertReport.right_mode_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms right_mode_control

/-- info: 'Navier.AdaptiveDeadline.InertReport.includes_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms includes_one


/-- info: 'Navier.AdaptiveDeadline.InertReport.halfway_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfway_split

end Navier.AdaptiveDeadline.InertReport
