import Navier.ObservationCertificates.AdaptiveVariance.Observation
import Navier.ObservationCertificates.AdaptiveVariance.Suffix

/-! An exact quotient of the integer zero guard supplies finite controller rows.
Every path still earns and carries its actual integer payoff. The quotient is
used for the guard and for indexing the joint rows of the moment replay. -/

namespace Navier.ObservationCertificates.GuardedVariance

open AdaptiveVariance
open scoped BigOperators

variable {I O L Q A : Type*}

/-- The guard reads the accrued payoff before the table's next outcome. -/
def zeroBit (b : ℤ) : Bool := decide (b = 0)

/-- A whole table in routed form. Each row is determined by the old joint state
and the old zero bit before an outcome is drawn. -/
structure GuardedTable (I O : Type*) where
  probability : I → Bool → O → ℚ
  route : I → Bool → O → I
  gain : I → Bool → O → ℤ

namespace GuardedTable

def outcomeWeight (t : GuardedTable I O) (i : I) (b : ℤ) (o : O) : ℚ :=
  t.probability i (zeroBit b) o

def destination (t : GuardedTable I O) (i : I) (b : ℤ) (o : O) : I :=
  t.route i (zeroBit b) o

def advancePayoff (t : GuardedTable I O) (i : I) (b : ℤ) (o : O) : ℤ :=
  b + t.gain i (zeroBit b) o

structure Stochastic [Fintype O] (t : GuardedTable I O) : Prop where
  nonneg : ∀ i e o, 0 ≤ t.probability i e o
  row_sum : ∀ i e, ∑ o, t.probability i e o = 1

section Observation

variable {S C Y : Type*} [Fintype S] [DecidableEq S]

/-- Choose the gap and weight from the old public state and guard. Draw the
hidden arrival at that gap, then pay its integer readout and route by its
visible symbol. -/
def observationTable (kernel : S → S → ℚ) (symbol : S → Y) (readout : Y → ℤ)
    (action : C → Bool → ℕ × ℤ) (route : C → Bool → Y → C) : GuardedTable (S × C) S where
  probability i e s := transitionPower kernel (action i.2 e).1 i.1 s
  route i e s := (s, route i.2 e (symbol s))
  gain i e s := (action i.2 e).2 * readout (symbol s)

theorem observationTable_stochastic (kernel : S → S → ℚ) (symbol : S → Y) (readout : Y → ℤ)
    (action : C → Bool → ℕ × ℤ) (route : C → Bool → Y → C)
    (nonneg : ∀ s r, 0 ≤ kernel s r) (row_sum : ∀ s, ∑ r, kernel s r = 1) :
    (observationTable kernel symbol readout action route).Stochastic where
  nonneg i e s := transitionPower_nonneg nonneg (action i.2 e).1 i.1 s
  row_sum i e := transitionPower_row_sum row_sum (action i.2 e).1 i.1

end Observation

variable [Fintype O]

/-- Direct expectation over the outcome histories of a fixed word. The payoff
addition and the guard evaluations take place in the integer path semantics. -/
def wordExpectation (word : List (GuardedTable I O)) (f : I → ℤ → ℚ) : I → ℤ → ℚ :=
  word.foldr (fun t suffix i b =>
    ∑ o, t.outcomeWeight i b o * suffix (t.destination i b o) (t.advancePayoff i b o)) f

theorem wordExpectation_nil (f : I → ℤ → ℚ) :
    wordExpectation ([] : List (GuardedTable I O)) f = f := rfl

theorem wordExpectation_cons (t : GuardedTable I O) (word : List (GuardedTable I O))
    (f : I → ℤ → ℚ) :
    wordExpectation (t :: word) f = fun i b =>
      ∑ o, t.outcomeWeight i b o *
        wordExpectation word f (t.destination i b o) (t.advancePayoff i b o) := rfl

end GuardedTable

/-- A finite index type can record each path, including paths at the same state
whose integer payoffs differ. Weights may be signed for the moment identities. -/
structure IntegerPaths (I A : Type*) where
  state : A → I
  payoff : A → ℤ
  weight : A → ℚ

namespace IntegerPaths

/-- Extend every path by one outcome from the old guard row. A gain of zero
still allows the outcome to change the state. -/
def extend (p : IntegerPaths I A) (t : GuardedTable I O) : IntegerPaths I (A × O) where
  state a := t.destination (p.state a.1) (p.payoff a.1) a.2
  payoff a := t.advancePayoff (p.state a.1) (p.payoff a.1) a.2
  weight a := p.weight a.1 * t.outcomeWeight (p.state a.1) (p.payoff a.1) a.2

variable [Fintype A]

def expect (p : IntegerPaths I A) (f : I → ℤ → ℚ) : ℚ :=
  ∑ a, p.weight a * f (p.state a) (p.payoff a)

theorem expect_extend [Fintype O] (p : IntegerPaths I A) (t : GuardedTable I O)
    (f : I → ℤ → ℚ) :
    (p.extend t).expect f = p.expect (fun i b =>
      ∑ o, t.outcomeWeight i b o * f (t.destination i b o) (t.advancePayoff i b o)) := by
  simp only [expect, Fintype.sum_prod_type, extend, Finset.mul_sum, mul_assoc]

/-- The terminal squared deviation about the raw first moment. On a
normalized cut and a stochastic word it is the terminal variance. -/
def wordCenteredSecond [Fintype O] (p : IntegerPaths I A) (word : List (GuardedTable I O)) : ℚ :=
  let mean := p.expect (GuardedTable.wordExpectation word (fun _ b => (b : ℚ)))
  p.expect (GuardedTable.wordExpectation word (fun _ b => ((b : ℚ) - mean) ^ 2))

end IntegerPaths

/-- Verify the zero bit and closure outcome by outcome on an admitted domain,
for every table in the declared alphabet. A zero-weight outcome contributes
zero to each path integral. Its destination need not lie in that domain. -/
structure GuardQuotient (Q : Type*) (tables : L → GuardedTable I O) where
  admitted : I → ℤ → Prop
  classOf : I → ℤ → Q
  guard : I → Q → Bool
  nextClass : L → I → Q → O → Q
  guard_exact : ∀ i b, admitted i b → guard i (classOf i b) = zeroBit b
  outcome_exact : ∀ l i b o, admitted i b → (tables l).outcomeWeight i b o ≠ 0 →
    admitted ((tables l).destination i b o) ((tables l).advancePayoff i b o) ∧
      nextClass l i (classOf i b) o =
        classOf ((tables l).destination i b o) ((tables l).advancePayoff i b o)

namespace GuardQuotient

variable {tables : L → GuardedTable I O} (q : GuardQuotient Q tables)

def project (i : I) (b : ℤ) : I × Q := (i, q.classOf i b)

/-- Ordinary routed rows on the finite joint state and payoff class. A reward
is the original integer gain cast to rational, even in a tail class. -/
def liftTable (l : L) : RoutedTable (I × Q) O where
  probability i o := (tables l).probability i.1 (q.guard i.1 i.2) o
  route i o := ((tables l).route i.1 (q.guard i.1 i.2) o, q.nextClass l i.1 i.2 o)
  gain i o := (tables l).gain i.1 (q.guard i.1 i.2) o

theorem liftTable_stochastic [Fintype O] (l : L) (ht : (tables l).Stochastic) :
    (q.liftTable l).Stochastic :=
  ⟨fun i o => ht.nonneg i.1 (q.guard i.1 i.2) o, fun i => ht.row_sum i.1 (q.guard i.1 i.2)⟩

theorem liftTable_probability (l : L) {i : I} {b : ℤ} (h : q.admitted i b) (o : O) :
    (q.liftTable l).probability (q.project i b) o = (tables l).outcomeWeight i b o := by
  simp only [liftTable, project, GuardedTable.outcomeWeight, q.guard_exact i b h]

theorem liftTable_route (l : L) {i : I} {b : ℤ} {o : O} (h : q.admitted i b)
    (hw : (tables l).outcomeWeight i b o ≠ 0) :
    (q.liftTable l).route (q.project i b) o =
      q.project ((tables l).destination i b o) ((tables l).advancePayoff i b o) := by
  simp only [liftTable, project, GuardedTable.destination, q.guard_exact i b h,
    (q.outcome_exact l i b o h hw).2]

theorem liftTable_payoff (l : L) {i : I} {b : ℤ} (h : q.admitted i b) (o : O) :
    (b : ℚ) + (q.liftTable l).gain (q.project i b) o = ((tables l).advancePayoff i b o : ℚ) := by
  simp only [liftTable, project, GuardedTable.advancePayoff, q.guard_exact i b h, Int.cast_add]

/-- Read the guard class and retain the true payoff in the moment coordinates. -/
def projectPaths (p : IntegerPaths I A) : WeightedPaths (I × Q) A where
  state a := q.project (p.state a) (p.payoff a)
  payoff a := p.payoff a
  weight := p.weight

/-- A supplied weighted cut must initialize every atom of nonzero weight in its
true admitted class. -/
def Admits (p : IntegerPaths I A) : Prop :=
  ∀ a, p.weight a ≠ 0 → q.admitted (p.state a) (p.payoff a)

theorem admits_extend (p : IntegerPaths I A) (hp : q.Admits p) (l : L) :
    q.Admits (p.extend (tables l)) := by
  intro a ha
  change p.weight a.1 * (tables l).outcomeWeight (p.state a.1) (p.payoff a.1) a.2 ≠ 0 at ha
  obtain ⟨hpw, how⟩ := mul_ne_zero_iff.mp ha
  exact (q.outcome_exact l _ _ _ (hp _ hpw) how).1

variable [Fintype O]

/-- For every admitted initial configuration, guarded integer paths and lifted
rational paths agree on all terminal tests of class and actual payoff. The
same word is used on every path. -/
theorem wordExpectation_eq (word : List L) (f : (I × Q) → ℚ → ℚ)
    {i : I} {b : ℤ} (h : q.admitted i b) :
    GuardedTable.wordExpectation (word.map tables)
        (fun j c => f (q.project j c) (c : ℚ)) i b =
      RoutedTable.wordExpectation (word.map q.liftTable) f (q.project i b) (b : ℚ) := by
  induction word generalizing i b with
  | nil => rfl
  | cons l word ih =>
    simp only [List.map_cons, GuardedTable.wordExpectation_cons, RoutedTable.wordExpectation_cons]
    apply Finset.sum_congr rfl
    intro o _
    rw [q.liftTable_probability l h o]
    by_cases hw : (tables l).outcomeWeight i b o = 0
    · simp only [hw, zero_mul]
    · rw [q.liftTable_route l h hw, q.liftTable_payoff l h o,
        ih (q.outcome_exact l i b o h hw).1]

variable [Fintype A]

theorem expect_word_eq (p : IntegerPaths I A) (hp : q.Admits p)
    (word : List L) (f : (I × Q) → ℚ → ℚ) :
    (q.projectPaths p).expect (RoutedTable.wordExpectation (word.map q.liftTable) f) =
      p.expect (GuardedTable.wordExpectation (word.map tables) (fun i b => f (q.project i b) b)) := by
  simp only [WeightedPaths.expect, IntegerPaths.expect, projectPaths]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p.weight a = 0
  · simp only [h, zero_mul]
  · rw [q.wordExpectation_eq word f (hp a h)]

variable [DecidableEq I] [DecidableEq Q]

/-- Measure an actual integer-payoff test at a terminal quotient cell, keeping
the original path weights. -/
def wordCellMoment (p : IntegerPaths I A) (word : List L) (f : ℚ → ℚ) (j : I × Q) : ℚ :=
  p.expect (GuardedTable.wordExpectation (word.map tables)
    (fun i b => if q.project i b = j then f b else 0))

/-- Direct guarded path aggregation of terminal mass, first, and second rows. -/
def wordMoments (p : IntegerPaths I A) (word : List L) : MomentRows (I × Q) where
  mass := q.wordCellMoment p word fun _ => 1
  first := q.wordCellMoment p word id
  second := q.wordCellMoment p word fun b => b ^ 2

theorem wordMoments_nil (p : IntegerPaths I A) :
    q.wordMoments p [] = (q.projectPaths p).moments := by
  ext j <;> simp only [wordMoments, wordCellMoment, List.map_nil, GuardedTable.wordExpectation_nil,
    IntegerPaths.expect, WeightedPaths.moments, WeightedPaths.cellMoment, projectPaths,
    mul_ite, ite_mul, zero_mul, mul_zero]

theorem wordMoments_cons (p : IntegerPaths I A) (l : L) (word : List L) :
    q.wordMoments p (l :: word) = q.wordMoments (p.extend (tables l)) word := by
  ext j <;> simp only [wordMoments, wordCellMoment, List.map_cons,
    GuardedTable.wordExpectation_cons, IntegerPaths.expect_extend]

variable [Fintype I] [Fintype Q]

/-- Exact guarded replay using the ordinary materialized moment rows. This
identity is at the original mass scale. -/
theorem replay_moments_eq (p : IntegerPaths I A) (hp : q.Admits p) (word : List L) :
    (q.projectPaths p).moments.replay (word.map q.liftTable) = q.wordMoments p word := by
  rw [WeightedPaths.moments_replay]
  ext j <;> simp only [WeightedPaths.wordMoments, WeightedPaths.wordCellMoment,
    wordMoments, wordCellMoment, q.expect_word_eq p hp word]

/-- Appending a guarded outcome projects to one simultaneous moment update. -/
theorem moments_extend (p : IntegerPaths I A) (hp : q.Admits p) (l : L) :
    (q.projectPaths (p.extend (tables l))).moments =
      (q.projectPaths p).moments.step (q.liftTable l) := by
  simpa only [List.map_cons, List.map_nil, MomentRows.replay_cons, MomentRows.replay_nil,
    wordMoments_cons, wordMoments_nil] using (q.replay_moments_eq p hp [l]).symm

/-- On a normalized nonnegative cut and a stochastic word, the true guarded
variance is the expected squared deviation of the integer payoff. The
materialized replay preserves total mass and computes this variance. -/
theorem replay_variance_eq (p : IntegerPaths I A) (hp : q.Admits p) (word : List L)
    (nonneg : ∀ a, 0 ≤ p.weight a) (normalized : ∑ a, p.weight a = 1)
    (valid : ∀ l ∈ word, (tables l).Stochastic) :
    let result := (q.projectPaths p).moments.replay (word.map q.liftTable)
    result.totalMass = 1 ∧ result.variancePolynomial = p.wordCenteredSecond (word.map tables) := by
  let law : PathSublaw (I × Q) A := ⟨q.projectPaths p, nonneg, normalized.le⟩
  have liftValid : ∀ t ∈ word.map q.liftTable, t.Stochastic := by
    intro t ht
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    exact q.liftTable_stochastic l (valid l hl)
  have exactVariance := law.replay_variance_eq_pathVariance _ liftValid normalized
  simpa only [PathSublaw.pathVariance, PathSublaw.squaredDeviation, IntegerPaths.wordCenteredSecond,
    law, q.expect_word_eq p hp word] using exactVariance

end GuardQuotient

section Control

private def positiveTailTables (_ : Unit) : GuardedTable (Unit × Unit) Unit :=
  GuardedTable.observationTable (fun _ _ => 1) id (fun _ => 1)
    (fun _ isZero => (1, if isZero then 2 else 1)) (fun _ _ _ => ())

private def positiveTailQuotient : GuardQuotient Bool positiveTailTables where
  admitted _ b := 0 ≤ b
  classOf _ b := zeroBit b
  guard _ e := e
  nextClass _ _ _ _ := false
  guard_exact _ _ _ := rfl
  outcome_exact l i b o hb _ := by
    have hpos : 0 < (positiveTailTables l).advancePayoff i b o := by
      change 0 < b + (if zeroBit b then (2 : ℤ) else 1) * 1
      cases zeroBit b <;> simp only [Bool.false_eq_true, if_false, if_true, mul_one] <;> omega
    exact ⟨hpos.le, by simp [zeroBit, ne_of_gt hpos]⟩

private def positiveTailCut : IntegerPaths (Unit × Unit) Bool where
  state _ := ((), ())
  payoff a := if a then 6 else 0
  weight _ := 1 / 2

/-- The old zero bit selects gain two for the zero atom on its first step.
Replay puts payoffs five and ten in the same positive tail after four trials.
The joint row retains both their mean and their variance. -/
theorem positiveTail_replay_control :
    positiveTailQuotient.Admits positiveTailCut ∧
      let rows := (positiveTailQuotient.projectPaths positiveTailCut).moments.replay
        ((List.replicate 4 ()).map positiveTailQuotient.liftTable)
      rows.mass (((), ()), false) = 1 ∧
        rows.first (((), ()), false) = 15 / 2 ∧
        rows.second (((), ()), false) = 125 / 2 ∧
        rows.variancePolynomial = 25 / 4 := by
  constructor
  · intro a _
    change 0 ≤ positiveTailCut.payoff a
    cases a <;> decide +kernel
  · decide +kernel

end Control

end Navier.ObservationCertificates.GuardedVariance
