import Navier.ObservationCertificates.GuardedVariance.Horizon
import Navier.ObservationCertificates.GuardedVariance.RoutedQuotient

/-! Finite-horizon replay of the integer zero guard, with a different slot
type before and after each table. The rows retain the actual payoff moments
on both tails. -/

namespace Navier.ObservationCertificates.GuardedVariance.HorizonReplay

open AdaptiveVariance
open scoped BigOperators

universe u v
variable {I : Type*} {O : Type v} {A : Type u}

abbrev Layer (I : Type*) (h M : ℕ) := I × Horizon.Slot h M

private abbrev Adjacent (I : Type*) (h M : ℕ) := Layer I (h + 1) M ⊕ Layer I h M

/-- Number of states used by the ordinary square routed update for one
rectangular layer step. Each source/destination pair scans its finite outcomes. -/
theorem card_step_states (I : Type*) [Fintype I] (h M : ℕ) :
    Fintype.card (Layer I (h + 1) M ⊕ Layer I h M) =
      Fintype.card I * (2 * ((h + 1) * M) + 3) + Fintype.card I * (2 * (h * M) + 3) := by
  rw [Fintype.card_sum, Horizon.card_state_slots, Horizon.card_state_slots]

private theorem slot_guard (h M : ℕ) (b : ℤ) :
    Horizon.zeroBit h M (Horizon.classify h M b) = zeroBit b :=
  Horizon.zeroBit_correct (Horizon.represents_classify h M b)

/-- The coupled route and class update on a live true-payoff branch. -/
theorem destination_exact (h M : ℕ) (t : GuardedTable I O) (i : I) (b : ℤ) (o : O)
    (bound : |t.gain i (zeroBit b) o| ≤ (M : ℤ)) :
    let c := Horizon.classify (h + 1) M b
    let e := Horizon.zeroBit (h + 1) M c
    (t.route i e o, Horizon.advance h M (t.gain i e o) c) =
      (t.destination i b o, Horizon.classify h M (t.advancePayoff i b o)) := by
  dsimp only
  rw [slot_guard, GuardedTable.destination, GuardedTable.advancePayoff, Horizon.classify_add _ _ bound]

/-- Right-tagged states receive the next layer. They start with zero moments. -/
private def layerTable (h M : ℕ) (t : GuardedTable I O) : RoutedTable (Adjacent I h M) O where
  probability s o := match s with
    | .inl (i, c) => t.probability i (Horizon.zeroBit (h + 1) M c) o
    | .inr (i, c) => t.probability i (Horizon.zeroBit h M c) o
  route s o := match s with
    | .inl (i, c) =>
      let e := Horizon.zeroBit (h + 1) M c
      .inr (t.route i e o, Horizon.advance h M (t.gain i e o) c)
    | .inr j => .inr j
  gain s o := match s with
    | .inl (i, c) => (t.gain i (Horizon.zeroBit (h + 1) M c) o : ℚ)
    | .inr _ => 0

private def injectRows (h M : ℕ) (z : MomentRows (Layer I (h + 1) M)) :
    MomentRows (Adjacent I h M) where
  mass := Sum.elim z.mass fun _ => 0
  first := Sum.elim z.first fun _ => 0
  second := Sum.elim z.second fun _ => 0

private def takeRows (h M : ℕ) (z : MomentRows (Adjacent I h M)) : MomentRows (Layer I h M) where
  mass j := z.mass (.inr j)
  first j := z.first (.inr j)
  second j := z.second (.inr j)

/-- Apply the ordinary materialized rational replay to the disjoint union of
two adjacent layers, then read the destination rows. -/
def step [Fintype I] [DecidableEq I] [Fintype O] (h M : ℕ) (t : GuardedTable I O)
    (z : MomentRows (Layer I (h + 1) M)) : MomentRows (Layer I h M) :=
  takeRows h M ((injectRows h M z).replay [layerTable h M t])

/-- Group physical paths by state and slot while retaining their original integer payoffs. -/
def projectPaths (h M : ℕ) (p : IntegerPaths I A) : WeightedPaths (Layer I h M) A where
  state a := (p.state a, Horizon.classify h M (p.payoff a))
  payoff a := (p.payoff a : ℚ)
  weight := p.weight

private def oldPaths (h M : ℕ) (p : IntegerPaths I A) : WeightedPaths (Adjacent I h M) A where
  state a := .inl ((projectPaths (h + 1) M p).state a)
  payoff a := (p.payoff a : ℚ)
  weight := p.weight

/-- Only a nonzero source weight and a nonzero outcome use the gain bound. -/
def BoundedStep (M : ℕ) (p : IntegerPaths I A) (t : GuardedTable I O) : Prop :=
  ∀ a, p.weight a ≠ 0 → ∀ o, t.outcomeWeight (p.state a) (p.payoff a) o ≠ 0 →
    |t.gain (p.state a) (zeroBit (p.payoff a)) o| ≤ (M : ℤ)

section Steps

variable [Fintype A] [DecidableEq I]

private theorem old_moments (h M : ℕ) (p : IntegerPaths I A) :
    (oldPaths h M p).moments = injectRows h M (projectPaths (h + 1) M p).moments := by
  ext j <;> cases j <;> simp [WeightedPaths.moments, WeightedPaths.cellMoment, oldPaths,
    injectRows, projectPaths]

variable [Fintype O]

private theorem layer_cellMoment (h M : ℕ) (p : IntegerPaths I A) (t : GuardedTable I O)
    (bound : BoundedStep M p t) (f : ℚ → ℚ) (j : Layer I h M) :
    ((oldPaths h M p).extend (layerTable h M t)).cellMoment f (.inr j) =
      (projectPaths h M (p.extend t)).cellMoment f j := by
  apply Finset.sum_congr rfl
  rintro ⟨a, o⟩ _
  simp only [WeightedPaths.extend, oldPaths, layerTable, projectPaths, IntegerPaths.extend,
    GuardedTable.destination, GuardedTable.advancePayoff, GuardedTable.outcomeWeight, slot_guard,
    Int.cast_add, Sum.inr.injEq]
  by_cases hw : p.weight a = 0
  · simp [hw]
  by_cases ho : t.outcomeWeight (p.state a) (p.payoff a) o = 0
  · change t.probability _ _ _ = 0 at ho
    simp [ho]
  rw [Horizon.classify_add _ _ (bound a hw o ho)]

variable [Fintype I]

/-- One changing-layer update agrees, cell by cell, with extending every
integer path through its true guarded row. The identity allows signed weights. -/
theorem step_projectPaths (h M : ℕ) (p : IntegerPaths I A) (t : GuardedTable I O)
    (bound : BoundedStep M p t) :
    step h M t (projectPaths (h + 1) M p).moments = (projectPaths h M (p.extend t)).moments := by
  unfold step
  rw [← old_moments, MomentRows.replay_cons, MomentRows.replay_nil, ← WeightedPaths.moments_extend]
  ext j
  · exact layer_cellMoment h M p t bound (fun _ => 1) j
  · exact layer_cellMoment h M p t bound id j
  · exact layer_cellMoment h M p t bound (fun b => b ^ 2) j

private def push (M : ℕ) (s : (k : ℕ) × MomentRows (Layer I k M)) (t : GuardedTable I O) :
    (k : ℕ) × MomentRows (Layer I k M) :=
  match s with
  | ⟨0, z⟩ => ⟨0, z⟩
  | ⟨k + 1, z⟩ => ⟨k, step k M t z⟩

private theorem remaining (h M : ℕ) (word : List (GuardedTable I O))
    (z : MomentRows (Layer I (h + word.length) M)) :
    (word.foldl (push M) ⟨h + word.length, z⟩).1 = h := by
  induction word with
  | nil => rfl
  | cons t rest ih => exact ih (step (h + rest.length) M t z)

/-- A left fold materializes the next row triples and decrements the layer
counter once per table. Its final counter is exactly `h`. -/
def replay (h M : ℕ) (word : List (GuardedTable I O)) :
    MomentRows (Layer I (h + word.length) M) → MomentRows (Layer I h M) := fun z =>
  (remaining h M word z) ▸ (word.foldl (push M) ⟨h + word.length, z⟩).2

theorem replay_nil (h M : ℕ) (z : MomentRows (Layer I h M)) :
    replay h M ([] : List (GuardedTable I O)) z = z := rfl

theorem replay_cons (h M : ℕ) (t : GuardedTable I O) (word : List (GuardedTable I O))
    (z : MomentRows (Layer I (h + (t :: word).length) M)) :
    replay h M (t :: word) z = replay h M word (step (h + word.length) M t z) := rfl

end Steps

/-- The complete gain contract along nonzero physical outcomes starting at
the specified state and actual accrued payoff. -/
def BoundedFrom (M : ℕ) (word : List (GuardedTable I O)) : I → ℤ → Prop :=
  word.foldr (fun t future i b => ∀ o, t.outcomeWeight i b o ≠ 0 →
    |t.gain i (zeroBit b) o| ≤ (M : ℤ) ∧ future (t.destination i b o) (t.advancePayoff i b o))
    (fun _ _ => True)

/-- Only the support of the original cut seeds the finite-horizon gain test. -/
def BoundedWord (M : ℕ) (p : IntegerPaths I A) (word : List (GuardedTable I O)) : Prop :=
  ∀ a, p.weight a ≠ 0 → BoundedFrom M word (p.state a) (p.payoff a)

/-- Uniform table bounds on nonzero outcomes certify every cut. -/
theorem boundedWord_of_tables (M : ℕ) (p : IntegerPaths I A) (word : List (GuardedTable I O))
    (bound : ∀ t ∈ word, ∀ i e o, t.probability i e o ≠ 0 → |t.gain i e o| ≤ (M : ℤ)) :
    BoundedWord M p word := by
  suffices all : ∀ i b, BoundedFrom M word i b from fun a _ => all (p.state a) (p.payoff a)
  induction word with
  | nil => exact fun _ _ => True.intro
  | cons t rest ih =>
    intro i b o ho
    exact ⟨bound t List.mem_cons_self i (zeroBit b) o ho,
      ih (fun k hk => bound k (List.mem_cons_of_mem _ hk)) _ _⟩

private theorem boundedWord_cons {M : ℕ} {t : GuardedTable I O} {rest : List (GuardedTable I O)}
    {p : IntegerPaths I A} (bound : BoundedWord M p (t :: rest)) :
    BoundedStep M p t ∧ BoundedWord M (p.extend t) rest := by
  constructor
  · intro a ha o ho
    exact (bound a ha o ho).1
  · rintro ⟨a, o⟩ h
    have hm : p.weight a * t.outcomeWeight (p.state a) (p.payoff a) o ≠ 0 := h
    obtain ⟨ha, ho⟩ := mul_ne_zero_iff.mp hm
    exact (bound a ha o ho).2

variable [Fintype A] [DecidableEq I] [Fintype O]

/-- Direct integer path history expectation at the terminal state and slot. -/
def wordCellMoment (h M : ℕ) (p : IntegerPaths I A) (word : List (GuardedTable I O))
    (f : ℚ → ℚ) (j : Layer I h M) : ℚ :=
  p.expect (GuardedTable.wordExpectation word fun i b =>
    if (i, Horizon.classify h M b) = j then f b else 0)

def wordMoments (h M : ℕ) (p : IntegerPaths I A) (word : List (GuardedTable I O)) :
    MomentRows (Layer I h M) where
  mass := wordCellMoment h M p word fun _ => 1
  first := wordCellMoment h M p word id
  second := wordCellMoment h M p word fun b => b ^ 2

theorem wordMoments_nil (h M : ℕ) (p : IntegerPaths I A) :
    wordMoments h M p ([] : List (GuardedTable I O)) = (projectPaths h M p).moments := by
  ext j <;> simp only [wordMoments, wordCellMoment, GuardedTable.wordExpectation_nil,
    IntegerPaths.expect, WeightedPaths.moments, WeightedPaths.cellMoment, projectPaths,
    mul_ite, ite_mul, zero_mul, mul_zero]

theorem wordMoments_cons (h M : ℕ) (p : IntegerPaths I A) (t : GuardedTable I O)
    (word : List (GuardedTable I O)) :
    wordMoments h M p (t :: word) = wordMoments h M (p.extend t) word := by
  ext j <;> simp only [wordMoments, wordCellMoment, GuardedTable.wordExpectation_cons,
    IntegerPaths.expect_extend]

variable [Fintype I]

private theorem replay_moments_aux {P : Type (max u v)} [Fintype P] (h M : ℕ)
    (word : List (GuardedTable I O)) (p : IntegerPaths I P) (bound : BoundedWord M p word) :
    replay h M word (projectPaths (h + word.length) M p).moments = wordMoments h M p word := by
  induction word generalizing P with
  | nil => exact (wordMoments_nil h M p).symm
  | cons t rest ih =>
    obtain ⟨head, tail⟩ := boundedWord_cons bound
    rw [replay_cons, wordMoments_cons]
    exact (congrArg (replay h M rest) (step_projectPaths _ _ p t head)).trans (ih (p.extend t) tail)

/-- Exact terminal mass, first and second moments in every state and final
slot, for any finite word. Setting `h = 0` uses precisely the remaining word
length to choose each intermediate layer. -/
theorem replay_moments_eq (h M : ℕ) (p : IntegerPaths I A) (word : List (GuardedTable I O))
    (bound : BoundedWord M p word) :
    replay h M word (projectPaths (h + word.length) M p).moments = wordMoments h M p word := by
  cases word with
  | nil => exact (wordMoments_nil h M p).symm
  | cons t rest =>
    obtain ⟨head, tail⟩ := boundedWord_cons bound
    rw [replay_cons, wordMoments_cons]
    exact (congrArg (replay h M rest) (step_projectPaths _ _ p t head)).trans
      (replay_moments_aux h M rest (p.extend t) tail)

private def varianceStatement (h M : ℕ) (p : IntegerPaths I A) (word : List (GuardedTable I O)) : Prop :=
  (∀ a, 0 ≤ p.weight a) → (∑ a, p.weight a) = 1 →
    (wordMoments h M p word).totalMass = 1 ∧
      (wordMoments h M p word).variancePolynomial = p.wordCenteredSecond word

private theorem variance_nil (h M : ℕ) (p : IntegerPaths I A) :
    varianceStatement h M p ([] : List (GuardedTable I O)) := by
  intro nonneg normalized
  rw [wordMoments_nil]
  let law : PathSublaw (Layer I h M) A := ⟨projectPaths h M p, nonneg, normalized.le⟩
  have exactVariance := law.replay_variance_eq_pathVariance
    ([] : List (RoutedTable (Layer I h M) O)) (by simp) normalized
  exact exactVariance

private theorem variance_cons (h M : ℕ) (p : IntegerPaths I A) (t : GuardedTable I O)
    (word : List (GuardedTable I O)) (valid : t.Stochastic)
    (tail : varianceStatement h M (p.extend t) word) : varianceStatement h M p (t :: word) := by
  intro nonneg normalized
  have nonneg' (a : A × O) : 0 ≤ (p.extend t).weight a :=
    mul_nonneg (nonneg a.1) (valid.nonneg _ _ _)
  have normalized' : ∑ a, (p.extend t).weight a = 1 := by
    simpa only [IntegerPaths.extend, GuardedTable.outcomeWeight, Fintype.sum_prod_type,
      ← Finset.mul_sum, valid.row_sum, mul_one] using normalized
  simpa only [wordMoments_cons, IntegerPaths.wordCenteredSecond, GuardedTable.wordExpectation_cons,
    IntegerPaths.expect_extend] using tail nonneg' normalized'

private theorem variance_aux {P : Type (max u v)} [Fintype P] (h M : ℕ) (p : IntegerPaths I P)
    (word : List (GuardedTable I O)) (valid : ∀ t ∈ word, t.Stochastic) :
    varianceStatement h M p word := by
  induction word generalizing P with
  | nil => exact variance_nil h M p
  | cons t rest ih =>
    exact variance_cons h M p t rest (valid t List.mem_cons_self)
      (ih (p.extend t) fun s hs => valid s (List.mem_cons_of_mem _ hs))

/-- For a normalized nonnegative cut and a stochastic word, layer replay
preserves unit mass and returns the true integer-payoff variance. -/
theorem replay_variance_eq (h M : ℕ) (p : IntegerPaths I A) (word : List (GuardedTable I O))
    (bound : BoundedWord M p word) (nonneg : ∀ a, 0 ≤ p.weight a)
    (normalized : ∑ a, p.weight a = 1) (valid : ∀ t ∈ word, t.Stochastic) :
    let result := replay h M word (projectPaths (h + word.length) M p).moments
    result.totalMass = 1 ∧ result.variancePolynomial = p.wordCenteredSecond word := by
  dsimp only
  rw [replay_moments_eq h M p word bound]
  cases word with
  | nil => exact variance_nil h M p nonneg normalized
  | cons t rest =>
    exact variance_cons h M p t rest (valid t List.mem_cons_self)
      (variance_aux h M (p.extend t) rest fun s hs => valid s (List.mem_cons_of_mem _ hs))
      nonneg normalized

namespace Control

/-- Pay one at zero and subtract one elsewhere. -/
def table : GuardedTable Unit Unit where
  probability _ _ _ := 1
  route _ _ _ := ()
  gain _ e _ := if e then 1 else -1

def cut : IntegerPaths Unit Bool where
  state _ := ()
  payoff a := if a then 4 else 1
  weight _ := 1 / 2

/-- The first atom goes from one to zero to one. The other goes from four to
three to two and stays in the positive tail throughout. Both finish in the
same tail with distinct payoffs and variance one quarter. -/
theorem zero_crossing_tail :
    let initial := (projectPaths 2 1 cut).moments
    let middle := step 1 1 table initial
    let result := replay 0 1 [table, table] initial
    middle.mass ((), Horizon.classify 1 1 0) = 1 / 2 ∧
    middle.first ((), .inl true) = 3 / 2 ∧
    result.mass ((), .inl true) = 1 ∧ result.first ((), .inl true) = 3 / 2 ∧
    result.second ((), .inl true) = 5 / 2 ∧ result.variancePolynomial = 1 / 4 := by
  have bound : BoundedWord 1 cut [table, table] := by
    apply boundedWord_of_tables
    intro t ht i e o _
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ht
    subst t
    cases e <;> decide +revert
  dsimp only
  rw [step_projectPaths 1 1 cut table (boundedWord_cons bound).1]
  have final : replay 0 1 [table, table] (projectPaths 2 1 cut).moments =
      wordMoments 0 1 cut [table, table] := replay_moments_eq 0 1 cut _ bound
  rw [final]
  decide +kernel

end Control

end Navier.ObservationCertificates.GuardedVariance.HorizonReplay
