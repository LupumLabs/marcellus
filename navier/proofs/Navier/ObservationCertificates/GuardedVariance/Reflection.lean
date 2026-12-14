import Navier.ObservationCertificates.GuardedVariance.RoutedQuotient

/-! An outcome symmetry can certify equal guarded variances even when the
actual payoffs on the two cuts are unbounded. -/

namespace Navier.ObservationCertificates.GuardedVariance

open scoped BigOperators

variable {I O L A : Type*}

theorem zeroBit_neg (b : ℤ) : zeroBit (-b) = zeroBit b := by
  simp [zeroBit]

/-- Reflect the payoff and map the joint state, matching outcomes by an
equivalence in each row. Use a closed source-side domain so only the rows
needed by the reflected cuts enter the proof. -/
structure PayoffReflection (tables : L → GuardedTable I O) where
  admitted : I → Prop
  state : I → I
  outcome : L → I → Bool → O ≃ O
  probability_exact : ∀ l i e o, admitted i →
    (tables l).probability (state i) e (outcome l i e o) = (tables l).probability i e o
  outcome_exact : ∀ l i e o, admitted i → (tables l).probability i e o ≠ 0 →
    admitted ((tables l).route i e o) ∧
      (tables l).route (state i) e (outcome l i e o) = state ((tables l).route i e o) ∧
        (tables l).gain (state i) e (outcome l i e o) = -(tables l).gain i e o

namespace PayoffReflection

variable {tables : L → GuardedTable I O} (r : PayoffReflection tables)

def reflectPaths (p : IntegerPaths I A) : IntegerPaths I A where
  state a := r.state (p.state a)
  payoff a := -p.payoff a
  weight := p.weight

def Admits (p : IntegerPaths I A) : Prop :=
  ∀ a, p.weight a ≠ 0 → r.admitted (p.state a)

variable [Fintype O]

/-- Every fixed word preserves the reflected relation for all terminal tests,
including tests that depend on the full integer payoff. -/
theorem wordExpectation_reflect_eq (word : List L) (f : I → ℤ → ℚ)
    {i : I} {b : ℤ} (hi : r.admitted i) :
    GuardedTable.wordExpectation (word.map tables) f (r.state i) (-b) =
      GuardedTable.wordExpectation (word.map tables) (fun j c => f (r.state j) (-c)) i b := by
  induction word generalizing i b with
  | nil => rfl
  | cons l word ih =>
    simp only [List.map_cons, GuardedTable.wordExpectation_cons]
    symm
    refine Fintype.sum_equiv (r.outcome l i (zeroBit b)) _ _ (fun o => ?_)
    simp only [GuardedTable.outcomeWeight, zeroBit_neg, r.probability_exact l i (zeroBit b) o hi]
    by_cases hw : (tables l).probability i (zeroBit b) o = 0
    · simp only [hw, zero_mul]
    · obtain ⟨hj, hr, hg⟩ := r.outcome_exact l i (zeroBit b) o hi hw
      simp only [GuardedTable.destination, GuardedTable.advancePayoff, zeroBit_neg, hr, hg]
      rw [← neg_add, ih hj]

variable [Fintype A]

theorem expect_word_reflect_eq (p : IntegerPaths I A) (hp : r.Admits p)
    (word : List L) (f : I → ℤ → ℚ) :
    (r.reflectPaths p).expect (GuardedTable.wordExpectation (word.map tables) f) =
      p.expect (GuardedTable.wordExpectation (word.map tables) (fun i b => f (r.state i) (-b))) := by
  simp only [IntegerPaths.expect, reflectPaths]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p.weight a = 0
  · simp only [h, zero_mul]
  · rw [r.wordExpectation_reflect_eq word f (hp a h)]

private theorem wordExpectation_neg (word : List (GuardedTable I O)) (f : I → ℤ → ℚ) :
    GuardedTable.wordExpectation word (fun i b => -f i b) =
      fun i b => -GuardedTable.wordExpectation word f i b := by
  induction word with
  | nil => rfl
  | cons t word ih =>
    simp only [GuardedTable.wordExpectation_cons, ih, mul_neg, Finset.sum_neg_distrib]

theorem firstMoment_reflect_eq (p : IntegerPaths I A) (hp : r.Admits p) (word : List L) :
    (r.reflectPaths p).expect
        (GuardedTable.wordExpectation (word.map tables) (fun _ b => (b : ℚ))) =
      -p.expect (GuardedTable.wordExpectation (word.map tables) (fun _ b => (b : ℚ))) := by
  rw [r.expect_word_reflect_eq p hp word]
  simp only [Int.cast_neg, wordExpectation_neg, IntegerPaths.expect, mul_neg, Finset.sum_neg_distrib]

/-- The reflected terminal cut has the same squared deviation about the
reflected center. -/
theorem squaredDeviation_reflect_eq (p : IntegerPaths I A) (hp : r.Admits p) (word : List L)
    (center : ℚ) :
    (r.reflectPaths p).expect
        (GuardedTable.wordExpectation (word.map tables) (fun _ b => ((b : ℚ) - (-center)) ^ 2)) =
      p.expect (GuardedTable.wordExpectation (word.map tables) (fun _ b => ((b : ℚ) - center) ^ 2)) := by
  rw [r.expect_word_reflect_eq p hp word]
  congr 2
  funext _ b
  rw [Int.cast_neg]
  ring

/-- For normalized cuts and a stochastic word, these centered second moments
are the terminal variances. Reflection proves their equality for every word
using the original, potentially unbounded payoff. -/
theorem centeredSecond_reflect_eq (p : IntegerPaths I A) (hp : r.Admits p) (word : List L) :
    (r.reflectPaths p).wordCenteredSecond (word.map tables) =
      p.wordCenteredSecond (word.map tables) := by
  unfold IntegerPaths.wordCenteredSecond
  rw [r.firstMoment_reflect_eq p hp word]
  exact r.squaredDeviation_reflect_eq p hp word _

end PayoffReflection

section FairSignControl

open AdaptiveVariance

private def fairSign (positive : Bool) : ℤ := if positive then 1 else -1

private def fairWeight (letter : Option Bool) (isZero : Bool) : ℤ :=
  match letter with
  | none => 0
  | some always => if always || isZero then 1 else 0

private def fairKernel (_ _ : Bool) : ℚ := 1 / 2

private theorem fairUnitGap (i j : Bool) : transitionPower fairKernel 1 i j = 1 / 2 := by
  cases i <;> cases j <;> decide +kernel

private def fairTables (letter : Option Bool) : GuardedTable (Bool × Unit) Bool :=
  GuardedTable.observationTable fairKernel id fairSign
    (fun _ e => (1, fairWeight letter e)) (fun _ _ _ => ())

private def flipSign : Bool ≃ Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private def fairReflection : PayoffReflection fairTables where
  admitted _ := True
  state i := (!i.1, ())
  outcome _ _ _ := flipSign
  probability_exact _ i _ o _ := (fairUnitGap (!i.1) (!o)).trans (fairUnitGap i.1 o).symm
  outcome_exact l _ e o _ _ := by
    refine ⟨trivial, rfl, ?_⟩
    change fairWeight l e * fairSign (!o) = -(fairWeight l e * fairSign o)
    cases o <;> simp [fairSign]

private def fairCut : IntegerPaths (Bool × Unit) Bool where
  state a := (a, ())
  payoff _ := 1
  weight _ := 1 / 2

/-- The cuts at payoffs one and minus one have equal terminal variance for all
words of accumulation, zero probing and zero payment on the fair-sign source. -/
theorem fairSign_reflection_control (word : List (Option Bool)) :
    (∀ l, (fairTables l).Stochastic) ∧ (∀ a, 0 ≤ fairCut.weight a) ∧
      (∑ a, fairCut.weight a) = 1 ∧
      (fairReflection.reflectPaths fairCut).wordCenteredSecond (word.map fairTables) =
        fairCut.wordCenteredSecond (word.map fairTables) := by
  have half_nonneg : (0 : ℚ) ≤ 1 / 2 := by decide +kernel
  refine ⟨?_, fun _ => half_nonneg, by decide +kernel, ?_⟩
  · intro l
    exact GuardedTable.observationTable_stochastic _ _ _ _ _ (fun _ _ => half_nonneg)
      (fun s => by cases s <;> decide +kernel)
  · exact fairReflection.centeredSecond_reflect_eq fairCut (fun _ _ => trivial) word

/-- Accumulation, old-zero probing, and another accumulation give variance
five halves on both normalized reflected cuts. -/
theorem fairSign_probe_control :
    let word := [some true, some false, some true].map fairTables
    fairCut.wordCenteredSecond word = 5 / 2 ∧
      (fairReflection.reflectPaths fairCut).wordCenteredSecond word = 5 / 2 := by
  decide +kernel

end FairSignControl

end Navier.ObservationCertificates.GuardedVariance
