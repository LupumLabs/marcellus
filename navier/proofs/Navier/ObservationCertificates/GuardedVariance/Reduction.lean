import Navier.ObservationCertificates.GuardedVariance.MirroredExecution
import Navier.ObservationCertificates.GuardedVariance.MirrorVariance
import Navier.ObservationCertificates.GuardedVariance.RoutedQuotient
import Mathlib.Computability.RE

/-! A single hidden state and a gap-one observation realize the two signed
validators. A common finite word distinguishes the two four-atom cuts exactly
when the autonomous program halts. -/

namespace Navier.ObservationCertificates.GuardedVariance

open AdaptiveVariance TwoCounter
open scoped BigOperators

variable {n : ℕ} (P : Program n)

/-- The unique arrival reports one. The public row sets the integer weight and
the next controller position using the old zero bit. -/
def simulationTable (letter : Mirror.Letter P) : GuardedTable (Unit × Mirror.Public n) Unit :=
  GuardedTable.observationTable (fun _ _ => 1) id (fun _ => 1)
    (fun c bit => (1, (Mirror.row P letter c bit).2))
    (fun c bit _ => (Mirror.row P letter c bit).1)

theorem simulationTable_stochastic (letter : Mirror.Letter P) :
    (simulationTable P letter).Stochastic :=
  GuardedTable.observationTable_stochastic _ _ _ _ _ (by simp) (by simp)

theorem simulationTable_gain_bounded (letter : Mirror.Letter P) (c : Mirror.Public n) (bit : Bool) :
    (simulationTable P letter).gain ((), c) bit () = -1 ∨
      (simulationTable P letter).gain ((), c) bit () = 0 ∨
      (simulationTable P letter).gain ((), c) bit () = 1 := by
  simpa [simulationTable, GuardedTable.observationTable] using Mirror.row_gain_bounded P letter c bit

theorem simulationWord_expectation (word : List (Mirror.Letter P)) (f : ℤ → ℚ) (x : Mirror.Path n) :
    GuardedTable.wordExpectation (word.map (simulationTable P)) (fun _ b => f b) ((), x.1) x.2 =
      f (Mirror.run P word x).2 := by
  induction word generalizing x with
  | nil => rfl
  | cons letter word ih =>
    have weight : (simulationTable P letter).outcomeWeight ((), x.1) x.2 () = 1 := by
      simpa only [GuardedTable.outcomeWeight, Finset.univ_unique, Finset.sum_singleton] using
        (simulationTable_stochastic P letter).row_sum ((), x.1) (zeroBit x.2)
    simp only [List.map_cons, GuardedTable.wordExpectation_cons, Finset.univ_unique,
      Finset.sum_singleton, weight, one_mul]
    simpa only [GuardedTable.destination, GuardedTable.advancePayoff, simulationTable,
      GuardedTable.observationTable, mul_one, Mirror.step, zeroBit, Mirror.run, List.foldl_cons] using
      ih (Mirror.step P x letter)

private def branchStart (x : Config n) (secondCut : Bool) (branch : MirrorBranch) : Mirror.Path n :=
  Mirror.encode branch.1 branch.2 (secondCut && branch.1) (project branch.1 x)

def simulationCut (x : Config n) (secondCut : Bool) :
    IntegerPaths (Unit × Mirror.Public n) MirrorBranch where
  state branch := ((), (branchStart x secondCut branch).1)
  payoff branch := (branchStart x secondCut branch).2
  weight _ := 1 / 4

theorem simulationCut_normalized (x : Config n) (secondCut : Bool) :
    (∀ a, 0 ≤ (simulationCut x secondCut).weight a) ∧
      (simulationCut x secondCut).expect (fun _ _ => 1) = 1 := by
  constructor
  · intro _
    change (0 : ℚ) ≤ 1 / 4
    decide +kernel
  · change (∑ _ : MirrorBranch, (1 / 4 : ℚ) * 1) = 1
    decide +kernel

def simulationVariance (x : Config n) (secondCut : Bool) (word : List (Mirror.Letter P)) : ℚ :=
  (simulationCut x secondCut).wordCenteredSecond (word.map (simulationTable P))

private theorem simulationVariance_eq (x : Config n) (secondCut : Bool) (word : List (Mirror.Letter P)) :
    simulationVariance P x secondCut word =
      uniformPayoffVariance (fun branch => (Mirror.run P word (branchStart x secondCut branch)).2) := by
  simp only [simulationVariance, IntegerPaths.wordCenteredSecond, uniformPayoffVariance,
    PathSublaw.pathVariance, PathSublaw.squaredDeviation, IntegerPaths.expect, WeightedPaths.expect,
    simulationCut, uniformPayoffLaw, RoutedTable.wordExpectation_nil, simulationWord_expectation]

theorem edge_variances_eq (x : Config n) (w : List (Edge P)) :
    simulationVariance P x false (w.map some) = simulationVariance P x true (w.map some) := by
  rw [simulationVariance_eq, simulationVariance_eq]
  congr 1
  funext branch
  rw [branchStart, branchStart, Mirror.run_edges, Mirror.run_edges]
  rfl

theorem marker_variance (x : Config n) (secondCut : Bool) (w : List (Edge P))
    (suffix : List (Mirror.Letter P)) :
    simulationVariance P x secondCut (w.map some ++ none :: suffix) =
      terminalVariance secondCut (fun side => (runValidator P side w (project side x)).counter)
        (fun side => accepts (runValidator P side w (project side x))) := by
  rw [simulationVariance_eq]
  unfold terminalVariance
  congr 1
  funext branch
  rw [branchStart, Mirror.run_marked, terminalPayoff_eq]
  rfl

/-- Every distinguishing word has a first marker preceded by a jointly valid
trace to halt. Any suffix after that marker has no effect. -/
theorem halts_iff_exists_distinguishing_word (x : Config n) : Halts P x ↔
    ∃ word, simulationVariance P x false word ≠ simulationVariance P x true word := by
  rw [halts_iff_exists_accepted_word]
  constructor
  · rintro ⟨w, accepted⟩
    refine ⟨w.map some ++ [none], ?_⟩
    rw [marker_variance, marker_variance, terminalVariance_ne_iff_accept_both]
    exact ⟨accepted false, accepted true⟩
  · rintro ⟨word, distinguishes⟩
    rcases Mirror.first_marker_cases P word with ⟨w, rfl⟩ | ⟨w, suffix, rfl⟩
    · exact (distinguishes (edge_variances_eq P x w)).elim
    · rw [marker_variance, marker_variance, terminalVariance_ne_iff_accept_both] at distinguishes
      exact ⟨w, fun side => Bool.rec distinguishes.1 distinguishes.2 side⟩

theorem all_word_variances_eq_iff_not_halts (x : Config n) :
    (∀ word, simulationVariance P x false word = simulationVariance P x true word) ↔ ¬ Halts P x := by
  rw [halts_iff_exists_distinguishing_word, not_exists]
  simp only [ne_eq, not_not]

/-- A presented hard family of autonomous programs transfers to universal
variance equivalence for the corresponding singleton-source family. -/
theorem not_computable_all_word_variances_eq {Input : Type*} [Primcodable Input]
    (size : Input → ℕ) (program : (i : Input) → Program (size i))
    (start : (i : Input) → Config (size i))
    (hard : ¬ ComputablePred (fun i => Halts (program i) (start i))) :
    ¬ ComputablePred (fun i => ∀ word,
      simulationVariance (program i) (start i) false word =
        simulationVariance (program i) (start i) true word) := by
  intro computable
  have eqPred : (fun i => ∀ word,
      simulationVariance (program i) (start i) false word =
        simulationVariance (program i) (start i) true word) =
      (fun i => ¬ Halts (program i) (start i)) :=
    funext fun i => propext (all_word_variances_eq_iff_not_halts (program i) (start i))
  rw [eqPred] at computable
  exact hard (by simpa only [not_not] using computable.not)

end Navier.ObservationCertificates.GuardedVariance
