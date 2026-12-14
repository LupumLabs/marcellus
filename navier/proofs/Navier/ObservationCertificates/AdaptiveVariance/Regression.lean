import Navier.ObservationCertificates.AdaptiveVariance.Observation
import Navier.ObservationCertificates.AdaptiveVariance.Suffix

/-! # Exact same-source controls for adaptive variance

The fair sign source permits repeated observations at one physical date. Signed payment
then tests the incoming first row in the cross term. A free observation can also update
memory and change later weights, producing variance from the different branch means.
-/

namespace Navier.ObservationCertificates.AdaptiveVariance.Regression

open scoped BigOperators

abbrev JointState := Bool × Bool

private def fair (_ : Bool) : ℚ := 1 / 2

private def sign (b : Bool) : ℚ := if b then 1 else -1

private def absorbingKernel (old arrival : Bool) : ℚ :=
  if old then 1 / 2 else if arrival then 0 else 1

private def positiveGapTable : RoutedTable JointState Bool :=
  observationTable absorbingKernel sign id (fun c => if c then (30, 2) else (2, -3))
    (fun c b => c || b)

theorem positive_gap_table_stochastic : positiveGapTable.Stochastic := by
  apply observationTable_stochastic
  · intro s r
    cases s <;> cases r <;> decide +kernel
  · intro s
    cases s <;> decide +kernel

/-- A positive gap uses the incoming controller state to choose its power and
signed weight. The long branch still computes an exact dyadic probability. -/
theorem positive_gap_table :
    positiveGapTable.probability (true, false) true = 1 / 4 ∧
    positiveGapTable.probability (true, false) false = 3 / 4 ∧
    positiveGapTable.probability (true, true) true = 1 / 1073741824 ∧
    positiveGapTable.route (true, false) true = (true, true) ∧
    positiveGapTable.gain (true, false) true = -3 := by
  decide +kernel

private def freshSignTable : RoutedTable Bool Bool where
  probability _ := fair
  route _ := id
  gain _ := sign

private def zeroPayoffCut : MomentRows Bool where
  mass b := if b then 0 else 1
  first _ := 0
  second _ := 0

private def denseWord : List (RoutedTable Bool Bool) := List.replicate 64 freshSignTable

/-- Every source sends mass to both states. Each terminal first moment records its
last signed gain and the second row splits the total second moment evenly. -/
theorem dense_word_replay :
    let z := zeroPayoffCut.replay denseWord
    z.mass false = 1 / 2 ∧ z.mass true = 1 / 2 ∧
      z.first false = -1 / 2 ∧ z.first true = 1 / 2 ∧
      z.second false = 32 ∧ z.second true = 32 ∧ z.variancePolynomial = 64 := by
  decide +kernel

/-- Conditioning on the final positive sign leaves the first 63 signs as
variance. The event has mass one half and conditional mean one. -/
theorem dense_word_conditional_variance :
    let z := zeroPayoffCut.replay denseWord
    let selected := z.collect id
    selected.totalMass = 1 / 2 ∧
      selected.normalizeRows.map (fun row => (row.mean, row.totalSecond)) = some (1, 64) ∧
      selected.normalizedVariancePolynomial = some 63 ∧
      (z.collect (fun _ => false)).normalizedVariancePolynomial = none := by
  decide +kernel

/-- The same dense word has zero mean and a unit second moment per fresh draw. -/
theorem dense_word_suffix :
    let future := RoutedTable.suffixMoments denseWord
    future.1 false = 0 ∧ future.1 true = 0 ∧ future.2 false = 64 ∧ future.2 true = 64 := by
  decide +kernel

/-- The common source has independent fair signs and each table uses gap zero. -/
def repeatedDateTable (weight : Bool → ℚ) : RoutedTable JointState Bool :=
  observationTable (fun _ => fair) sign id (fun c => (0, weight c)) (fun _ b => b)

theorem repeatedDateTable_stochastic (weight : Bool → ℚ) :
    (repeatedDateTable weight).Stochastic :=
  observationTable_stochastic _ _ _ _ _ (fun _ _ => by
    change (0 : ℚ) ≤ 1 / 2
    decide +kernel) (fun _ => by
    change (∑ b : Bool, (1 / 2 : ℚ)) = 1
    decide +kernel)

/-- The free initial observation stores the sign in public memory. -/
def signedStart : PathSublaw JointState Bool :=
  initialPathSublaw fair sign id id 0 (fun _ => (by decide +kernel : (0 : ℚ) ≤ 1 / 2)) (by decide +kernel)

theorem signedStart_normalized : signedStart.mass = 1 := by decide +kernel

inductive Command
  | free
  | positive
  | negative
  | memorySign

/-- The four allowed whole tables use weights zero, one, minus one, and the public sign. -/
def commandTable : Command → RoutedTable JointState Bool
  | .free => repeatedDateTable fun _ => 0
  | .positive => repeatedDateTable fun _ => 1
  | .negative => repeatedDateTable fun _ => -1
  | .memorySign => repeatedDateTable sign

theorem commandTable_stochastic (command : Command) : (commandTable command).Stochastic := by
  cases command <;> apply repeatedDateTable_stochastic

/-- Joint moment rows after one command on the fair initial path law. -/
def signedPrefix (command : Command) : MomentRows JointState :=
  signedStart.paths.moments.replay [commandTable command]

private def commandVariance (word : List Command) : ℚ :=
  signedStart.pathVariance (word.map commandTable) (by
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    exact commandTable_stochastic a) signedStart_normalized

/-- The two signed payment prefixes give the same variance on the fair probability
law. A shared positive payment cancels the negative prefix and doubles the positive one. -/
theorem signed_prefixes_distinguished :
    commandVariance [.positive] = 1 ∧ commandVariance [.negative] = 1 ∧
      commandVariance [.positive, .positive] = 4 ∧ commandVariance [.negative, .positive] = 0 := by
  decide +kernel

private def unrecordedStart : PathSublaw JointState Bool :=
  initialPathSublaw fair sign id (fun _ => false) 0 (fun _ => (by decide +kernel : (0 : ℚ) ≤ 1 / 2)) (by decide +kernel)

private def payRecordedPositive := repeatedDateTable fun c => if c then 1 else 0

private def afterFreePaths := unrecordedStart.extend (commandTable .free) (commandTable_stochastic _)

private def afterFreeObservation := afterFreePaths.paths.moments

private def paidPaths := afterFreePaths.extend payRecordedPositive (repeatedDateTable_stochastic _)

private def paidMixture := paidPaths.paths.moments

/-- The zero-paid observation routes the positive atom to public state `true`. -/
theorem free_observation_routes :
    afterFreeObservation.mass (true, true) = 1 / 2 ∧
      afterFreeObservation.mass (true, false) = 0 ∧
      afterFreeObservation.mean = 0 ∧ afterFreeObservation.totalSecond = 0 := by
  decide +kernel

/-- Each branch has zero conditional variance. Retaining their different means gives
the full mixture variance of one quarter. The paid table alone yields zero variance. -/
theorem free_observation_changes_mixture :
    let positive := paidPaths.collect Prod.snd
    let negative := paidPaths.collect (fun i => !i.2)
    let emptyWord : List (RoutedTable JointState Bool) := []
    positive.mass = 1 / 2 ∧ negative.mass = 1 / 2 ∧
      positive.paths.moments.normalizeRows.map MomentRows.mean = some 1 ∧
      negative.paths.moments.normalizeRows.map MomentRows.mean = some 0 ∧
      positive.conditionalVariance emptyWord (by simp [emptyWord]) = some 0 ∧
      negative.conditionalVariance emptyWord (by simp [emptyWord]) = some 0 ∧
      paidMixture.totalMass = 1 ∧ paidMixture.mean = 1 / 2 ∧
      paidPaths.pathVariance emptyWord (by simp [emptyWord]) (by decide +kernel) = 1 / 4 ∧
      unrecordedStart.pathVariance [payRecordedPositive] (by
        intro t ht
        obtain rfl := List.mem_singleton.mp ht
        exact repeatedDateTable_stochastic _) (by decide +kernel) = 0 := by
  decide +kernel

private def negativeWeights : WeightedPaths Unit Bool where
  state _ := ()
  payoff a := if a then 1 else 0
  weight a := if a then -1 else 2

/-- Unit total mass alone permits a signed two-atom polynomial value of −2.
These exact weights cannot be the paths of an admitted sublaw. -/
theorem signed_weights_fail_admission :
    negativeWeights.moments.totalMass = 1 ∧ negativeWeights.moments.variancePolynomial = -2 ∧
      negativeWeights.moments.normalizedVariancePolynomial = some (-2) ∧
      ¬ ∃ p : PathSublaw Unit Bool, p.paths = negativeWeights := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨p, hp⟩
  have h := p.nonneg true
  rw [hp] at h
  exact (by decide +kernel : ¬ (0 : ℚ) ≤ -1) h

end Navier.ObservationCertificates.AdaptiveVariance.Regression
