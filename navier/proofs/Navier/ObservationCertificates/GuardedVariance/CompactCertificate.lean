import Navier.ObservationCertificates.AdaptiveVariance.CompactLift
import Navier.ObservationCertificates.GuardedVariance.RoutedQuotient

/-! A compact certificate checks all-word equality of the actual terminal
integer-payoff variances of admitted normalized cuts. -/

namespace Navier.ObservationCertificates.GuardedVariance.GuardQuotient

open AdaptiveVariance
open scoped BigOperators

variable {I O L Q A B : Type*}
  [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] [Fintype O]
  [Fintype A] [Fintype B]
  {tables : L → GuardedTable I O} (q : GuardQuotient Q tables)

/-- Equality on the certificate words is equivalent to equality on every
word of the declared stochastic table library. -/
theorem variance_agrees_iff_compactCertificate (pivot : I × Q) {n : ℕ}
    (valid : ∀ l, (tables l).Stochastic)
    (cert : WordCertificate (fun l => compactAdvance pivot (q.liftTable l)) (compactOutput pivot) n)
    (x : IntegerPaths I A) (y : IntegerPaths I B) (hx : q.Admits x) (hy : q.Admits y)
    (xNonneg : ∀ a, 0 ≤ x.weight a) (yNonneg : ∀ b, 0 ≤ y.weight b)
    (xNormalized : ∑ a, x.weight a = 1) (yNormalized : ∑ b, y.weight b = 1) :
    (∀ word : List L, x.wordCenteredSecond (word.map tables) = y.wordCenteredSecond (word.map tables)) ↔
      ∀ i, x.wordCenteredSecond ((cert.words i).map tables) =
        y.wordCenteredSecond ((cert.words i).map tables) := by
  have liftValid := fun l => q.liftTable_stochastic l (valid l)
  have xword (word : List L) :=
    (q.replay_variance_eq x hx word xNonneg xNormalized (fun l _ => valid l)).2
  have yword (word : List L) :=
    (q.replay_variance_eq y hy word yNonneg yNormalized (fun l _ => valid l)).2
  simpa only [xword, yword] using variancePolynomial_agrees_iff_compactCertificate pivot liftValid cert
    (q.projectPaths x).moments (q.projectPaths y).moments
    ((q.projectPaths x).moments_totalMass.trans xNormalized)
    ((q.projectPaths y).moments_totalMass.trans yNormalized)

/-- A distinguishing word exists below the dimension of the compact word-test
span whenever the admitted cuts differ on some word. -/
theorem exists_shorter_than_finrank_of_variance_ne (pivot : I × Q)
    (valid : ∀ l, (tables l).Stochastic)
    (x : IntegerPaths I A) (y : IntegerPaths I B) (hx : q.Admits x) (hy : q.Admits y)
    (xNonneg : ∀ a, 0 ≤ x.weight a) (yNonneg : ∀ b, 0 ≤ y.weight b)
    (xNormalized : ∑ a, x.weight a = 1) (yNormalized : ∑ b, y.weight b = 1)
    (hne : ∃ word : List L, x.wordCenteredSecond (word.map tables) ≠ y.wordCenteredSecond (word.map tables)) :
    ∃ word : List L, word.length < Module.finrank ℚ
        (wordSpan (fun l => compactAdvance pivot (q.liftTable l)) (compactOutput pivot)) ∧
      x.wordCenteredSecond (word.map tables) ≠ y.wordCenteredSecond (word.map tables) := by
  let advance := fun l => compactAdvance pivot (q.liftTable l)
  let terminal := compactOutput pivot
  have liftValid (l : L) : (q.liftTable l).Stochastic := q.liftTable_stochastic l (valid l)
  have xword (word : List L) :
      wordTest advance terminal word ((q.projectPaths x).moments.compactLift pivot) =
        x.wordCenteredSecond (word.map tables) :=
    (wordTest_compactLift pivot liftValid word
      (q.projectPaths x).moments ((q.projectPaths x).moments_totalMass.trans xNormalized)).trans
      (q.replay_variance_eq x hx word xNonneg xNormalized (fun l _ => valid l)).2
  have yword (word : List L) :
      wordTest advance terminal word ((q.projectPaths y).moments.compactLift pivot) =
        y.wordCenteredSecond (word.map tables) :=
    (wordTest_compactLift pivot liftValid word
      (q.projectPaths y).moments ((q.projectPaths y).moments_totalMass.trans yNormalized)).trans
      (q.replay_variance_eq y hy word yNonneg yNormalized (fun l _ => valid l)).2
  simpa only [xword, yword] using exists_shorter_than_finrank_of_distinguishable advance terminal
    ((q.projectPaths x).moments.compactLift pivot) ((q.projectPaths y).moments.compactLift pivot)
    (by simpa only [xword, yword] using hne)

end Navier.ObservationCertificates.GuardedVariance.GuardQuotient
