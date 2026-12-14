import Navier.ObservationCertificates.AdaptiveVariance.Moments
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FieldSimp

/-! # Finite continuation semantics

The direct path expectation is the semantic reference that enumerates all routed
outcomes and applies the payoff test at the end. The backward fold materializes the
conditional increment pair at each state of the finite source before the next step.
-/

namespace Navier.ObservationCertificates.AdaptiveVariance

open scoped BigOperators

universe u v

variable {I : Type*} {O : Type v} [Fintype O] {A : Type u}

namespace RoutedTable

/-- Finite weighted summation starting at joint state `i` with accrued payoff `b`. -/
def wordExpectation (word : List (RoutedTable I O)) (f : I → ℚ → ℚ) : I → ℚ → ℚ :=
  word.foldr (fun t next i b => ∑ o, t.probability i o *
    next (t.route i o) (b + t.gain i o)) f

theorem wordExpectation_nil (f : I → ℚ → ℚ) :
    wordExpectation ([] : List (RoutedTable I O)) f = f := rfl

theorem wordExpectation_cons (t : RoutedTable I O) (word : List (RoutedTable I O))
    (f : I → ℚ → ℚ) :
    wordExpectation (t :: word) f = fun i b => ∑ o, t.probability i o *
      wordExpectation word f (t.route i o) (b + t.gain i o) := rfl

theorem wordExpectation_sum {J : Type*} [Fintype J] (word : List (RoutedTable I O))
    (f : J → I → ℚ → ℚ) (i : I) (b : ℚ) :
    ∑ j, wordExpectation word (f j) i b =
      wordExpectation word (fun s a => ∑ j, f j s a) i b := by
  induction word generalizing i b with
  | nil => rfl
  | cons t word ih =>
    simp only [wordExpectation_cons]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih]

section SuffixMoments

variable [Fintype I] [DecidableEq I]

private def suffixRow (pair : I → ℚ × ℚ) : Multiset (I × (ℚ × ℚ)) :=
  (Finset.univ : Finset I).val.map fun i => (i, pair i)

private def suffixAt (row : Multiset (I × (ℚ × ℚ))) (i : I) : ℚ × ℚ :=
  (row.map fun entry => if entry.1 = i then entry.2 else 0).sum

private theorem suffixAt_row (pair : I → ℚ × ℚ) (i : I) : suffixAt (suffixRow pair) i = pair i := by
  unfold suffixAt suffixRow
  rw [Multiset.map_map]
  change (∑ j, if j = i then pair j else 0) = pair i
  simp

private def suffixStep (t : RoutedTable I O) (future : Multiset (I × (ℚ × ℚ))) :
    Multiset (I × (ℚ × ℚ)) :=
  suffixRow fun i => ∑ o,
    let next := suffixAt future (t.route i o)
    let gain := t.gain i o
    let weight := t.probability i o
    (weight * (gain + next.1), weight * (gain ^ 2 + 2 * gain * next.1 + next.2))

/-- Materialized backward rows for the first and second increment moments. -/
def suffixMoments (word : List (RoutedTable I O)) : (I → ℚ) × (I → ℚ) :=
  let stored := word.foldr suffixStep (suffixRow fun _ => 0)
  (fun i => (suffixAt stored i).1, fun i => (suffixAt stored i).2)

theorem suffixMoments_nil : suffixMoments ([] : List (RoutedTable I O)) =
    (fun _ => 0, fun _ => 0) := by
  simp only [suffixMoments, List.foldr_nil, suffixAt_row, Prod.fst_zero, Prod.snd_zero]

theorem suffixMoments_cons (t : RoutedTable I O) (word : List (RoutedTable I O)) :
    suffixMoments (t :: word) =
      let m := (suffixMoments word).1
      let q := (suffixMoments word).2
      (fun i => ∑ o, t.probability i o * (t.gain i o + m (t.route i o)),
        fun i => ∑ o, t.probability i o *
          ((t.gain i o) ^ 2 + 2 * t.gain i o * m (t.route i o) + q (t.route i o))) := by
  simp only [suffixMoments, List.foldr_cons, suffixStep, suffixAt_row, Prod.fst_sum, Prod.snd_sum]

theorem wordExpectation_first (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (i : I) (b : ℚ) :
    wordExpectation word (fun _ a => a) i b = b + (suffixMoments word).1 i := by
  induction word generalizing i b with
  | nil => simp [wordExpectation_nil, suffixMoments_nil]
  | cons t word ih =>
    have ht := valid t (List.mem_cons_self)
    have hw : ∀ s ∈ word, s.Stochastic := fun s hs => valid s (List.mem_cons_of_mem t hs)
    simp only [wordExpectation_cons, suffixMoments_cons, ih hw, add_assoc, mul_add,
      Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ht.row_sum i, one_mul]

theorem wordExpectation_second (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (i : I) (b : ℚ) :
    wordExpectation word (fun _ a => a ^ 2) i b =
      b ^ 2 + 2 * b * (suffixMoments word).1 i + (suffixMoments word).2 i := by
  induction word generalizing i b with
  | nil => simp [wordExpectation_nil, suffixMoments_nil]
  | cons t word ih =>
    have ht := valid t (List.mem_cons_self)
    have hw : ∀ s ∈ word, s.Stochastic := fun s hs => valid s (List.mem_cons_of_mem t hs)
    let m := (suffixMoments word).1
    let q := (suffixMoments word).2
    have expand (o : O) : t.probability i o *
        ((b + t.gain i o) ^ 2 + 2 * (b + t.gain i o) * m (t.route i o) + q (t.route i o)) =
      t.probability i o * b ^ 2 +
        (2 * b) * (t.probability i o * (t.gain i o + m (t.route i o))) +
        t.probability i o *
          ((t.gain i o) ^ 2 + 2 * t.gain i o * m (t.route i o) + q (t.route i o)) := by ring
    dsimp only [m, q] at expand
    simp only [wordExpectation_cons, suffixMoments_cons, ih hw, expand, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ht.row_sum i, one_mul, ← Finset.mul_sum]

end SuffixMoments

/-- A stochastic word maps a pointwise nonnegative terminal test to nonnegative values. -/
theorem wordExpectation_nonneg (word : List (RoutedTable I O)) (valid : ∀ t ∈ word, t.Stochastic)
    (f : I → ℚ → ℚ) (hf : ∀ i b, 0 ≤ f i b) (i : I) (b : ℚ) :
    0 ≤ wordExpectation word f i b := by
  induction word generalizing i b with
  | nil => exact hf i b
  | cons t word ih =>
    exact Finset.sum_nonneg fun o _ => mul_nonneg ((valid t List.mem_cons_self).nonneg i o)
      (ih (fun s hs => valid s (List.mem_cons_of_mem t hs)) _ _)

private theorem wordExpectation_deviation (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (c : ℚ) (i : I) (b : ℚ) :
    wordExpectation word (fun _ a => (a - c) ^ 2) i b =
      wordExpectation word (fun _ a => a ^ 2) i b -
      (2 * c) * wordExpectation word (fun _ a => a) i b + c ^ 2 := by
  induction word generalizing i b with
  | nil => simp only [wordExpectation_nil]; ring
  | cons t word ih =>
    have tail : ∀ s ∈ word, s.Stochastic := fun s hs => valid s (List.mem_cons_of_mem t hs)
    simp only [wordExpectation_cons, ih tail, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, (valid t List.mem_cons_self).row_sum, one_mul, Finset.mul_sum]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

end RoutedTable

namespace MomentRows

variable [Fintype I]

theorem replay_totalMass [DecidableEq I] (z : MomentRows I) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) : (z.replay word).totalMass = z.totalMass := by
  induction word generalizing z with
  | nil => rfl
  | cons t word ih =>
    rw [replay_cons, ih _ (fun s hs => valid s (List.mem_cons_of_mem t hs))]
    exact z.step_totalMass (valid t List.mem_cons_self)

/-- Algebraically mask the rows outside the selected joint states at the original scale. -/
def collect (z : MomentRows I) (keep : I → Bool) : MomentRows I where
  mass i := if keep i then z.mass i else 0
  first i := if keep i then z.first i else 0
  second i := if keep i then z.second i else 0

/-- Divide all three algebraic rows by a positive total mass. -/
def normalizeRows (z : MomentRows I) : Option (MomentRows I) :=
  let mass := z.totalMass
  if 0 < mass then
    some { mass i := z.mass i / mass
           first i := z.first i / mass
           second i := z.second i / mass }
  else none

theorem normalizeRows_totalMass {z collected : MomentRows I} (h : z.normalizeRows = some collected) :
    collected.totalMass = 1 := by
  by_cases hmass : 0 < z.totalMass
  · have hc := Option.some.inj (by simpa only [normalizeRows, if_pos hmass] using h)
    rw [← hc]
    change (∑ i, z.mass i / z.totalMass) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt hmass)
  · simp [normalizeRows, hmass] at h

/-- Normalize the aggregate moments and evaluate the variance polynomial. -/
def normalizedVariancePolynomial (z : MomentRows I) : Option ℚ :=
  let mass := z.totalMass
  if 0 < mass then some (z.totalSecond / mass - (z.mean / mass) ^ 2)
  else none

theorem normalizedVariancePolynomial_eq (z : MomentRows I) (h : 0 < z.totalMass) :
    z.normalizedVariancePolynomial = some (z.totalSecond / z.totalMass - (z.mean / z.totalMass) ^ 2) := by
  simp only [normalizedVariancePolynomial, if_pos h]

theorem normalizedVariancePolynomial_eq_none (z : MomentRows I) (h : z.totalMass ≤ 0) :
    z.normalizedVariancePolynomial = none := by
  simp only [normalizedVariancePolynomial, if_neg (not_lt_of_ge h)]

theorem normalizedVariancePolynomial_eq_normalizeRows (z : MomentRows I) :
    z.normalizedVariancePolynomial = z.normalizeRows.map variancePolynomial := by
  by_cases h : 0 < z.totalMass
  · simp only [normalizedVariancePolynomial_eq z h, normalizeRows, if_pos h, Option.map_some,
      variancePolynomial, totalSecond, mean, div_eq_mul_inv, Finset.sum_mul]
  · simp only [normalizedVariancePolynomial_eq_none z (le_of_not_gt h), normalizeRows, if_neg h,
      Option.map_none]

end MomentRows

namespace WeightedPaths

variable [Fintype A]

/-- Retain the original signed weights on paths whose joint state passes the test. -/
def collect (p : WeightedPaths I A) (keep : I → Bool) : WeightedPaths I A where
  state := p.state
  payoff := p.payoff
  weight a := if keep (p.state a) then p.weight a else 0

theorem moments_collect [DecidableEq I] (p : WeightedPaths I A) (keep : I → Bool) :
    (p.collect keep).moments = p.moments.collect keep := by
  have cell (f : ℚ → ℚ) (j : I) : (p.collect keep).cellMoment f j =
      if keep j then p.cellMoment f j else 0 := by
    cases hkeep : keep j with
    | false =>
      simp only [Bool.false_eq_true, if_false, cellMoment, collect]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h : p.state a = j <;> simp [h, hkeep]
    | true =>
      simp only [if_true, cellMoment, collect]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : p.state a = j <;> simp [h, hkeep]
  ext j <;> simp only [moments, MomentRows.collect, cell]

/-- The unnormalized moment of a terminal payoff test collected at one destination. -/
def wordCellMoment [DecidableEq I] (p : WeightedPaths I A) (word : List (RoutedTable I O))
    (f : ℚ → ℚ) (j : I) : ℚ :=
  p.expect (RoutedTable.wordExpectation word (fun i b => if i = j then f b else 0))

/-- Direct path aggregation of the terminal joint rows. -/
def wordMoments [DecidableEq I] (p : WeightedPaths I A) (word : List (RoutedTable I O)) :
    MomentRows I where
  mass := p.wordCellMoment word fun _ => 1
  first := p.wordCellMoment word id
  second := p.wordCellMoment word fun b => b ^ 2

theorem wordMoments_nil [DecidableEq I] (p : WeightedPaths I A) :
    p.wordMoments ([] : List (RoutedTable I O)) = p.moments := by
  ext j <;> simp only [wordMoments, wordCellMoment, RoutedTable.wordExpectation_nil, expect, moments,
    cellMoment, mul_ite, ite_mul, zero_mul, mul_zero]

theorem wordMoments_cons [DecidableEq I] (p : WeightedPaths I A) (t : RoutedTable I O)
    (word : List (RoutedTable I O)) : p.wordMoments (t :: word) = (p.extend t).wordMoments word := by
  ext j <;> simp only [wordMoments, wordCellMoment, RoutedTable.wordExpectation_cons, expect_extend]

private theorem moments_replay_lifted {A : Type (max u v)} [Fintype A] [Fintype I] [DecidableEq I]
    (p : WeightedPaths I A) (word : List (RoutedTable I O)) :
    p.moments.replay word = p.wordMoments word := by
  induction word generalizing A with
  | nil => exact p.wordMoments_nil.symm
  | cons t word ih =>
    rw [MomentRows.replay_cons, ← moments_extend, wordMoments_cons]
    exact ih (p.extend t)

/-- The complete row replay equals direct path aggregation under the supplied word. -/
theorem moments_replay [Fintype I] [DecidableEq I] (p : WeightedPaths I A)
    (word : List (RoutedTable I O)) : p.moments.replay word = p.wordMoments word := by
  let lifted : WeightedPaths I (ULift.{v} A) :=
    { state a := p.state a.down, payoff a := p.payoff a.down, weight a := p.weight a.down }
  have expect_lifted (f : I → ℚ → ℚ) : lifted.expect f = p.expect f :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
  have wordMoments_lifted (suffix : List (RoutedTable I O)) :
      lifted.wordMoments suffix = p.wordMoments suffix := by
    ext j <;> simp only [wordMoments, wordCellMoment, expect_lifted]
  have moments_lifted : lifted.moments = p.moments := by
    simpa only [wordMoments_nil] using wordMoments_lifted []
  calc
    p.moments.replay word = lifted.moments.replay word :=
      congrArg (fun z => z.replay word) moments_lifted.symm
    _ = lifted.wordMoments word := moments_replay_lifted lifted word
    _ = p.wordMoments word := wordMoments_lifted word

theorem sum_wordCellMoment [Fintype I] [DecidableEq I] (p : WeightedPaths I A)
    (word : List (RoutedTable I O)) (f : ℚ → ℚ) :
    ∑ j, p.wordCellMoment word f j = p.expect (RoutedTable.wordExpectation word (fun _ b => f b)) := by
  simp only [wordCellMoment, expect]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, RoutedTable.wordExpectation_sum, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- Second terminal payoff moment minus squared first terminal payoff moment for signed weights. -/
def wordVariancePolynomial (p : WeightedPaths I A) (word : List (RoutedTable I O)) : ℚ :=
  p.expect (RoutedTable.wordExpectation word (fun _ b => b ^ 2)) -
    (p.expect (RoutedTable.wordExpectation word (fun _ b => b))) ^ 2

/-- The terminal polynomial agrees with direct path sums for any signed weights and tables. -/
theorem replay_variancePolynomial_eq [Fintype I] [DecidableEq I] (p : WeightedPaths I A)
    (word : List (RoutedTable I O)) :
    (p.moments.replay word).variancePolynomial = p.wordVariancePolynomial word := by
  rw [moments_replay]
  simp only [MomentRows.variancePolynomial, MomentRows.totalSecond, MomentRows.mean, wordMoments,
    sum_wordCellMoment, wordVariancePolynomial, id_eq]

/-- For signed weights of positive total mass, normalization divides both directly
integrated payoff moments by the original mass. -/
theorem replay_normalizedVariancePolynomial_eq [Fintype I] [DecidableEq I] (p : WeightedPaths I A)
    (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (positive : 0 < p.moments.totalMass) :
    (p.moments.replay word).normalizedVariancePolynomial = some
      (p.expect (RoutedTable.wordExpectation word (fun _ b => b ^ 2)) / p.moments.totalMass -
        (p.expect (RoutedTable.wordExpectation word (fun _ b => b)) / p.moments.totalMass) ^ 2) := by
  have hm := p.moments.replay_totalMass word valid
  rw [MomentRows.normalizedVariancePolynomial_eq _ (hm.symm ▸ positive), hm, moments_replay]
  simp only [MomentRows.totalSecond, MomentRows.mean, wordMoments, sum_wordCellMoment, id_eq]

variable [Fintype I] [DecidableEq I]

private theorem pathFirst (p : WeightedPaths I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) :
    p.expect (RoutedTable.wordExpectation word (fun _ b => b)) =
      p.moments.mean + ∑ i, p.moments.mass i * (RoutedTable.suffixMoments word).1 i := by
  simp only [RoutedTable.wordExpectation_first word valid, MomentRows.mean, moments, sum_cellMoment,
    sum_cellMoment_mul, expect, id_eq, one_mul, mul_add, Finset.sum_add_distrib]

private theorem pathSecond (p : WeightedPaths I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) :
    p.expect (RoutedTable.wordExpectation word (fun _ b => b ^ 2)) =
      p.moments.totalSecond + 2 * (∑ i, p.moments.first i * (RoutedTable.suffixMoments word).1 i) +
        ∑ i, p.moments.mass i * (RoutedTable.suffixMoments word).2 i := by
  simp only [RoutedTable.wordExpectation_second word valid, MomentRows.totalSecond, moments,
    sum_cellMoment, sum_cellMoment_mul, expect, id_eq, one_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- An algebraic expansion of the signed moment polynomial using the centered first row. -/
theorem wordVariancePolynomial_eq_centered_suffix (p : WeightedPaths I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) :
    let z := p.moments
    let m := (RoutedTable.suffixMoments word).1
    let q := (RoutedTable.suffixMoments word).2
    p.wordVariancePolynomial word = z.variancePolynomial +
      2 * (∑ i, (z.first i - z.mean * z.mass i) * m i) +
      (∑ i, z.mass i * q i) - (∑ i, z.mass i * m i) ^ 2 := by
  dsimp only
  rw [wordVariancePolynomial, pathFirst _ _ valid, pathSecond _ _ valid]
  simp only [MomentRows.variancePolynomial, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end WeightedPaths

namespace PathSublaw

variable [Fintype A]

/-- Retain a joint-state event at its original probability mass. -/
def collect (p : PathSublaw I A) (keep : I → Bool) : PathSublaw I A where
  paths := p.paths.collect keep
  nonneg a := by
    change 0 ≤ if keep (p.paths.state a) then p.paths.weight a else 0
    split
    · exact p.nonneg a
    · exact le_rfl
  mass_le_one := by
    refine (Finset.sum_le_sum (fun a _ => ?_)).trans p.mass_le_one
    change (if keep (p.paths.state a) then p.paths.weight a else 0) ≤ p.paths.weight a
    split
    · exact le_rfl
    · exact p.nonneg a

/-- Integrate the terminal squared deviation from a specified center under a stochastic word. -/
def squaredDeviation (p : PathSublaw I A) (word : List (RoutedTable I O))
    (_valid : ∀ t ∈ word, t.Stochastic) (c : ℚ) : ℚ :=
  p.paths.expect (RoutedTable.wordExpectation word (fun _ b => (b - c) ^ 2))

theorem squaredDeviation_nonneg (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (c : ℚ) : 0 ≤ p.squaredDeviation word valid c :=
  Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a)
    (RoutedTable.wordExpectation_nonneg word valid _ (fun _ b => sq_nonneg (b - c)) _ _)

private theorem squaredDeviation_eq (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (c : ℚ) :
    p.squaredDeviation word valid c =
      p.paths.expect (RoutedTable.wordExpectation word (fun _ b => b ^ 2)) -
      (2 * c) * p.paths.expect (RoutedTable.wordExpectation word (fun _ b => b)) + p.mass * c ^ 2 := by
  simp only [squaredDeviation, WeightedPaths.expect, RoutedTable.wordExpectation_deviation word valid,
    mass, Finset.sum_mul, Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Reference variance of an admitted law as the expected squared deviation
under the stochastic word. `replay_variance_eq_pathVariance` supplies its
value from the materialized moment replay. -/
def pathVariance (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (_normalized : p.mass = 1) : ℚ :=
  p.squaredDeviation word valid (p.paths.expect (RoutedTable.wordExpectation word (fun _ b => b)))

theorem pathVariance_nonneg (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (normalized : p.mass = 1) :
    0 ≤ p.pathVariance word valid normalized := p.squaredDeviation_nonneg word valid _

theorem pathVariance_eq_polynomial (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (normalized : p.mass = 1) :
    p.pathVariance word valid normalized = p.paths.wordVariancePolynomial word := by
  rw [pathVariance, squaredDeviation_eq p word valid, normalized, WeightedPaths.wordVariancePolynomial]
  ring

/-- Conditional variance of a positive-mass sublaw, with an empty result at zero mass.
Both the terminal mean and its squared deviation are normalized by the event mass. -/
def conditionalVariance (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) : Option ℚ :=
  let mass := p.mass
  if 0 < mass then some (p.squaredDeviation word valid
    (p.paths.expect (RoutedTable.wordExpectation word (fun _ b => b)) / mass) / mass)
  else none

theorem conditionalVariance_eq_none (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) :
    p.conditionalVariance word valid = none ↔ p.mass = 0 := by
  by_cases hp : 0 < p.mass
  · simp [conditionalVariance, hp, hp.ne']
  · have zero := le_antisymm (le_of_not_gt hp) p.mass_nonneg
    simp [conditionalVariance, zero]

theorem conditionalVariance_nonneg (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) {v : ℚ} (value : p.conditionalVariance word valid = some v) :
    0 ≤ v := by
  by_cases hp : 0 < p.mass
  · rw [conditionalVariance, if_pos hp, Option.some.injEq] at value
    exact value ▸ div_nonneg (p.squaredDeviation_nonneg word valid _) hp.le
  · simp [conditionalVariance, hp] at value

theorem conditionalVariance_eq_some (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (positive : 0 < p.mass) :
    p.conditionalVariance word valid = some
      (p.paths.expect (RoutedTable.wordExpectation word (fun _ b => b ^ 2)) / p.mass -
       (p.paths.expect (RoutedTable.wordExpectation word (fun _ b => b)) / p.mass) ^ 2) := by
  rw [conditionalVariance, if_pos positive, squaredDeviation_eq p word valid]
  congr 1
  field_simp [positive.ne']
  ring

variable [Fintype I] [DecidableEq I]

theorem replay_variance_eq_pathVariance (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (normalized : p.mass = 1) :
    (p.paths.moments.replay word).totalMass = 1 ∧
      (p.paths.moments.replay word).variancePolynomial = p.pathVariance word valid normalized := by
  rw [pathVariance_eq_polynomial]
  exact ⟨(p.paths.moments.replay_totalMass word valid).trans (p.moments_totalMass.trans normalized),
    p.paths.replay_variancePolynomial_eq word⟩

/-- Replay and event normalization agree with direct path conditioning, including
the zero-mass event. -/
theorem replay_conditionalVariance_eq (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) :
    (p.paths.moments.replay word).normalizedVariancePolynomial = p.conditionalVariance word valid := by
  by_cases hp : 0 < p.mass
  · rw [conditionalVariance_eq_some p word valid hp,
      p.paths.replay_normalizedVariancePolynomial_eq word valid (p.moments_totalMass.symm ▸ hp), p.moments_totalMass]
  · have hzero := le_antisymm (le_of_not_gt hp) p.mass_nonneg
    rw [(conditionalVariance_eq_none p word valid).2 hzero, MomentRows.normalizedVariancePolynomial_eq_none]
    rw [MomentRows.replay_totalMass _ _ valid, p.moments_totalMass, hzero]

/-- Masking joint moment rows and normalizing after replay computes the conditional
variance on the same selected paths, with the empty result for a zero-mass event. -/
theorem collect_replay_conditionalVariance_eq (p : PathSublaw I A) (keep : I → Bool)
    (word : List (RoutedTable I O)) (valid : ∀ t ∈ word, t.Stochastic) :
    ((p.paths.moments.collect keep).replay word).normalizedVariancePolynomial =
      (p.collect keep).conditionalVariance word valid := by
  rw [← WeightedPaths.moments_collect]
  exact (p.collect keep).replay_conditionalVariance_eq word valid

/-- The centered-suffix formula for an admitted normalized path law. -/
theorem pathVariance_eq_centered_suffix (p : PathSublaw I A) (word : List (RoutedTable I O))
    (valid : ∀ t ∈ word, t.Stochastic) (normalized : p.mass = 1) :
    let z := p.paths.moments
    let m := (RoutedTable.suffixMoments word).1
    let q := (RoutedTable.suffixMoments word).2
    p.pathVariance word valid normalized = z.variancePolynomial +
      2 * (∑ i, (z.first i - z.mean * z.mass i) * m i) +
      (∑ i, z.mass i * q i) - (∑ i, z.mass i * m i) ^ 2 := by
  rw [pathVariance_eq_polynomial]
  exact p.paths.wordVariancePolynomial_eq_centered_suffix word valid

end PathSublaw

end Navier.ObservationCertificates.AdaptiveVariance

/-- info: 'Navier.ObservationCertificates.AdaptiveVariance.PathSublaw.replay_variance_eq_pathVariance'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.AdaptiveVariance.PathSublaw.replay_variance_eq_pathVariance

/-- info: 'Navier.ObservationCertificates.AdaptiveVariance.PathSublaw.pathVariance_eq_centered_suffix'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.AdaptiveVariance.PathSublaw.pathVariance_eq_centered_suffix
