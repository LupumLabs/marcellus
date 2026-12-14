import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! # Joint moments of finite routed observations

Paths at a decision cut carry a joint hidden and public state and an accrued payoff.
The raw moment identities allow signed rational weights. A path sublaw checks
nonnegative weights and total mass at most one. Stochastic tables extend these sublaws.
-/

namespace Navier.ObservationCertificates.AdaptiveVariance

open scoped BigOperators

variable {I O A : Type*}

/-- Each outcome contributes a weight, destination and gain. Stochasticity makes
the weights probabilities. Multiple outcomes may have the same destination.
The accrued payoff is absent from all three inputs. -/
structure RoutedTable (I O : Type*) where
  probability : I → O → ℚ
  route : I → O → I
  gain : I → O → ℚ

namespace RoutedTable

/-- The validity conditions of a whole stochastic table. -/
structure Stochastic [Fintype O] (t : RoutedTable I O) : Prop where
  nonneg : ∀ i o, 0 ≤ t.probability i o
  row_sum : ∀ i, ∑ o, t.probability i o = 1

variable [Fintype O] [DecidableEq I]

/-- The part of an outcome's weight assigned to the specified destination. -/
def routedWeight (t : RoutedTable I O) (i j : I) (o : O) : ℚ :=
  if t.route i o = j then t.probability i o else 0

def transition (t : RoutedTable I O) (i j : I) : ℚ :=
  ∑ o, t.routedWeight i j o

def firstReward (t : RoutedTable I O) (i j : I) : ℚ :=
  ∑ o, t.routedWeight i j o * t.gain i o

def secondReward (t : RoutedTable I O) (i j : I) : ℚ :=
  ∑ o, t.routedWeight i j o * (t.gain i o) ^ 2

theorem transition_row_sum [Fintype I] {t : RoutedTable I O} (ht : t.Stochastic) (i : I) :
    ∑ j, t.transition i j = 1 := by
  unfold transition
  rw [Finset.sum_comm]
  simpa only [routedWeight, Finset.sum_ite_eq, Finset.mem_univ, if_true] using ht.row_sum i

private theorem routed_first (t : RoutedTable I O) (i j : I) (b : ℚ) :
    ∑ o, t.routedWeight i j o * (b + t.gain i o) = b * t.transition i j + t.firstReward i j := by
  simp only [transition, firstReward, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => by ring

private theorem routed_second (t : RoutedTable I O) (i j : I) (b : ℚ) :
    ∑ o, t.routedWeight i j o * (b + t.gain i o) ^ 2 =
      b ^ 2 * t.transition i j + b * (2 * t.firstReward i j) + t.secondReward i j := by
  simp only [transition, firstReward, secondReward, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => by ring

end RoutedTable

/-- Finite histories with arbitrary signed rational weights. Distinct histories can reach
the same state with different accrued payoffs. -/
structure WeightedPaths (I A : Type*) where
  state : A → I
  payoff : A → ℚ
  weight : A → ℚ

namespace WeightedPaths

/-- Append an outcome to each accrued path using the weight and gain at its old joint state. -/
def extend (p : WeightedPaths I A) (t : RoutedTable I O) : WeightedPaths I (A × O) where
  state a := t.route (p.state a.1) a.2
  payoff a := p.payoff a.1 + t.gain (p.state a.1) a.2
  weight a := p.weight a.1 * t.probability (p.state a.1) a.2

theorem extend_weight_nonneg [Fintype O] {p : WeightedPaths I A} {t : RoutedTable I O}
    (hp : ∀ a, 0 ≤ p.weight a) (ht : t.Stochastic) (a : A × O) : 0 ≤ (p.extend t).weight a :=
  mul_nonneg (hp a.1) (ht.nonneg _ _)

variable [Fintype A]

/-- Finite integration at the original mass scale. -/
def expect (p : WeightedPaths I A) (f : I → ℚ → ℚ) : ℚ :=
  ∑ a, p.weight a * f (p.state a) (p.payoff a)

theorem expect_extend [Fintype O] (p : WeightedPaths I A) (t : RoutedTable I O)
    (f : I → ℚ → ℚ) :
    (p.extend t).expect f = p.expect (fun i b =>
      ∑ o, t.probability i o * f (t.route i o) (b + t.gain i o)) := by
  simp only [expect, Fintype.sum_prod_type, extend, Finset.mul_sum, mul_assoc]

variable [DecidableEq I]

/-- Collect a payoff test on paths ending in one joint state. -/
def cellMoment (p : WeightedPaths I A) (f : ℚ → ℚ) (i : I) : ℚ :=
  ∑ a, (if p.state a = i then p.weight a else 0) * f (p.payoff a)

theorem sum_cellMoment_mul [Fintype I] (p : WeightedPaths I A) (f : ℚ → ℚ) (g : I → ℚ) :
    ∑ i, p.cellMoment f i * g i = p.expect (fun i b => f b * g i) := by
  simp only [cellMoment, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, expect]

theorem sum_cellMoment [Fintype I] (p : WeightedPaths I A) (f : ℚ → ℚ) :
    ∑ i, p.cellMoment f i = p.expect (fun _ b => f b) := by
  simpa only [mul_one] using p.sum_cellMoment_mul f (fun _ => 1)

private theorem cellMoment_extend [Fintype O] (p : WeightedPaths I A) (t : RoutedTable I O)
    (f : ℚ → ℚ) (j : I) :
    (p.extend t).cellMoment f j = p.expect (fun i b =>
      ∑ o, t.routedWeight i j o * f (b + t.gain i o)) := by
  simp only [cellMoment, expect, Fintype.sum_prod_type, extend, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : t.route (p.state a) o = j <;> simp [RoutedTable.routedWeight, h, mul_assoc]

end WeightedPaths

/-- Algebraic rows for mass, first payoff moment and second payoff moment. A realization
as a path sublaw supplies their probabilistic interpretation. -/
@[ext]
structure MomentRows (I : Type*) where
  mass : I → ℚ
  first : I → ℚ
  second : I → ℚ

namespace MomentRows

variable [Fintype I]

def totalMass (z : MomentRows I) : ℚ := ∑ i, z.mass i

/-- Total first moment. For a normalized path law this equals its mean. -/
def mean (z : MomentRows I) : ℚ := ∑ i, z.first i

def totalSecond (z : MomentRows I) : ℚ := ∑ i, z.second i

/-- The algebraic second moment minus the square of the first moment. Arbitrary
signed or unrealized rows can yield a negative value. -/
def variancePolynomial (z : MomentRows I) : ℚ := z.totalSecond - z.mean ^ 2

private abbrev MomentsAt := ℚ × ℚ × ℚ
private abbrev CachedRows (I : Type*) := Multiset (I × MomentsAt)

private def cacheRows (rows : I → MomentsAt) : CachedRows I :=
  (Finset.univ : Finset I).val.map fun i => (i, rows i)

private def pack (z : MomentRows I) : CachedRows I :=
  cacheRows fun i => (z.mass i, z.first i, z.second i)

private theorem sum_map_cacheRows {R : Type*} [AddCommMonoid R]
    (rows : I → MomentsAt) (f : I × MomentsAt → R) :
    ((cacheRows rows).map f).sum = ∑ i, f (i, rows i) := by
  unfold cacheRows
  rw [Multiset.map_map]
  rfl

variable [Fintype O] [DecidableEq I]

/-- Apply a whole table simultaneously to the three old rows. -/
def step (z : MomentRows I) (t : RoutedTable I O) : MomentRows I where
  mass j := ∑ i, z.mass i * t.transition i j
  first j := ∑ i, (z.first i * t.transition i j + z.mass i * t.firstReward i j)
  second j := ∑ i, (z.second i * t.transition i j + z.first i * (2 * t.firstReward i j) +
    z.mass i * t.secondReward i j)

private def cachedEntry (z : CachedRows I) (j : I) : MomentsAt :=
  (z.map fun row => if row.1 = j then row.2 else 0).sum

private def unpack (z : CachedRows I) : MomentRows I where
  mass j := (cachedEntry z j).1
  first j := (cachedEntry z j).2.1
  second j := (cachedEntry z j).2.2

private theorem unpack_pack (z : MomentRows I) : unpack (pack z) = z := by
  have entry (j : I) : cachedEntry (pack z) j = (z.mass j, z.first j, z.second j) := by
    rw [cachedEntry, pack, sum_map_cacheRows]
    simp
  ext j <;> simp only [unpack, entry]

private def contribution (t : RoutedTable I O) (j : I) (row : I × MomentsAt) : MomentsAt :=
  let (i, mass, first, second) := row
  let p := t.transition i j
  let r := t.firstReward i j
  let u := t.secondReward i j
  (mass * p, first * p + mass * r, second * p + first * (2 * r) + mass * u)

private def cachedStep (z : CachedRows I) (t : RoutedTable I O) : CachedRows I :=
  cacheRows fun j => (z.map (contribution t j)).sum

private theorem cachedStep_pack (z : MomentRows I) (t : RoutedTable I O) :
    cachedStep (pack z) t = pack (z.step t) := by
  unfold cachedStep pack
  apply congrArg cacheRows
  funext j
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Multiset.fst_sum, Multiset.map_map, sum_map_cacheRows]
    rfl
  · rw [Multiset.snd_sum, Multiset.fst_sum, Multiset.map_map, Multiset.map_map, sum_map_cacheRows]
    rfl
  · rw [Multiset.snd_sum, Multiset.snd_sum, Multiset.map_map, Multiset.map_map, sum_map_cacheRows]
    rfl

private theorem foldl_cachedStep_pack (z : MomentRows I) (word : List (RoutedTable I O)) :
    word.foldl cachedStep (pack z) = pack (word.foldl step z) := by
  induction word generalizing z with
  | nil => rfl
  | cons t word ih =>
    simp only [List.foldl_cons, cachedStep_pack]
    exact ih (z.step t)

/-- Replay a word using one materialized triple per joint state. Each step scans the
old triples once per destination, with one transition and reward triple per pair. -/
def replay (z : MomentRows I) (word : List (RoutedTable I O)) : MomentRows I :=
  match word with
  | [] => z
  | t :: remaining => unpack ((t :: remaining).foldl cachedStep (pack z))

private theorem replay_eq_foldl (z : MomentRows I) (word : List (RoutedTable I O)) :
    z.replay word = word.foldl step z := by
  cases word with
  | nil => rfl
  | cons t remaining =>
    change unpack ((t :: remaining).foldl cachedStep (pack z)) = _
    rw [foldl_cachedStep_pack, unpack_pack]

theorem replay_nil (z : MomentRows I) : z.replay ([] : List (RoutedTable I O)) = z := rfl

theorem replay_cons (z : MomentRows I) (t : RoutedTable I O) (word : List (RoutedTable I O)) :
    z.replay (t :: word) = (z.step t).replay word := by
  simp only [replay_eq_foldl, List.foldl_cons]

theorem step_totalMass (z : MomentRows I) {t : RoutedTable I O} (ht : t.Stochastic) :
    (z.step t).totalMass = z.totalMass := by
  simp only [totalMass, step]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, t.transition_row_sum ht, mul_one]

end MomentRows

namespace WeightedPaths

variable [Fintype A] [DecidableEq I]

def moments (p : WeightedPaths I A) : MomentRows I where
  mass := p.cellMoment fun _ => 1
  first := p.cellMoment id
  second := p.cellMoment fun b => b ^ 2

theorem moments_totalMass [Fintype I] (p : WeightedPaths I A) :
    p.moments.totalMass = ∑ a, p.weight a := by
  simp only [MomentRows.totalMass, moments, sum_cellMoment, expect, mul_one]

/-- The simultaneous replay step equals direct moment aggregation over all extended paths. -/
theorem moments_extend [Fintype I] [Fintype O] (p : WeightedPaths I A) (t : RoutedTable I O) :
    (p.extend t).moments = p.moments.step t := by
  ext j
  · simp only [moments, MomentRows.step, cellMoment_extend, sum_cellMoment_mul, mul_one, one_mul,
      RoutedTable.transition]
  · simp only [moments, MomentRows.step, cellMoment_extend, id_eq, RoutedTable.routed_first]
    simp only [Finset.sum_add_distrib, sum_cellMoment_mul, expect, mul_add, one_mul, id_eq]
  · simp only [moments, MomentRows.step, cellMoment_extend, RoutedTable.routed_second]
    simp only [Finset.sum_add_distrib, sum_cellMoment_mul, expect, mul_add, one_mul, id_eq]

end WeightedPaths

/-- A finite nonnegative path sublaw. Full probability laws have mass one.
The payoff on an individual path may have either sign. -/
structure PathSublaw (I A : Type*) [Fintype A] where
  paths : WeightedPaths I A
  nonneg : ∀ a, 0 ≤ paths.weight a
  mass_le_one : (∑ a, paths.weight a) ≤ 1

namespace PathSublaw

variable [Fintype A]

def mass (p : PathSublaw I A) : ℚ := ∑ a, p.paths.weight a

theorem mass_nonneg (p : PathSublaw I A) : 0 ≤ p.mass := Finset.sum_nonneg fun a _ => p.nonneg a

/-- Appending a stochastic table preserves nonnegativity and the sublaw mass. -/
def extend [Fintype O] (p : PathSublaw I A) (t : RoutedTable I O) (ht : t.Stochastic) :
    PathSublaw I (A × O) where
  paths := p.paths.extend t
  nonneg := WeightedPaths.extend_weight_nonneg p.nonneg ht
  mass_le_one := by
    simpa only [WeightedPaths.extend, Fintype.sum_prod_type, ← Finset.mul_sum, ht.row_sum, mul_one]
      using p.mass_le_one

theorem extend_mass [Fintype O] (p : PathSublaw I A) (t : RoutedTable I O) (ht : t.Stochastic) :
    (p.extend t ht).mass = p.mass := by
  simp only [mass, extend, WeightedPaths.extend, Fintype.sum_prod_type, ← Finset.mul_sum,
    ht.row_sum, mul_one]

theorem moments_totalMass [Fintype I] [DecidableEq I] (p : PathSublaw I A) :
    p.paths.moments.totalMass = p.mass := p.paths.moments_totalMass

end PathSublaw

end Navier.ObservationCertificates.AdaptiveVariance

/-- info: 'Navier.ObservationCertificates.AdaptiveVariance.WeightedPaths.moments_extend'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.AdaptiveVariance.WeightedPaths.moments_extend
