import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite, rank-only monitoring. At step `t + 1`, the next relative insertion rank
ranges over `Fin (t + 1)` and the multiplier sees the earlier relative ranks.
The initial capital bounds the probability of crossing a positive threshold
within a fixed horizon under the uniform law on these histories. A bijection
transports the bound to uniform permutations of a distinct labeled population.
-/

namespace Navier.Semantics.ExposureSequentialCalibration

open scoped BigOperators

set_option autoImplicit false

/-- The zero-based insertion ranks of consecutively revealed distinct items. -/
def History : Nat → Type
  | 0 => Unit
  | t + 1 => History t × Fin (t + 1)

instance historyFintype : (t : Nat) → Fintype (History t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 =>
    letI : Fintype (History t) := historyFintype t
    inferInstanceAs (Fintype (History t × Fin (t + 1)))

instance historyNonempty : (t : Nat) → Nonempty (History t)
  | 0 => ⟨()⟩
  | t + 1 =>
    letI : Nonempty (History t) := historyNonempty t
    inferInstanceAs (Nonempty (History t × Fin (t + 1)))

abbrev Multiplier (R : Type*) := (t : Nat) → History t → Fin (t + 1) → R

section Capital

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- An exact average on a uniform finite sample space. -/
def uniformMean {α : Type*} [Fintype α] (value : α → R) : R :=
  (∑ x, value x) / Fintype.card α

private theorem uniformMean_mono {α : Type*} [Fintype α] {f g : α → R}
    (h : ∀ x, f x ≤ g x) : uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem uniformMean_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → R) :
    uniformMean f = uniformMean (fun a => uniformMean (fun b => f (a, b))) := by
  simp only [uniformMean, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, div_eq_mul_inv,
    mul_inv_rev, ← Finset.sum_mul]
  ring

private theorem uniformMean_const {α : Type*} [Fintype α] [Nonempty α] (c : R) :
    uniformMean (fun _ : α => c) = c := by
  simp only [uniformMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : (Fintype.card α : R) ≠ 0 := by positivity
  field_simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem uniformMean_mul {α : Type*} [Fintype α] (c : R) (f : α → R) :
    uniformMean (fun a => c * f a) = c * uniformMean f := by
  rw [uniformMean, ← Finset.mul_sum, mul_div_assoc, uniformMean]

def Admissible (factor : Multiplier R) : Prop :=
  (∀ t prior r, 0 ≤ factor t prior r) ∧
    ∀ t prior, uniformMean (factor t prior) ≤ 1

def capital (factor : Multiplier R) (initial : R) : (t : Nat) → History t → R
  | 0, _ => initial
  | t + 1, (prior, r) => capital factor initial t prior * factor t prior r

/-- The capital freezes as soon as it reaches the threshold, including at time zero. -/
def stoppedCapital (factor : Multiplier R) (initial threshold : R) :
    (t : Nat) → History t → R
  | 0, _ => initial
  | t + 1, (prior, r) =>
    let previous := stoppedCapital factor initial threshold t prior
    if threshold ≤ previous then previous else previous * factor t prior r

/-- A crossing by time `t` in the original capital process. -/
def Crossed (factor : Multiplier R) (initial threshold : R) :
    (t : Nat) → History t → Prop
  | 0, _ => threshold ≤ initial
  | t + 1, (prior, r) =>
    Crossed factor initial threshold t prior ∨ threshold ≤ capital factor initial (t + 1) (prior, r)

instance crossedDecidable (factor : Multiplier R) (initial threshold : R) :
    (t : Nat) → (history : History t) → Decidable (Crossed factor initial threshold t history)
  | 0, _ => inferInstanceAs (Decidable (threshold ≤ initial))
  | t + 1, (prior, r) =>
    letI := crossedDecidable factor initial threshold t prior
    inferInstanceAs (Decidable (_ ∨ threshold ≤ capital factor initial (t + 1) (prior, r)))

omit [IsStrictOrderedRing R] in
theorem stoppedCapital_spec (factor : Multiplier R) (initial threshold : R) (t : Nat)
    (history : History t) :
    (Crossed factor initial threshold t history ↔
      threshold ≤ stoppedCapital factor initial threshold t history) ∧
      (¬ Crossed factor initial threshold t history →
        stoppedCapital factor initial threshold t history = capital factor initial t history) := by
  induction t with
  | zero => exact ⟨Iff.rfl, fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨prior, r⟩ := history
    obtain ⟨crossed_iff, no_crossing⟩ := ih prior
    by_cases earlier : Crossed factor initial threshold t prior
    · rw [stoppedCapital, if_pos (crossed_iff.mp earlier)]
      simp only [Crossed, earlier, true_or, true_iff, not_true_eq_false, false_implies, and_true]
      exact crossed_iff.mp earlier
    · rw [stoppedCapital, if_neg (mt crossed_iff.mpr earlier), no_crossing earlier, ← capital]
      simp only [Crossed, earlier, false_or, iff_self, implies_true, and_self]

private theorem stoppedCapital_nonneg {factor : Multiplier R} (valid : Admissible factor)
    {initial : R} (initial_nonneg : 0 ≤ initial) (threshold : R) (t : Nat)
    (history : History t) :
    0 ≤ stoppedCapital factor initial threshold t history := by
  induction t with
  | zero => exact initial_nonneg
  | succ t ih =>
    obtain ⟨prior, r⟩ := history
    rw [stoppedCapital]
    split
    · exact ih prior
    · exact mul_nonneg (ih prior) (valid.1 t prior r)

private theorem uniformMean_stoppedCapital_le {factor : Multiplier R} (valid : Admissible factor)
    {initial : R} (initial_nonneg : 0 ≤ initial) (threshold : R) (t : Nat) :
    uniformMean (stoppedCapital factor initial threshold t) ≤ initial := by
  induction t with
  | zero => exact le_of_eq (uniformMean_const initial)
  | succ t ih =>
    change uniformMean (fun path : History t × Fin (t + 1) =>
      stoppedCapital factor initial threshold (t + 1) path) ≤ initial
    rw [uniformMean_prod]
    refine (uniformMean_mono fun prior => ?_).trans ih
    simp only [stoppedCapital]
    split
    · exact le_of_eq (uniformMean_const _)
    · rw [uniformMean_mul]
      exact mul_le_of_le_one_right
        (stoppedCapital_nonneg valid initial_nonneg threshold t prior) (valid.2 t prior)

def crossingIndicator (factor : Multiplier R) (initial threshold : R) (t : Nat)
    (history : History t) : R :=
  if Crossed factor initial threshold t history then 1 else 0

/-- The proportion of full relative-rank histories with a crossing by the horizon. -/
def crossingProbability (factor : Multiplier R) (initial threshold : R) (horizon : Nat) : R :=
  uniformMean (crossingIndicator factor initial threshold horizon)

theorem firstCrossing_probability_le {factor : Multiplier R} (valid : Admissible factor)
    {initial threshold : R} (initial_nonneg : 0 ≤ initial) (threshold_pos : 0 < threshold)
    (horizon : Nat) :
    crossingProbability factor initial threshold horizon ≤ initial / threshold := by
  apply (le_div_iff₀ threshold_pos).mpr
  rw [mul_comm, crossingProbability, ← uniformMean_mul]
  refine (uniformMean_mono fun history => ?_).trans
    (uniformMean_stoppedCapital_le valid initial_nonneg threshold horizon)
  rw [crossingIndicator]
  split
  · simpa only [mul_one] using
      (stoppedCapital_spec factor initial threshold horizon history).1.mp ‹_›
  · simp only [mul_zero]
    exact stoppedCapital_nonneg valid initial_nonneg threshold horizon history

end Capital

private def appendRank {n : Nat} (prior : Equiv.Perm (Fin n)) (rank : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr prior).trans (finSuccEquiv' rank).symm)

private theorem appendRank_last {n : Nat} (prior : Equiv.Perm (Fin n)) (rank : Fin (n + 1)) :
    appendRank prior rank (Fin.last n) = rank := by
  simp [appendRank, Equiv.optionCongr]

private theorem appendRank_castSucc {n : Nat} (prior : Equiv.Perm (Fin n)) (rank : Fin (n + 1))
    (i : Fin n) : appendRank prior rank i.castSucc = rank.succAbove (prior i) := by
  simp [appendRank, finSuccEquiv'_last_apply_castSucc, Equiv.optionCongr]

private def permutationOfHistory : (n : Nat) → History n → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl _
  | n + 1, (prior, rank) => appendRank (permutationOfHistory n prior) rank

private theorem permutationOfHistory_injective (n : Nat) :
    Function.Injective (permutationOfHistory n) := by
  induction n with
  | zero =>
    intro x y _
    exact Subsingleton.elim (α := Unit) x y
  | succ n ih =>
    rintro ⟨x, r⟩ ⟨y, s⟩ same
    change appendRank (permutationOfHistory n x) r = appendRank (permutationOfHistory n y) s at same
    have hrs : r = s := by
      simpa only [appendRank_last] using congrArg (fun e : Equiv.Perm (Fin (n + 1)) =>
        e (Fin.last n)) same
    subst s
    have hxy : permutationOfHistory n x = permutationOfHistory n y := by
      apply Equiv.ext
      intro i
      apply Fin.succAbove_right_injective (p := r)
      simpa only [appendRank_castSucc] using congrArg (fun e : Equiv.Perm (Fin (n + 1)) =>
        e i.castSucc) same
    rw [ih hxy]

private theorem card_history (n : Nat) : Fintype.card (History n) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (History n × Fin (n + 1)) = (n + 1).factorial
    rw [Fintype.card_prod, Fintype.card_fin, ih, Nat.factorial_succ, Nat.mul_comm]

/-- Inserting each new label at its relative rank bijects full histories with
permutations of an increasingly labeled population of the same size. -/
noncomputable def historyEquiv (n : Nat) : History n ≃ Equiv.Perm (Fin n) := by
  have size : Fintype.card (History n) = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [card_history, Fintype.card_perm, Fintype.card_fin]
  have injective := permutationOfHistory_injective n
  exact Equiv.ofBijective (permutationOfHistory n)
    ⟨injective, (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq size)).mp injective⟩

/-- The number of earlier revealed items smaller than the item at time index i. -/
def insertionRank {α : Type*} [LinearOrder α] {n : Nat} (observed : Fin n → α) (i : Fin n) : Nat :=
  (Finset.univ.filter fun j : Fin i.val => observed (Fin.castLE i.isLt.le j) < observed i).card

def historyRank : (n : Nat) → History n → Fin n → Nat
  | 0, _, i => i.elim0
  | n + 1, (prior, rank), i => Fin.lastCases rank.val (historyRank n prior) i

private theorem insertionRank_append_last {n : Nat} (p : Equiv.Perm (Fin n)) (r : Fin (n + 1)) :
    insertionRank (appendRank p r) (Fin.last n) = r.val := by
  change (Finset.univ.filter fun j : Fin n => appendRank p r j.castSucc < appendRank p r (Fin.last n)).card =
    r.val
  simp_rw [appendRank_last, appendRank_castSucc, Fin.succAbove_lt_iff_castSucc_lt]
  have card : (Finset.univ.filter fun j : Fin n => (p j).castSucc < r).card =
      (Finset.univ.filter fun j : Fin n => j.val < r.val).card :=
    Finset.card_equiv p (by intro j; simp only [Finset.mem_filter_univ]; rfl)
  rw [card, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ r.isLt)]

private theorem insertionRank_append_castSucc {n : Nat} (p : Equiv.Perm (Fin n))
    (r : Fin (n + 1)) (i : Fin n) :
    insertionRank (appendRank p r) i.castSucc = insertionRank p i := by
  change (Finset.univ.filter fun j : Fin i.val =>
    appendRank p r (Fin.castLE i.isLt.le j).castSucc < appendRank p r i.castSucc).card =
      (Finset.univ.filter fun j : Fin i.val => p (Fin.castLE i.isLt.le j) < p i).card
  simp_rw [appendRank_castSucc, Fin.succAbove_lt_succAbove_iff]

theorem insertionRank_last {n : Nat} (order : Equiv.Perm (Fin (n + 1))) :
    insertionRank order (Fin.last n) = (order (Fin.last n)).val := by
  obtain ⟨history, rfl⟩ := (historyEquiv (n + 1)).surjective order
  obtain ⟨prior, rank⟩ := history
  change insertionRank (appendRank (permutationOfHistory n prior) rank) (Fin.last n) =
    (appendRank (permutationOfHistory n prior) rank (Fin.last n)).val
  rw [insertionRank_append_last, appendRank_last]

theorem historyEquiv_insertionRank (n : Nat) (history : History n) (i : Fin n) :
    insertionRank (historyEquiv n history) i = historyRank n history i := by
  change insertionRank (permutationOfHistory n history) i = historyRank n history i
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨prior, rank⟩ := history
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [permutationOfHistory, historyRank, Fin.lastCases_last, insertionRank_append_last]
    · simp only [permutationOfHistory, historyRank, Fin.lastCases_castSucc, insertionRank_append_castSucc]
      exact ih prior j

/-- A strictly increasing labeling of the population preserves every relative rank. -/
theorem insertionRank_population {α : Type*} [LinearOrder α] {n : Nat} {label : Fin n → α}
    (increasing : StrictMono label) (order : Equiv.Perm (Fin n)) (i : Fin n) :
    insertionRank (label ∘ order) i = insertionRank order i := by
  unfold insertionRank
  simp only [Function.comp_apply, increasing.lt_iff_lt]

theorem historyRank_population {α : Type*} [LinearOrder α] {n : Nat} {label : Fin n → α}
    (increasing : StrictMono label) (order : Equiv.Perm (Fin n)) (i : Fin n) :
    historyRank n ((historyEquiv n).symm order) i = insertionRank (label ∘ order) i := by
  rw [← historyEquiv_insertionRank, Equiv.apply_symm_apply, insertionRank_population increasing]

theorem uniformMean_historyEquiv {R : Type*} [Field R] (n : Nat) (f : History n → R) :
    uniformMean (fun order : Equiv.Perm (Fin n) => f ((historyEquiv n).symm order)) =
      uniformMean f := by
  unfold uniformMean
  rw [← Fintype.card_congr (historyEquiv n)]
  congr 1
  exact Fintype.sum_equiv (historyEquiv n).symm _ _ (by intro; rfl)

/-- With a uniformly permuted distinct population, replace raw values with their
insertion history before applying the finite first-crossing bound. -/
theorem firstCrossing_uniformPermutations_le {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {factor : Multiplier R} (valid : Admissible factor)
    {initial threshold : R} (initial_nonneg : 0 ≤ initial) (threshold_pos : 0 < threshold)
    (horizon : Nat) :
    uniformMean (fun order : Equiv.Perm (Fin horizon) =>
      crossingIndicator factor initial threshold horizon ((historyEquiv horizon).symm order)) ≤
        initial / threshold := by
  rw [uniformMean_historyEquiv]
  exact firstCrossing_probability_le valid initial_nonneg threshold_pos horizon

/-- A stake chosen after seeing the first raw item from the known population
`{0,1}`. The displayed mean over the two prospective ranks is one at either
first value. -/
def rawValueMultiplier (first : Fin 2) (secondRank : Nat) : ℚ :=
  if first.val ≠ secondRank then 2 else 0

/-- With two distinct items the second insertion rank is the second raw item
when the known population is `{0,1}`. Its value is determined by the first raw
item, so both orders turn one unit of capital into two. -/
theorem rawValue_counterexample :
    (∀ first : Fin 2, uniformMean (fun r : Fin 2 => rawValueMultiplier first r.val) = 1) ∧
      (∀ order : Equiv.Perm (Fin 2), rawValueMultiplier (order 0) (insertionRank order 1) = 2) := by
  constructor
  · intro first
    have h : first = 0 ∨ first = 1 := by omega
    rcases h with rfl | rfl <;>
      norm_num [uniformMean, Fin.sum_univ_two, rawValueMultiplier]
  · intro order
    change rawValueMultiplier (order 0) (insertionRank order (Fin.last 1)) = 2
    rw [insertionRank_last]
    exact if_pos (Fin.val_injective.ne (order.injective.ne (by decide)))

end Navier.Semantics.ExposureSequentialCalibration

/-- info: 'Navier.Semantics.ExposureSequentialCalibration.stoppedCapital_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureSequentialCalibration.stoppedCapital_spec

/-- info: 'Navier.Semantics.ExposureSequentialCalibration.firstCrossing_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureSequentialCalibration.firstCrossing_probability_le

/-- info: 'Navier.Semantics.ExposureSequentialCalibration.historyEquiv_insertionRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureSequentialCalibration.historyEquiv_insertionRank

/-- info: 'Navier.Semantics.ExposureSequentialCalibration.historyRank_population' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureSequentialCalibration.historyRank_population

/-- info: 'Navier.Semantics.ExposureSequentialCalibration.firstCrossing_uniformPermutations_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureSequentialCalibration.firstCrossing_uniformPermutations_le

/-- info: 'Navier.Semantics.ExposureSequentialCalibration.rawValue_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureSequentialCalibration.rawValue_counterexample
