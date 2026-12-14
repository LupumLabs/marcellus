import Max.Heat.OutageReceipt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Positivity

/-! # Integer weights for independently retained edges

An admitted edge contributes its numerator when retained and the complementary
numerator otherwise. The product of the denominators bounds both a product prefix
and an accumulator over distinct masks. An event determines which masks contribute.
-/

namespace Max.OutageReceipt

open scoped BigOperators

set_option autoImplicit false

/-- Exact words for a retention probability strictly between zero and one. -/
structure RetentionWords where
  numerator : ℕ
  denominator : ℕ
  numerator_pos : 0 < numerator
  numerator_lt_denominator : numerator < denominator

namespace RetentionWords

def probability (word : RetentionWords) : ℚ :=
  (word.numerator : ℚ) / word.denominator

theorem denominator_pos (word : RetentionWords) : 0 < word.denominator :=
  word.numerator_pos.trans word.numerator_lt_denominator

theorem probability_pos (word : RetentionWords) : 0 < word.probability := by
  exact div_pos (by exact_mod_cast word.numerator_pos) (by exact_mod_cast word.denominator_pos)

theorem probability_lt_one (word : RetentionWords) : word.probability < 1 := by
  unfold probability
  apply (div_lt_iff₀ (by exact_mod_cast word.denominator_pos)).mpr
  simpa using (show (word.numerator : ℚ) < word.denominator by
    exact_mod_cast word.numerator_lt_denominator)

end RetentionWords

section MaskWeights

variable {E : Type*} [Fintype E] [DecidableEq E]

def commonDenominator (words : E → RetentionWords) : ℕ :=
  ∏ e, (words e).denominator

def maskFactor (words : E → RetentionWords) (kept : Finset E) (e : E) : ℕ :=
  if e ∈ kept then (words e).numerator else (words e).denominator - (words e).numerator

def maskNumerator (words : E → RetentionWords) (kept : Finset E) : ℕ :=
  ∏ e, maskFactor words kept e

def eventNumerator (words : E → RetentionWords) (masks : Finset (Finset E))
    (event : Finset E → Bool) : ℕ :=
  ∑ kept ∈ masks, if event kept then maskNumerator words kept else 0

omit [DecidableEq E] in
theorem commonDenominator_pos (words : E → RetentionWords) : 0 < commonDenominator words :=
  Finset.prod_pos fun e _ => (words e).denominator_pos

omit [Fintype E] in
private theorem maskFactor_le (words : E → RetentionWords) (kept : Finset E) (e : E) :
    maskFactor words kept e ≤ (words e).denominator := by
  unfold maskFactor
  split
  · exact (words e).numerator_lt_denominator.le
  · exact Nat.sub_le _ _

private theorem maskNumerator_eq_products (words : E → RetentionWords) (kept : Finset E) :
    maskNumerator words kept = (∏ e ∈ kept, (words e).numerator) *
      ∏ e ∈ Finset.univ \ kept, ((words e).denominator - (words e).numerator) := by
  unfold maskNumerator maskFactor
  rw [Finset.prod_ite]
  simp [Finset.sdiff_eq_filter]

omit [DecidableEq E] in
theorem denominatorProduct_le (words : E → RetentionWords) (visited : Finset E) :
    (∏ e ∈ visited, (words e).denominator) ≤ commonDenominator words :=
  Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) fun e _ _ =>
    (words e).denominator_pos

/-- The common denominator bounds each multiplication prefix in a scan of distinct edges. -/
theorem maskProduct_le (words : E → RetentionWords) (kept visited : Finset E) :
    (∏ e ∈ visited, maskFactor words kept e) ≤ commonDenominator words := by
  calc
    _ ≤ ∏ e ∈ visited, (words e).denominator :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun e _ => maskFactor_le words kept e
    _ ≤ commonDenominator words := denominatorProduct_le words visited

theorem sum_maskNumerator (words : E → RetentionWords) :
    (∑ kept ∈ (Finset.univ : Finset E).powerset, maskNumerator words kept) =
      commonDenominator words := by
  unfold commonDenominator
  simp_rw [maskNumerator_eq_products]
  rw [← Finset.prod_add]
  apply Finset.prod_congr rfl
  intro e _
  exact Nat.add_sub_of_le (words e).numerator_lt_denominator.le

/-- Uniqueness of the visited masks bounds every prefix sum by the common denominator. -/
theorem eventNumerator_le (words : E → RetentionWords) (masks : Finset (Finset E))
    (event : Finset E → Bool) : eventNumerator words masks event ≤ commonDenominator words := by
  rw [← sum_maskNumerator words]
  calc
    _ ≤ ∑ kept ∈ masks, maskNumerator words kept :=
      Finset.sum_le_sum fun kept _ => by
        split
        · exact le_rfl
        · exact Nat.zero_le _
    _ ≤ _ := Finset.sum_le_sum_of_subset fun kept _ =>
      Finset.mem_powerset.mpr (Finset.subset_univ kept)

/-- A mask numerator over the common denominator is its independent Bernoulli weight. -/
theorem maskNumerator_div (words : E → RetentionWords) (kept : Finset E) :
    (maskNumerator words kept : ℚ) / commonDenominator words =
      maskWeight (fun e => (words e).probability) kept := by
  have complement (e : E) :
      1 - (words e).probability =
        (((words e).denominator - (words e).numerator : ℕ) : ℚ) / (words e).denominator := by
    unfold RetentionWords.probability
    have den : ((words e).denominator : ℚ) ≠ 0 := by exact_mod_cast (words e).denominator_pos.ne'
    rw [Nat.cast_sub (words e).numerator_lt_denominator.le, sub_div, div_self den]
  have parts :
      (∏ e ∈ kept, ((words e).denominator : ℚ)) *
        (∏ e ∈ Finset.univ \ kept, ((words e).denominator : ℚ)) =
        (commonDenominator words : ℚ) := by
    simp only [commonDenominator, Nat.cast_prod]
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ kept)]
  rw [maskWeight_eq_products]
  simp_rw [complement]
  simp only [maskNumerator_eq_products, Nat.cast_mul, Nat.cast_prod,
    RetentionWords.probability, Finset.prod_div_distrib]
  rw [div_mul_div_comm, parts]

/-- Summing integer weights and dividing once gives the exact probability of the event. -/
theorem eventNumerator_div (words : E → RetentionWords) (masks : Finset (Finset E))
    (event : Finset E → Bool) :
    (eventNumerator words masks event : ℚ) / commonDenominator words =
      ∑ kept ∈ masks, if event kept then maskWeight (fun e => (words e).probability) kept else 0 := by
  rw [eventNumerator, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro kept _
  by_cases h : event kept <;> simp [h, maskNumerator_div]

theorem eventNumerator_eq_terminalMass {T V : Type*} (G : EdgeRegister T V E)
    (words : E → RetentionWords) (π : Partition T) (event : Finset E → Bool)
    (classifies : ∀ kept, event kept = true ↔ G.partition kept = π) :
    (eventNumerator words Finset.univ.powerset event : ℚ) / commonDenominator words =
      terminalMass G (fun e => (words e).probability) π := by
  classical
  rw [eventNumerator_div, terminalMass, Finset.sum_filter, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun kept _ => if_congr (classifies kept) rfl rfl

theorem eventNumerator_eq_maskResponse {T V : Type*} (G : EdgeRegister T V E)
    (words : E → RetentionWords) (σ : Partition T) (event : Finset E → Bool)
    (classifies : ∀ kept, event kept = true ↔ wiringSuccess σ (G.partition kept)) :
    (eventNumerator words Finset.univ.powerset event : ℚ) / commonDenominator words =
      maskResponse G (fun e => (words e).probability) σ := by
  classical
  rw [eventNumerator_div, maskResponse, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro kept _
  rw [wiringIndicator]
  by_cases yes : event kept = true
  · simp [yes, (classifies kept).mp yes]
  · simp [yes, mt (classifies kept).mpr yes]

end MaskWeights

end Max.OutageReceipt
