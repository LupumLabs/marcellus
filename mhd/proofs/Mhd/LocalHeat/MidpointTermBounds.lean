import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Outward bounds for nonnegative midpoint terms

Each term is a fraction in output ticks, with any grid rescaling already included in its
numerator and denominator. The executable arithmetic uses natural numbers. The real-valued
interpretation states which quantity the integer endpoints enclose.
-/

namespace Mhd.MidpointTermBounds

/-- A nonnegative term in output ticks. -/
structure Term where
  numerator : ℕ
  denominator : ℕ
  positive : 0 < denominator

namespace Term

/-- The exact number of output ticks contributed by this term. -/
noncomputable def value (t : Term) : ℝ := (t.numerator : ℝ) / t.denominator

/-- Compute the Euclidean quotient and recover the remainder from its full product. -/
def divRem (t : Term) : ℕ × ℕ :=
  let quotient := t.numerator / t.denominator
  (quotient, t.numerator - quotient * t.denominator)

private def ceilIncrement (remainder : ℕ) : ℕ := if remainder = 0 then 0 else 1

/-- The closed lower and upper endpoints in ticks. -/
def bounds (t : Term) : ℕ × ℕ :=
  let words := t.divRem
  (words.1, words.1 + ceilIncrement words.2)

def lower (t : Term) : ℕ := t.bounds.1

def upper (t : Term) : ℕ := t.bounds.2

def remainder (t : Term) : ℕ := t.divRem.2

theorem lower_eq_div (t : Term) : t.lower = t.numerator / t.denominator := rfl

theorem remainder_eq_mod (t : Term) : t.remainder = t.numerator % t.denominator := by
  change t.numerator - (t.numerator / t.denominator) * t.denominator = _
  exact Nat.sub_eq_of_eq_add (Nat.mod_add_div' t.numerator t.denominator).symm

theorem upper_eq_add (t : Term) :
    t.upper = t.lower + (if t.remainder = 0 then 0 else 1) := rfl

/-- Check supplied Euclidean words using multiplication, addition and comparison. -/
def acceptsDivRem (t : Term) (quotient remainder : ℕ) : Bool :=
  decide (t.numerator = quotient * t.denominator + remainder ∧ remainder < t.denominator)

theorem acceptsDivRem_iff (t : Term) (quotient remainder : ℕ) :
    t.acceptsDivRem quotient remainder = true ↔ t.lower = quotient ∧ t.remainder = remainder := by
  simp only [acceptsDivRem, decide_eq_true_eq, lower_eq_div, remainder_eq_mod]
  rw [Nat.div_mod_unique t.positive, add_comm remainder, mul_comm t.denominator, eq_comm]

/-- Reconstruct a bracket from supplied words after checking the Euclidean identity. -/
def checkedBounds (t : Term) (quotient remainder : ℕ) : Option (ℕ × ℕ) :=
  if t.acceptsDivRem quotient remainder then some (quotient, quotient + ceilIncrement remainder)
  else none

theorem checkedBounds_eq_some (t : Term) (quotient remainder : ℕ) :
    t.checkedBounds quotient remainder = some t.bounds ↔ t.acceptsDivRem quotient remainder = true := by
  by_cases accepted : t.acceptsDivRem quotient remainder = true
  · obtain ⟨hq, hr⟩ := (t.acceptsDivRem_iff quotient remainder).1 accepted
    refine ⟨fun _ => accepted, fun _ => ?_⟩
    rw [checkedBounds, if_pos accepted, ← hq, ← hr]
    rfl
  · simp [checkedBounds, accepted]

theorem value_nonneg (t : Term) : 0 ≤ t.value := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem value_eq_zero_iff (t : Term) : t.value = 0 ↔ t.numerator = 0 := by
  simp [value, (Nat.cast_pos.mpr t.positive : (0 : ℝ) < t.denominator).ne']

theorem bounds_eq_zero_of_numerator_eq_zero {t : Term} (zero : t.numerator = 0) :
    t.bounds = (0, 0) := by
  simp [bounds, divRem, ceilIncrement, zero]

theorem value_eq_lower_add_remainder (t : Term) :
    t.value = (t.lower : ℝ) + (t.remainder : ℝ) / t.denominator := by
  have denominator_pos : (0 : ℝ) < t.denominator := Nat.cast_pos.mpr t.positive
  have identity : ((t.lower * t.denominator + t.remainder : ℕ) : ℝ) = t.numerator := by
    rw [lower_eq_div, remainder_eq_mod, Nat.div_add_mod']
  push_cast at identity
  apply (div_eq_iff denominator_pos.ne').2
  rw [add_mul, div_mul_cancel₀ _ denominator_pos.ne']
  exact identity.symm

private theorem remainder_fraction_lt_one (t : Term) :
    (t.remainder : ℝ) / t.denominator < 1 := by
  rw [div_lt_one (Nat.cast_pos.mpr t.positive), Nat.cast_lt, remainder_eq_mod]
  exact Nat.mod_lt _ t.positive

theorem value_eq_bounds_of_remainder_eq_zero {t : Term} (exactTerm : t.remainder = 0) :
    t.value = t.lower ∧ t.value = t.upper := by
  rw [t.value_eq_lower_add_remainder, t.upper_eq_add]
  simp [exactTerm]

theorem strict_enclosure_of_remainder_ne_zero {t : Term} (inexact : t.remainder ≠ 0) :
    (t.lower : ℝ) < t.value ∧ t.value < t.upper := by
  rw [t.value_eq_lower_add_remainder, t.upper_eq_add, if_neg inexact, Nat.cast_add, Nat.cast_one]
  have positive : 0 < (t.remainder : ℝ) / t.denominator :=
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero inexact)) (Nat.cast_pos.mpr t.positive)
  exact ⟨lt_add_of_pos_right _ positive, add_lt_add_right t.remainder_fraction_lt_one _⟩

theorem encloses (t : Term) : (t.lower : ℝ) ≤ t.value ∧ t.value ≤ t.upper := by
  by_cases exactTerm : t.remainder = 0
  · obtain ⟨hl, hu⟩ := value_eq_bounds_of_remainder_eq_zero exactTerm
    exact ⟨hl.ge, hu.le⟩
  · obtain ⟨hl, hu⟩ := strict_enclosure_of_remainder_ne_zero exactTerm
    exact ⟨hl.le, hu.le⟩

theorem upper_eq_zero_iff (t : Term) : t.upper = 0 ↔ t.numerator = 0 := by
  constructor
  · intro upper_zero
    apply t.value_eq_zero_iff.mp
    exact le_antisymm (by simpa [upper_zero] using t.encloses.2) t.value_nonneg
  · intro numerator_zero
    exact congrArg Prod.snd (bounds_eq_zero_of_numerator_eq_zero numerator_zero)

theorem lower_eq_floor (t : Term) : t.lower = ⌊t.value⌋₊ := by
  refine ((Nat.floor_eq_iff t.value_nonneg).2 ⟨t.encloses.1, ?_⟩).symm
  rw [t.value_eq_lower_add_remainder]
  exact add_lt_add_right t.remainder_fraction_lt_one _

theorem upper_eq_ceil (t : Term) : t.upper = ⌈t.value⌉₊ := by
  by_cases exactTerm : t.remainder = 0
  · rw [(value_eq_bounds_of_remainder_eq_zero exactTerm).2, Nat.ceil_natCast]
  · rw [upper_eq_add, if_neg exactTerm]
    refine ((Nat.ceil_eq_iff (by omega)).2 ⟨?_, ?_⟩).symm
    · simpa using (strict_enclosure_of_remainder_ne_zero exactTerm).1
    · simpa only [upper_eq_add, if_neg exactTerm] using t.encloses.2

end Term

section Streams

variable {ι : Type*} [Fintype ι]

def sumLower (terms : ι → Term) : ℕ := ∑ i, (terms i).lower

def sumUpper (terms : ι → Term) : ℕ := ∑ i, (terms i).upper

noncomputable def sumValue (terms : ι → Term) : ℝ := ∑ i, (terms i).value

/-- The number of terms with a nonzero rounding remainder. -/
def inexactCount (terms : ι → Term) : ℕ :=
  (Finset.univ.filter fun i => (terms i).remainder ≠ 0).card

/-- The number of nonzero contributions, including positive terms that lie on the grid. -/
def positiveCount (terms : ι → Term) : ℕ :=
  (Finset.univ.filter fun i => 0 < (terms i).numerator).card

theorem sum_encloses (terms : ι → Term) :
    (sumLower terms : ℝ) ≤ sumValue terms ∧ sumValue terms ≤ (sumUpper terms : ℝ) := by
  simp only [sumLower, sumValue, sumUpper, Nat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (terms i).encloses.1,
    Finset.sum_le_sum fun i _ => (terms i).encloses.2⟩

theorem sum_upper_eq_add_count (terms : ι → Term) :
    sumUpper terms = sumLower terms + inexactCount terms := by
  rw [sumUpper, sumLower, inexactCount, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases exactTerm : (terms i).remainder = 0 <;> simp [Term.upper_eq_add, exactTerm]

theorem sum_width (terms : ι → Term) : sumUpper terms - sumLower terms = inexactCount terms := by
  rw [sum_upper_eq_add_count, Nat.add_sub_cancel_left]

theorem sum_exact_iff (terms : ι → Term) :
    (sumValue terms = (sumLower terms : ℝ) ∧ sumValue terms = (sumUpper terms : ℝ)) ↔
      inexactCount terms = 0 := by
  constructor
  · rintro ⟨hl, hu⟩
    have same : sumUpper terms = sumLower terms := Nat.cast_inj.mp (hu.symm.trans hl)
    simpa [same] using (sum_width terms).symm
  · intro exactStream
    have same : sumUpper terms = sumLower terms := by simp [sum_upper_eq_add_count, exactStream]
    have ⟨hl, hu⟩ := sum_encloses terms
    rw [same] at hu ⊢
    exact ⟨hu.antisymm hl, hu.antisymm hl⟩

theorem inexact_count_le_positive_count (terms : ι → Term) :
    inexactCount terms ≤ positiveCount terms := by
  apply Finset.card_le_card
  intro i inside
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at inside ⊢
  by_contra! numerator_zero
  exact inside (by simp [(terms i).remainder_eq_mod, Nat.eq_zero_of_le_zero numerator_zero])

theorem sum_strict_of_inexact (terms : ι → Term) (inexact : 0 < inexactCount terms) :
    (sumLower terms : ℝ) < sumValue terms ∧ sumValue terms < (sumUpper terms : ℝ) := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp inexact
  have witness := Finset.mem_filter.mp hi
  have strict := Term.strict_enclosure_of_remainder_ne_zero witness.2
  simp only [sumLower, sumValue, sumUpper, Nat.cast_sum]
  exact ⟨Finset.sum_lt_sum (fun k _ => (terms k).encloses.1) ⟨i, witness.1, strict.1⟩,
    Finset.sum_lt_sum (fun k _ => (terms k).encloses.2) ⟨i, witness.1, strict.2⟩⟩

theorem sum_error_le_inexact_count (terms : ι → Term) :
    sumValue terms - (sumLower terms : ℝ) ≤ (inexactCount terms : ℝ) ∧
      (sumUpper terms : ℝ) - sumValue terms ≤ (inexactCount terms : ℝ) := by
  have ⟨hl, hu⟩ := sum_encloses terms
  rw [sum_upper_eq_add_count, Nat.cast_add] at hu ⊢
  constructor <;> linarith

theorem sum_error_lt_inexact_count (terms : ι → Term) (inexact : 0 < inexactCount terms) :
    sumValue terms - (sumLower terms : ℝ) < (inexactCount terms : ℝ) ∧
      (sumUpper terms : ℝ) - sumValue terms < (inexactCount terms : ℝ) := by
  have ⟨hl, hu⟩ := sum_strict_of_inexact terms inexact
  rw [sum_upper_eq_add_count, Nat.cast_add] at hu ⊢
  constructor <;> linarith

theorem sum_error_lt_positive_count (terms : ι → Term) (positive : 0 < positiveCount terms) :
    sumValue terms - (sumLower terms : ℝ) < (positiveCount terms : ℝ) ∧
      (sumUpper terms : ℝ) - sumValue terms < (positiveCount terms : ℝ) := by
  by_cases exactStream : inexactCount terms = 0
  · have ⟨hl, hu⟩ := sum_error_le_inexact_count terms
    have budget : (inexactCount terms : ℝ) < (positiveCount terms : ℝ) :=
      Nat.cast_lt.mpr (exactStream ▸ positive)
    exact ⟨hl.trans_lt budget, hu.trans_lt budget⟩
  · have ⟨hl, hu⟩ := sum_error_lt_inexact_count terms (Nat.pos_of_ne_zero exactStream)
    have budget : (inexactCount terms : ℝ) ≤ (positiveCount terms : ℝ) :=
      Nat.cast_le.mpr (inexact_count_le_positive_count terms)
    exact ⟨hl.trans_le budget, hu.trans_le budget⟩

/-- Combine numerators of terms on the same grid with the same denominator. -/
def commonDenominatorGroup (denominator : ℕ) (positive : 0 < denominator) (numerators : ι → ℕ) :
    Term := ⟨∑ i, numerators i, denominator, positive⟩

theorem commonDenominatorGroup_value (denominator : ℕ) (positive : 0 < denominator)
    (numerators : ι → ℕ) :
    (commonDenominatorGroup denominator positive numerators).value =
      sumValue (fun i => ⟨numerators i, denominator, positive⟩) := by
  simp [commonDenominatorGroup, Term.value, sumValue, Nat.cast_sum, Finset.sum_div]

/-- Rounding the exact group total gives an interval contained in the termwise enclosure. -/
theorem group_tightens (terms : ι → Term) (grouped : Term) (exactSum : grouped.value = sumValue terms) :
    sumLower terms ≤ grouped.lower ∧ grouped.upper ≤ sumUpper terms := by
  rw [grouped.lower_eq_floor, grouped.upper_eq_ceil, exactSum]
  exact ⟨Nat.le_floor (sum_encloses terms).1, Nat.ceil_le.mpr (sum_encloses terms).2⟩

end Streams

/-- Six source terms of `1/6`, in ticks of size `2⁻ᵖ`. -/
def sixSixths (p : ℕ) (_ : Fin 6) : Term := ⟨2 ^ p, 6, by decide⟩

/-- Accumulate the six numerator words before dividing by their shared denominator. -/
def sixSixthsGrouped (p : ℕ) : Term := commonDenominatorGroup 6 (by decide) (fun _ : Fin 6 => 2 ^ p)

theorem six_sixths_value (p : ℕ) : sumValue (sixSixths p) = ((2 ^ p : ℕ) : ℝ) := by
  simp [sumValue, sixSixths, Term.value, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by norm_num)

private theorem six_sixths_remainder_ne_zero (p : ℕ) (i : Fin 6) : (sixSixths p i).remainder ≠ 0 := by
  rw [Term.remainder_eq_mod]
  intro exactTerm
  have six_divides : 6 ∣ (2 : ℕ) ^ p := Nat.dvd_of_mod_eq_zero exactTerm
  have three_divides : 3 ∣ (2 : ℕ) ^ p := dvd_trans (by decide : 3 ∣ 6) six_divides
  exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow three_divides)

/-- At every dyadic precision the termwise sum strictly straddles one, with width six ticks. -/
theorem six_sixths_termwise (p : ℕ) :
    sumLower (sixSixths p) < 2 ^ p ∧ 2 ^ p < sumUpper (sixSixths p) ∧
      sumUpper (sixSixths p) - sumLower (sixSixths p) = 6 := by
  have width : inexactCount (sixSixths p) = 6 := by
    simp [inexactCount, six_sixths_remainder_ne_zero]
  have ⟨hl, hu⟩ := sum_strict_of_inexact (sixSixths p) (by rw [width]; decide)
  rw [six_sixths_value] at hl hu
  exact ⟨Nat.cast_lt.mp hl, Nat.cast_lt.mp hu, (sum_width _).trans width⟩

/-- The common-denominator grouping certifies the singleton at the same precision. -/
theorem six_sixths_grouped (p : ℕ) : (sixSixthsGrouped p).bounds = (2 ^ p, 2 ^ p) := by
  have exactSum : (sixSixthsGrouped p).value = ((2 ^ p : ℕ) : ℝ) :=
    (commonDenominatorGroup_value 6 (by decide) (fun _ : Fin 6 => 2 ^ p)).trans (six_sixths_value p)
  apply Prod.ext
  · change (sixSixthsGrouped p).lower = 2 ^ p
    rw [Term.lower_eq_floor, exactSum, Nat.floor_natCast]
  · change (sixSixthsGrouped p).upper = 2 ^ p
    rw [Term.upper_eq_ceil, exactSum, Nat.ceil_natCast]

#guard (Term.mk 0 6 (by decide)).bounds = (0, 0)
#guard (Term.mk 12 6 (by decide)).bounds = (2, 2)
#guard (Term.mk 1 6 (by decide)).bounds = (0, 1)
#guard (Term.mk 7 3 (by decide)).checkedBounds 2 1 = some (2, 3)
#guard (Term.mk 7 3 (by decide)).checkedBounds 2 0 = none
#guard (Term.mk 7 3 (by decide)).checkedBounds 1 4 = none
#guard inexactCount (fun _ : Fin 1 => Term.mk 12 6 (by decide)) = 0
#guard positiveCount (fun _ : Fin 1 => Term.mk 12 6 (by decide)) = 1
#guard sumLower (sixSixths 8) = 252
#guard sumUpper (sixSixths 8) = 258
#guard (sixSixthsGrouped 8).bounds = (256, 256)

/-- info: 'Mhd.MidpointTermBounds.Term.checkedBounds_eq_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Term.checkedBounds_eq_some

/-- info: 'Mhd.MidpointTermBounds.sum_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_encloses

/-- info: 'Mhd.MidpointTermBounds.sum_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_width

/-- info: 'Mhd.MidpointTermBounds.sum_error_lt_positive_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_error_lt_positive_count

/-- info: 'Mhd.MidpointTermBounds.group_tightens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms group_tightens

/-- info: 'Mhd.MidpointTermBounds.six_sixths_termwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms six_sixths_termwise

/-- info: 'Mhd.MidpointTermBounds.six_sixths_grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms six_sixths_grouped

end Mhd.MidpointTermBounds
