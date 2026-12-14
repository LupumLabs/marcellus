import Max.Arithmetic.RootOrder
import Max.Heat.SteadyRow
import Max.Generated.CompactUpdateSource.FunsExternal
import Mathlib.Tactic.Linarith

/-! Word operations used by the captured heat control flow. The only nonfinite
value used in a successful bound is the temporary positive infinity sentinel. -/

namespace Max.HeatWord

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open scoped max.binary64

abbrev absWord := Max.SteadyRow.absoluteWord

def infinityWord : U64 := 0x7ff0000000000000#u64

def minWord (left right : U64) : U64 :=
  if left = infinityWord then right
  else if right = infinityWord then left
  else if valueUnits left ≤ valueUnits right then left else right

def maxWord (left right : U64) : U64 :=
  if valueUnits left ≤ valueUnits right then right else left

theorem value_le_iff (left right : U64) :
    wordValue left ≤ wordValue right ↔ valueUnits left ≤ valueUnits right := by
  rw [wordValue, wordValue, div_le_div_iff_of_pos_right (by positivity)]
  exact Int.cast_le

theorem value_lt_iff (left right : U64) :
    wordValue left < wordValue right ↔ valueUnits left < valueUnits right := by
  rw [lt_iff_not_ge, lt_iff_not_ge, value_le_iff]

theorem value_eq_iff (left right : U64) :
    wordValue left = wordValue right ↔ valueUnits left = valueUnits right := by
  simp only [le_antisymm_iff, value_le_iff]

@[simp] theorem value_zero : wordValue 0#u64 = 0 := by
  rw [wordValue, show valueUnits 0#u64 = 0 from rfl, Int.cast_zero, zero_div]

@[simp] theorem value_opposite (word : U64) :
    wordValue (word ^^^ 9223372036854775808#u64) = -wordValue word := by
  change wordValue (opposite word) = -wordValue word
  simp [wordValue, valueUnits_opposite, neg_div]

theorem finite_negate {word : U64} (finite : FiniteWord word) :
    FiniteWord (word ^^^ 9223372036854775808#u64) := (finite_opposite word).mpr finite

@[simp] theorem zero_finite : FiniteWord (0#u64) := by decide

theorem value_abs (word : U64) : wordValue (absWord word) = |wordValue word| := by
  unfold absWord Max.SteadyRow.absoluteWord
  split
  next sign =>
    have notPositive : ¬ 0 < valueUnits word := by
      intro positive
      simpa [sign] using ((valueUnits_pos_iff word).mp positive).2
    have nonpos : wordValue word ≤ 0 := by
      rw [← value_zero, value_le_iff]
      exact le_of_not_gt notPositive
    rw [show opposite word = word ^^^ 9223372036854775808#u64 from rfl, value_opposite,
      abs_of_nonpos nonpos]
  next sign =>
    have notNegative : ¬ valueUnits word < 0 := fun negative =>
      sign (by simpa using (valueUnits_neg_iff word).mp negative |>.2)
    have nonneg : 0 ≤ wordValue word := by
      rw [← value_zero, value_le_iff]
      exact le_of_not_gt notNegative
    rw [abs_of_nonneg nonneg]

theorem abs_finite {word : U64} (finite : FiniteWord word) : FiniteWord (absWord word) := by
  unfold absWord Max.SteadyRow.absoluteWord
  split <;> solve | exact (finite_opposite word).mpr finite | exact finite

@[simp] theorem infinity_nonfinite : ¬ FiniteWord infinityWord := by decide

theorem finite_ne_infinity {word : U64} (finite : FiniteWord word) : word ≠ infinityWord := by
  rintro rfl
  exact infinity_nonfinite finite

theorem max_finite {left right : U64} (lf : FiniteWord left) (rf : FiniteWord right) :
    FiniteWord (maxWord left right) := by
  unfold maxWord
  split <;> assumption

theorem min_finite {left right : U64} (lf : FiniteWord left) (rf : FiniteWord right) :
    FiniteWord (minWord left right) := by
  unfold minWord
  split <;> first | assumption | split <;> first | assumption | split <;> assumption

theorem max_value (left right : U64) :
    wordValue (maxWord left right) = max (wordValue left) (wordValue right) := by
  unfold maxWord
  by_cases ordered : valueUnits left ≤ valueUnits right
  · rw [if_pos ordered, max_eq_right ((value_le_iff _ _).mpr ordered)]
  · rw [if_neg ordered, max_eq_left (le_of_not_ge (fun h => ordered ((value_le_iff _ _).mp h)))]

theorem min_value {left right : U64} (lf : FiniteWord left) (rf : FiniteWord right) :
    wordValue (minWord left right) = min (wordValue left) (wordValue right) := by
  unfold minWord
  rw [if_neg (finite_ne_infinity lf), if_neg (finite_ne_infinity rf)]
  by_cases ordered : valueUnits left ≤ valueUnits right
  · rw [if_pos ordered, min_eq_left ((value_le_iff _ _).mpr ordered)]
  · rw [if_neg ordered, min_eq_right (le_of_not_ge (fun h => ordered ((value_le_iff _ _).mp h)))]

theorem min_select (left right : U64) : minWord left right = left ∨ minWord left right = right := by
  unfold minWord
  split <;> first | exact Or.inr rfl | split <;> first | exact Or.inl rfl | split <;> simp

/-- Either of the equal finite operands gives the same exact endpoint. This
also covers the signed-zero tie permitted by Rust's min and max operations. -/
theorem tied_endpoint {left right selected : U64} (lf : FiniteWord left)
    (rf : FiniteWord right) (same : wordValue left = wordValue right)
    (choice : selected = left ∨ selected = right) :
    FiniteWord selected ∧ wordValue selected = wordValue (minWord left right) ∧
      wordValue selected = wordValue (maxWord left right) := by
  rw [min_value lf rf, max_value, ← same, min_self, max_self]
  rcases choice with rfl | rfl
  · exact ⟨lf, rfl, rfl⟩
  · exact ⟨rf, same.symm, same.symm⟩

/-- A positive infinity candidate carries no finite upper evidence. -/
def UpperCandidate (word : U64) (value : ℝ) : Prop :=
  word = infinityWord ∨ FiniteWord word ∧ value ≤ wordValue word

theorem UpperCandidate.finite {word : U64} {value : ℝ}
    (bound : UpperCandidate word value) (finite : FiniteWord word) : value ≤ wordValue word := by
  rcases bound with rfl | ⟨_, upper⟩
  · exact (infinity_nonfinite finite).elim
  · exact upper

theorem UpperCandidate.min {left right : U64} {value : ℝ}
    (lower : UpperCandidate left value) (upper : UpperCandidate right value) :
    UpperCandidate (minWord left right) value := by
  rcases lower with rfl | ⟨lf, ll⟩
  · simpa [minWord] using upper
  rcases upper with rfl | ⟨rf, rl⟩
  · rw [minWord, if_neg (finite_ne_infinity lf), if_pos rfl]
    exact Or.inr ⟨lf, ll⟩
  exact Or.inr ⟨min_finite lf rf, min_value lf rf ▸ le_min ll rl⟩

theorem UpperCandidate.weaken {word : U64} {value larger : ℝ}
    (bound : UpperCandidate word larger) (smaller : value ≤ larger) :
    UpperCandidate word value :=
  bound.imp id (fun ⟨finite, upper⟩ => ⟨finite, smaller.trans upper⟩)

end Max.HeatWord
