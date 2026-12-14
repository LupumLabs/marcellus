import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Basic

/-! Transport checked sums without assuming that adjacent capacities admit the same weights. -/

namespace Navier.Film.CapacityTransport

/-- A weight map that preserves every admissibility test with a bounded number of inputs. -/
structure GuardTransport (source target maxTerms : ℕ) where
  weight : ℕ → ℕ
  weight_valid (w : ℕ) (positive : 0 < w) (fits : w ≤ source) :
    0 < weight w ∧ weight w ≤ target
  sum_fits (weights : List ℕ) (size : weights.length ≤ maxTerms)
      (valid : ∀ w ∈ weights, 0 < w ∧ w ≤ source) :
    (weights.map weight).sum ≤ target ↔ weights.sum ≤ source

private def floorWeight (source target w : ℕ) : ℕ := target * w / source

private theorem floorSum_mul_le (source target : ℕ) (weights : List ℕ) :
    source * (weights.map (floorWeight source target)).sum ≤ target * weights.sum := by
  induction weights with
  | nil => simp
  | cons weight weights ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_div_le (target * weight) source) ih

private theorem mul_lt_floorSum_add_length {source : ℕ} (source_pos : 0 < source)
    (target : ℕ) (weights : List ℕ) (nonempty : weights ≠ []) :
    target * weights.sum < source * ((weights.map (floorWeight source target)).sum + weights.length) := by
  induction weights with
  | nil => exact (nonempty rfl).elim
  | cons weight weights ih =>
    have first : target * weight < source * (floorWeight source target weight + 1) := by
      rw [Nat.mul_comm source]
      exact (Nat.div_lt_iff_lt_mul source_pos).mp (Nat.lt_succ_self _)
    have rest : target * weights.sum ≤
        source * ((weights.map (floorWeight source target)).sum + weights.length) := by
      by_cases empty : weights = []
      · simp [empty]
      · exact (ih empty).le
    calc
      target * (weight :: weights).sum = target * weight + target * weights.sum := by
        rw [List.sum_cons, Nat.mul_add]
      _ < source * (floorWeight source target weight + 1) +
          source * ((weights.map (floorWeight source target)).sum + weights.length) :=
        Nat.add_lt_add_of_lt_of_le first rest
      _ = _ := by
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
        ac_rfl

private theorem floor_sum_fits {source target maxTerms : ℕ} (source_pos : 0 < source)
    (capacity : maxTerms * source ≤ target) (weights : List ℕ) (size : weights.length ≤ maxTerms) :
    (weights.map (floorWeight source target)).sum ≤ target ↔ weights.sum ≤ source := by
  constructor
  · intro fits
    by_contra! over
    have nonempty : weights ≠ [] := by
      rintro rfl
      simp at over
    have impossible : target * (source + 1) < target * (source + 1) := by
      calc
        target * (source + 1) ≤ target * weights.sum := Nat.mul_le_mul_left _ over
        _ < source * ((weights.map (floorWeight source target)).sum + weights.length) :=
          mul_lt_floorSum_add_length source_pos target weights nonempty
        _ ≤ source * (target + maxTerms) := Nat.mul_le_mul_left _ (Nat.add_le_add fits size)
        _ = target * source + maxTerms * source := by
          rw [Nat.mul_add, Nat.mul_comm source target, Nat.mul_comm source maxTerms]
        _ ≤ target * source + target := Nat.add_le_add_left capacity _
        _ = target * (source + 1) := by rw [Nat.mul_add, Nat.mul_one]
    exact (Nat.lt_irrefl _) impossible
  · intro fits
    apply Nat.le_of_mul_le_mul_left _ source_pos
    calc
      source * (weights.map (floorWeight source target)).sum ≤ target * weights.sum :=
        floorSum_mul_le source target weights
      _ ≤ target * source := Nat.mul_le_mul_left _ fits
      _ = source * target := Nat.mul_comm _ _

/-- Rounding proportional weights down preserves tests of at most `maxTerms` weights
once the target holds `maxTerms` source capacities. -/
def floor {source target maxTerms : ℕ} (source_pos : 0 < source) (terms_pos : 0 < maxTerms)
    (capacity : maxTerms * source ≤ target) : GuardTransport source target maxTerms where
  weight := floorWeight source target
  weight_valid w positive fits := by
    have source_le : source ≤ target := by
      calc
        source = 1 * source := (Nat.one_mul _).symm
        _ ≤ maxTerms * source := Nat.mul_le_mul_right _ terms_pos
        _ ≤ target := capacity
    have numerator : source ≤ target * w := by
      calc
        source ≤ target * 1 := by simpa only [Nat.mul_one] using source_le
        _ ≤ target * w := Nat.mul_le_mul_left _ positive
    have target_fit := (floor_sum_fits source_pos capacity [w] terms_pos).2 (by simpa using fits)
    exact ⟨(Nat.one_le_div_iff source_pos).2 numerator, by simpa using target_fit⟩
  sum_fits weights size _ := floor_sum_fits source_pos capacity weights size

private theorem scaled_sum (factor : ℕ) (weights : List ℕ) :
    (weights.map (factor * ·)).sum = factor * weights.sum := by
  induction weights with
  | nil => simp
  | cons weight weights ih => simp [Nat.mul_add, ih]

/-- Integer scaling keeps every guard when the target lies between two adjacent scaled loads. -/
def scale {source target maxTerms : ℕ} (factor : ℕ) (positive : 0 < factor)
    (source_fits : factor * source ≤ target) (next_overflows : target < factor * (source + 1)) :
    GuardTransport source target maxTerms where
  weight := (factor * ·)
  weight_valid _ weight_pos fits :=
    ⟨Nat.mul_pos positive weight_pos, (Nat.mul_le_mul_left _ fits).trans source_fits⟩
  sum_fits weights _ _ := by
    rw [scaled_sum]
    constructor
    · intro fits
      by_contra! over
      exact (Nat.not_le.mpr next_overflows) ((Nat.mul_le_mul_left _ over).trans fits)
    · intro fits
      exact (Nat.mul_le_mul_left _ fits).trans source_fits

/-- A target capacity of five admits doubled two-unit weights at every term limit. -/
def two_to_five (maxTerms : ℕ) : GuardTransport 2 5 maxTerms :=
  scale 2 (by decide) (by decide) (by decide)

/-- Three charged terms prevent a uniform transport between these adjacent capacities.
The admissible loads `(1,1,1)` and `(2,2)` force the inadmissible load `(1,2,2)` to fit. -/
theorem no_transport_four_to_five : ¬ Nonempty (GuardTransport 4 5 3) := by
  rintro ⟨transport⟩
  have positive := (transport.weight_valid 1 (by decide) (by decide)).1
  have ones := (transport.sum_fits [1, 1, 1] (by decide) (by simp)).2 (by decide)
  have twos := (transport.sum_fits [2, 2] (by decide) (by simp)).2 (by decide)
  have unfit := (transport.sum_fits [1, 2, 2] (by decide) (by simp)).1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at ones twos unfit
  have contradiction := unfit (by omega)
  omega

end Navier.Film.CapacityTransport
