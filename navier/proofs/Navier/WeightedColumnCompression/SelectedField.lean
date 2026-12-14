import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-! A finite positive-field certificate for response-selected occupation.
Injections are events at their completed outgoing cuts. Each occurrence
keeps its own selected set, including when two blocks had identical data. -/

namespace Navier.WeightedColumnCompression.SelectedField

open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

inductive Event (ι : Type*) where
  | transport (kernel : Matrix ι ι ℚ) (nonnegative : ∀ i j, 0 ≤ kernel i j)
  | completed (selected : Finset ι) (weight : ℚ) (nonnegative : 0 ≤ weight)

def injection (selected : Finset ι) (weight : ℚ) : ι → ℚ :=
  fun i => if i ∈ selected then weight else 0

def Event.advance (event : Event ι) (field : ι → ℚ) : ι → ℚ :=
  match event with
  | .transport kernel _ => kernel *ᵥ field
  | .completed selected weight _ => field + injection selected weight

theorem Event.advance_mono (event : Event ι) : Monotone event.advance := by
  intro lower upper bound
  cases event with
  | transport kernel nonnegative =>
    intro i
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound j) (nonnegative i j)
  | completed selected weight nonnegative =>
    intro i
    exact add_le_add (bound i) le_rfl

theorem Event.advance_nonneg (event : Event ι) {field : ι → ℚ} (nonnegative : 0 ≤ field) :
    0 ≤ event.advance field := by
  cases event with
  | transport kernel positive =>
    intro i
    exact Finset.sum_nonneg fun j _ => mul_nonneg (positive i j) (nonnegative j)
  | completed selected weight positive =>
    intro i
    change 0 ≤ field i + injection selected weight i
    apply add_nonneg (nonnegative i)
    by_cases included : i ∈ selected
    · simpa [injection, included] using positive
    · simp [injection, included]

def run : List (Event ι) → (ι → ℚ) → (ι → ℚ)
  | [], field => field
  | event :: rest, field => run rest (event.advance field)

theorem run_nonneg (events : List (Event ι)) {field : ι → ℚ} (nonnegative : 0 ≤ field) :
    0 ≤ run events field := by
  induction events generalizing field with
  | nil => exact nonnegative
  | cons event rest ih => exact ih (event.advance_nonneg nonnegative)

/-- The second component pairs each injection with its own suffix row. -/
def pullback : List (Event ι) → (ι → ℚ) → (ι → ℚ) × ℚ
  | [], row => (row, 0)
  | .transport kernel _ :: rest, row =>
    let (after, charge) := pullback rest row
    (after ᵥ* kernel, charge)
  | .completed selected weight _ :: rest, row =>
    let (after, charge) := pullback rest row
    (after, charge + weight * ∑ i ∈ selected, after i)

private theorem dot_injection (selected : Finset ι) (weight : ℚ) (row : ι → ℚ) :
    row ⬝ᵥ injection selected weight = weight * ∑ i ∈ selected, row i := by
  unfold dotProduct
  rw [Finset.mul_sum]
  calc
    ∑ i, row i * injection selected weight i =
        ∑ i ∈ selected, row i * injection selected weight i :=
      (Finset.sum_subset (Finset.subset_univ selected) (fun i _ outside => by
        simp [injection, outside])).symm
    _ = _ := Finset.sum_congr rfl fun i inside => by simp [injection, inside, mul_comm]

theorem dot_run (events : List (Event ι)) (row field : ι → ℚ) :
    row ⬝ᵥ run events field = (pullback events row).1 ⬝ᵥ field + (pullback events row).2 := by
  induction events generalizing field with
  | nil => simp [run, pullback]
  | cons event rest ih =>
    cases event with
    | transport kernel nonnegative =>
      simp only [run, Event.advance, pullback]
      rw [ih, Matrix.dotProduct_mulVec]
    | completed selected weight nonnegative =>
      simp only [run, Event.advance, pullback]
      rw [ih, dotProduct_add, dot_injection]
      cases pullback rest row
      simp only
      ring

/-- The aggregate is one forward field evaluated at the exact query prefix. -/
theorem occupation_eq (events : List (Event ι)) (row : ι → ℚ) :
    row ⬝ᵥ run events 0 = (pullback events row).2 := by
  rw [dot_run, dotProduct_zero, zero_add]

inductive Supersolution : List (Event ι) → (ι → ℚ) → (ι → ℚ) → Prop
  | terminal {field upper} (bound : field ≤ upper) : Supersolution [] field upper
  | step {event rest before after upper}
      (bound : event.advance before ≤ after) (tail : Supersolution rest after upper) :
      Supersolution (event :: rest) before upper

private theorem run_mono (events : List (Event ι)) : Monotone (run events) := by
  induction events with
  | nil => exact monotone_id
  | cons event rest ih => exact ih.comp event.advance_mono

theorem Supersolution.run_le {events : List (Event ι)} {field upper : ι → ℚ}
    (cert : Supersolution events field upper) : run events field ≤ upper := by
  induction cert with
  | terminal bound => exact bound
  | @step event rest before after upper bound tail ih =>
    exact ((run_mono rest) bound).trans ih

theorem occupation_le_of_supersolution (events : List (Event ι)) (row start upper : ι → ℚ)
    (nonnegative : ∀ i, 0 ≤ row i) (initial : 0 ≤ start)
    (enclosure : Supersolution events start upper) :
    (pullback events row).2 ≤ row ⬝ᵥ upper := by
  rw [← occupation_eq]
  have bound := ((run_mono events) initial).trans enclosure.run_le
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (nonnegative i)

omit [DecidableEq ι] in
/-- Inside an affine window the row and the injection prefix stay fixed. -/
theorem partial_readout_le (row start finish : ι → ℚ) {fraction : ℚ}
    (nonnegative : 0 ≤ fraction) (fits : fraction ≤ 1) :
    row ⬝ᵥ ((1 - fraction) • start + fraction • finish) ≤
      max (row ⬝ᵥ start) (row ⬝ᵥ finish) := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  let upper := max (row ⬝ᵥ start) (row ⬝ᵥ finish)
  calc
    _ ≤ (1 - fraction) * upper + fraction * upper := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr fits))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) nonnegative)
    _ = upper := by ring

section Controls

private def swap : Event (Fin 2) :=
  .transport (fun i j => if i = j then 0 else 1)
    (by intro i j; by_cases same : i = j <;> simp [same])

private def selectFirst : Event (Fin 2) := .completed {0} 1 zero_le_one

/-- The incoming trace has no block contribution. The outgoing trace
injects after the remap, where the same label denotes the outgoing node. -/
theorem completed_cut_order :
    ((![1, 0] : Fin 2 → ℚ) ⬝ᵥ run [] 0) = 0 ∧
    ((![1, 0] : Fin 2 → ℚ) ⬝ᵥ run [swap, selectFirst] 0) = 1 ∧
    ((![1, 0] : Fin 2 → ℚ) ⬝ᵥ run [selectFirst, swap] 0) = 0 := by
  decide +kernel

theorem same_selection_at_distinct_cuts :
    ((![1, 1] : Fin 2 → ℚ) ⬝ᵥ run [selectFirst, swap, selectFirst] 0) = 2 := by
  decide +kernel

end Controls

end Navier.WeightedColumnCompression.SelectedField
