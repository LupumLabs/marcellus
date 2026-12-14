import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic

/-! Exact positive evidence in the original supported two-leg model. -/

namespace Navier.CarrierOccupancy

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- The labels are the cells between successive cuts of the unit interval. -/
structure Partition (n : ℕ) where
  cut : Fin (n + 1) → ℚ
  zero : cut 0 = 0
  one : cut (Fin.last n) = 1
  ordered : StrictMono cut

def Partition.Overlaps {n m : ℕ} (origin : Partition n) (destination : Partition m)
    (j : Fin n) (i : Fin m) : Prop :=
  max (origin.cut j.castSucc) (destination.cut i.castSucc) <
    min (origin.cut j.succ) (destination.cut i.succ)

instance {n m : ℕ} (origin : Partition n) (destination : Partition m) (j : Fin n) (i : Fin m) :
    Decidable (origin.Overlaps destination j i) := by
  unfold Partition.Overlaps
  infer_instance

structure Amount (α : Type*) where
  actual : α
  reference : α

def Amount.ofRat {α : Type*} [RatCast α] (q : Amount ℚ) : Amount α :=
  ⟨q.actual, q.reference⟩

def Amount.carrier {α : Type*} [Add α] (a : Amount α) : α := a.actual + a.reference

/-- Target rows share one matrix for both fields. All source columns are normalized. -/
structure SupportedTransfer {α : Type*} [Semiring α] [LE α] {n m : ℕ}
    (origin : Partition n) (destination : Partition m) (source : Fin n → Amount α)
    (target : Fin m → Amount α) (weight : Fin m → Fin n → α) : Prop where
  nonnegative : ∀ i j, 0 ≤ weight i j
  support : ∀ i j, ¬origin.Overlaps destination j i → weight i j = 0
  normalized : ∀ j, ∑ i, weight i j = 1
  actual : ∀ i, ∑ j, weight i j * (source j).actual = (target i).actual
  reference : ∀ i, ∑ j, weight i j * (source j).reference = (target i).reference

instance {α : Type*} [Semiring α] [LE α] [DecidableLE α] [DecidableEq α] {n m : ℕ}
    (origin : Partition n) (destination : Partition m) (source : Fin n → Amount α)
    (target : Fin m → Amount α) (weight : Fin m → Fin n → α) :
    Decidable (SupportedTransfer origin destination source target weight) :=
  decidable_of_iff
    ((∀ i j, 0 ≤ weight i j) ∧ (∀ i j, ¬origin.Overlaps destination j i → weight i j = 0) ∧
      (∀ j, ∑ i, weight i j = 1) ∧
      (∀ i, ∑ j, weight i j * (source j).actual = (target i).actual) ∧
      (∀ i, ∑ j, weight i j * (source j).reference = (target i).reference))
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩,
      fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem SupportedTransfer.ofRat {n m : ℕ} {origin : Partition n} {destination : Partition m}
    {source : Fin n → Amount ℚ} {target : Fin m → Amount ℚ} {weight : Fin m → Fin n → ℚ}
    (h : SupportedTransfer origin destination source target weight) :
    SupportedTransfer origin destination (fun j => (source j).ofRat) (fun i => (target i).ofRat)
      (fun i j => (weight i j : ℝ)) := by
  constructor
  · intro i j
    exact_mod_cast h.nonnegative i j
  · intro i j hij
    exact_mod_cast h.support i j hij
  · intro j
    exact_mod_cast h.normalized j
  · intro i
    change ∑ j, (weight i j : ℝ) * ((source j).actual : ℝ) = ((target i).actual : ℝ)
    exact_mod_cast h.actual i
  · intro i
    change ∑ j, (weight i j : ℝ) * ((source j).reference : ℝ) = ((target i).reference : ℝ)
    exact_mod_cast h.reference i

/-- Geometry and endpoint assumptions admitted before witness replay. -/
structure Problem (n m p : ℕ) where
  old : Partition n
  middle : Partition m
  target : Partition p
  source : Fin n → Amount ℚ
  sink : Fin p → Amount ℚ
  source_nonnegative : ∀ j, 0 ≤ (source j).actual ∧ 0 ≤ (source j).reference
  sink_nonnegative : ∀ i, 0 ≤ (sink i).actual ∧ 0 ≤ (sink i).reference
  actual_total : ∑ j, (source j).actual = ∑ i, (sink i).actual
  reference_total : ∑ j, (source j).reference = ∑ i, (sink i).reference
  carrier_positive : 0 < ∑ j, (source j).carrier

/-- Both legs refer to a single labeled middle state. -/
structure Certificate (α : Type*) (n m p : ℕ) where
  first : Fin m → Fin n → α
  second : Fin p → Fin m → α
  middle : Fin m → Amount α

def Certificate.occupancy {α : Type*} [Add α] [Zero α] [LinearOrder α] {n m p : ℕ}
    (c : Certificate α n m p) : ℕ :=
  (Finset.univ.filter fun i => 0 < (c.middle i).carrier).card

def Certificate.Valid {α : Type*} [Semiring α] [LinearOrder α] [RatCast α] {n m p : ℕ}
    (c : Certificate α n m p) (P : Problem n m p) (cap : ℕ) : Prop :=
  SupportedTransfer P.old P.middle (fun j => (P.source j).ofRat) c.middle c.first ∧
    SupportedTransfer P.middle P.target c.middle (fun i => (P.sink i).ofRat) c.second ∧
    (∀ i, 0 ≤ (c.middle i).actual ∧ 0 ≤ (c.middle i).reference) ∧ c.occupancy ≤ cap

def Certificate.toReal {n m p : ℕ} (c : Certificate ℚ n m p) : Certificate ℝ n m p :=
  ⟨fun i j => c.first i j, fun i j => c.second i j, fun i => (c.middle i).ofRat⟩

theorem Certificate.occupancy_toReal {n m p : ℕ} (c : Certificate ℚ n m p) :
    c.toReal.occupancy = c.occupancy := by
  unfold occupancy
  congr 1
  ext i
  simp [toReal, Amount.ofRat, Amount.carrier, ← Rat.cast_add]

theorem Certificate.Valid.toReal {n m p cap : ℕ} {P : Problem n m p}
    {c : Certificate ℚ n m p} (h : c.Valid P cap) : c.toReal.Valid P cap := by
  obtain ⟨first, second, mid, used⟩ := h
  refine ⟨first.ofRat, second.ofRat, ?_, c.occupancy_toReal ▸ used⟩
  intro i
  exact ⟨Rat.cast_nonneg.mpr (mid i).1, Rat.cast_nonneg.mpr (mid i).2⟩

private instance {n m p : ℕ} (P : Problem n m p) (cap : ℕ) (c : Certificate ℚ n m p) :
    Decidable (c.Valid P cap) := by
  unfold Certificate.Valid
  infer_instance

/-- Dense exact replay gives evidence for a feasible cap. -/
def Problem.checkPositive {n m p : ℕ} (P : Problem n m p) (cap : ℕ)
    (c : Certificate ℚ n m p) : Bool :=
  decide (c.Valid P cap)

theorem Problem.checkPositive_iff {n m p : ℕ} (P : Problem n m p) (cap : ℕ)
    (c : Certificate ℚ n m p) : P.checkPositive cap c = true ↔ c.Valid P cap := by
  unfold checkPositive
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem Problem.checkPositive_sound {n m p : ℕ} {P : Problem n m p} {cap : ℕ}
    {c : Certificate ℚ n m p} (h : P.checkPositive cap c = true) : c.toReal.Valid P cap :=
  ((P.checkPositive_iff cap c).mp h).toReal

end Navier.CarrierOccupancy
