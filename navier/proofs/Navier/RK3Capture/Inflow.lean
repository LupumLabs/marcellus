import Navier.RK3Capture.GroupReports
import Navier.RK3Capture.CellReports

/-! Wall inputs in Carried::add_inflow_rate. A held side evaluates
a gradient only for positive diffusivity. Prescribed flux always enters. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture.Worker Weighted

namespace Inflow

inductive End (k : Sample) where
  | insulated
  | flux (q : Sample)
  | held (wall : Sample) (gradient : 0 < k.value → Stage → Sample)

variable {k : Sample}

namespace End

def side : End k → Side
  | insulated => .insulated
  | flux q => .flux q.value
  | held wall _ => .held wall.value

def intensity (s : Stage) : End k → ℝ
  | insulated => 0
  | flux q => q.value
  | held _ gradient => if pos : 0 < k.value then k.value * (gradient pos s).value else 0

def product (k g : Sample) : Increment :=
  .triple one k.bits g.bits one_finite k.finite g.finite

theorem product_spec (k g : Sample) :
    Represents (Execution.serial [product k g]) (k.value * g.value) := by
  have h := (Execution.serial_spec [product k g]).represents
    (by rw [List.length_singleton]; decide)
  rw [List.map_singleton, List.sum_singleton] at h
  change Represents _ (realValue one * k.value * g.value) at h
  rwa [one_value, one_mul] at h

def emit (s : Stage) (area : Sample) : End k → List Increment
  | insulated => []
  | flux q => [.triple (weight s) q.bits area.bits (weight_spec s).1 q.finite area.finite]
  | held _ gradient =>
    if pos : 0 < k.value then
      let g := gradient pos s
      [.rescale (weight s) area.bits (weight_spec s).1 area.finite (product_spec k g)
        ((OnGrid.word k.bits).mul (OnGrid.word g.bits))
        (scale_bound _ _ k.finite g.finite) (by decide) (by decide)]
    else []

theorem count (s : Stage) (area : Sample) (e : End k) : (e.emit s area).length ≤ 1 := by
  cases e <;> by_cases h : 0 < k.value <;> simp [emit, h]

theorem charge (s : Stage) (area : Sample) (e : End k) :
    ((e.emit s area).map Increment.value).sum =
      realValue (weight s) * (area.value * e.intensity s) := by
  cases e with
  | insulated => simp [emit, intensity]
  | flux q =>
    simp only [emit, intensity, List.map_singleton, List.sum_singleton, Increment.triple,
      Sample.value]
    ac_rfl
  | held wall gradient =>
    by_cases pos : 0 < k.value
    · simp only [emit, intensity, dif_pos pos, List.map_singleton, List.sum_singleton]
      exact mul_assoc _ _ _
    · simp [emit, intensity, pos]

end End

/-- One area word, computed as `faces * (volume / h)`, shared by both ends. -/
structure Pair (k : Sample) where
  area : Sample
  lower : End k
  upper : End k

abbrev Axis (k : Sample) := Option (Pair k)

def sides : Axis k → Side × Side
  | none => (.insulated, .insulated)
  | some p => (p.lower.side, p.upper.side)

def rate (s : Stage) : Axis k → ℝ
  | none => 0
  | some p => p.area.value * (p.lower.intensity s + p.upper.intensity s)

def axis (s : Stage) : Axis k → List Increment
  | none => []
  | some p => p.lower.emit s p.area ++ p.upper.emit s p.area

theorem axis_count (s : Stage) (a : Axis k) : (axis s a).length ≤ 2 := by
  cases a with
  | none => simp [axis]
  | some p =>
    rw [axis, List.length_append]
    exact Nat.add_le_add (p.lower.count _ _) (p.upper.count _ _)

theorem axis_charge (s : Stage) (a : Axis k) :
    ((axis s a).map Increment.value).sum = realValue (weight s) * rate s a := by
  cases a with
  | none => simp [axis, rate]
  | some p => rw [axis, rate, List.map_append, List.sum_append, End.charge, End.charge,
      mul_add, mul_add]

variable {A : Type} (boundary : A → Axis k) (order : List A)

def stage (s : Stage) : List Increment := order.flatMap fun a => axis s (boundary a)

def steps : List Increment := Stage.ORDER.val.flatMap (stage boundary order)

def run : Result Acc := Execution.serial (steps boundary order)

theorem count : (steps boundary order).length ≤ 6 * order.length := by
  have each (s : Stage) : (stage boundary order s).length ≤ 2 * order.length := by
    induction order with
    | nil => simp [stage]
    | cons a xs ih =>
      rw [stage, List.flatMap_cons, List.length_append, List.length_cons]
      unfold stage at ih
      have := axis_count s (boundary a)
      omega
  simp only [steps, schedule.1, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_nil]
  have h₁ := each .First
  have h₂ := each .Second
  have h₃ := each .Third
  omega

theorem stage_sum (s : Stage) :
    ((stage boundary order s).map Increment.value).sum =
      realValue (weight s) * (order.map fun a => rate s (boundary a)).sum := by
  induction order with
  | nil => simp [stage]
  | cons a xs ih =>
    unfold stage at *
    rw [List.flatMap_cons, List.map_append, List.sum_append, axis_charge, ih,
      List.map_cons, List.sum_cons, mul_add]

variable [Fintype A]

def rates (s : Stage) : ℝ := ∑ a, rate s (boundary a)

/-- Both the serial integrator and the pool caller visit all walls once
per stage. They may choose different orders of the axes. -/
theorem stored (all : order.Perm (Finset.univ : Finset A).toList)
    (size : Fintype.card A < 2^61) :
    Represents (run boundary order) (numerator (rates boundary)) := by
  classical
  have len := all.length_eq
  rw [Finset.length_toList, Finset.card_univ] at len
  have bound := count boundary order
  have cert := (Execution.serial_spec (steps boundary order)).represents (by omega)
  have stageEq (s : Stage) : ((stage boundary order s).map Increment.value).sum =
      realValue (weight s) * rates boundary s := by
    rw [stage_sum, (all.map _).sum_eq, ← List.sum_toFinset _ (Finset.nodup_toList _),
      Finset.toList_toFinset, rates]
  rw [run]
  simpa only [steps, schedule.1, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.map_nil, List.sum_append, List.sum_nil, add_zero, stageEq, weight, one_value, four_value,
    one_mul, numerator, add_assoc] using cert

theorem converted (other : List A) (left : order.Perm (Finset.univ : Finset A).toList)
    (right : other.Perm (Finset.univ : Finset A).toList) (size : Fintype.card A < 2^61)
    (dt : U64) (ht : exponent dt < 2047) :
    let x := integrate (realValue dt) (rates boundary)
    ∃ word, Correct x (Report.productSign (numerator (rates boundary)) dt one) word ∧
      ∀ scratch, Weighted.converted (run boundary order) dt one scratch = ok word ∧
        Weighted.converted (run boundary other) dt one scratch = ok word := by
  obtain ⟨word, correct, both⟩ := paired ht one_finite
    (stored boundary order left size) (stored boundary other right size)
  rw [one_value, one_mul] at correct
  exact ⟨word, correct, both⟩

end Inflow

/-- info: 'Navier.RK3Capture.Inflow.End.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inflow.End.charge

/-- info: 'Navier.RK3Capture.Inflow.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inflow.stored

/-- info: 'Navier.RK3Capture.Inflow.converted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inflow.converted

end
end Navier.RK3Capture
