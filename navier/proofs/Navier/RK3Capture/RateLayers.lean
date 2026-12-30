import Navier.RK3Capture.RateFactors

/-! Ordered row and layer reductions for the two channels of EnergyRatesSum. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted (Sample)
open Navier.WideCapture.Row (Form)

namespace Viscous

abbrev Line := List Segment
abbrev Layer := List Line

def lineVisits (row : Line) := row.flatMap Segment.visits

def layerVisits (rows : Layer) := rows.flatMap lineVisits

def visits (layers : List Layer) := layers.flatMap layerVisits

def total (nu : ℝ) (form : Form) (xs : List Visit) := (xs.map (Visit.price nu form)).sum

theorem total_chunks {α : Type} (nu : ℝ) (form : Form) (f : α → List Visit) (xs : List α) :
    total nu form (xs.flatMap f) = (xs.map fun x => total nu form (f x)).sum := by
  unfold total
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

/-- Every segment is charged for losses. Only moving no-slip walls
have `Some(push)` in the signed accumulation. -/
def active (form : Form) (s : Segment) := decide (s.kind.values.weight form ≠ 0)

theorem active_squares (s : Segment) : active .squares s = true := by
  unfold active
  cases s.kind <;> norm_num [Kind.values, Kind.weight]

theorem active_rise (s : Segment) :
    active .rise s = true ↔ ∃ w : Sample, s.kind = .tangent (some w) ∧ w.value ≠ 0 := by
  unfold active
  cases s.kind with
  | tangent w => cases w <;> simp [Kind.values, Kind.weight]
  | _ => simp [Kind.values, Kind.weight]

private theorem active_sum (nu : ℝ) (form : Form) (row : Line) :
    total nu form (lineVisits row) =
      ((row.filter (active form)).map (Segment.amount nu form)).sum := by
  rw [lineVisits, total_chunks]
  change (row.map (Segment.amount nu form)).sum = _
  induction row with
  | nil => rfl
  | cons s xs ih =>
    by_cases yes : active form s = true
    · simp [yes, ih]
    have skip : s.kind.values.weight form = 0 := by simpa [active] using yes
    have zero : Segment.amount nu form s = 0 := by rw [Segment.amount_eq, skip, mul_zero, zero_mul]
    simp [yes, zero, ih]

/-- The row sums each start at zero. Only the layer sum is multiplied
by cell volume, before the first-axis loop in `sum_stage_rates`.
At zero viscosity `Equations::account` emits a zero for each layer
without visiting rows or multiplying by the volume. -/
def LineRun (nu : Sample) (form : Form) (row : Line) (out : Estimate) : Prop :=
  Sum (Segment.Weighted nu form) (row.filter (active form)) out

def LayerRun (nu volume : Sample) (form : Form) (rows : Layer) (out : Estimate) : Prop :=
  if nu.value = 0 then rows = [] ∧ out = Estimate.zero
  else ∃ subtotal, Sum (LineRun nu form) rows subtotal ∧ subtotal.Scale volume out

def ReducedStage (nu volume : Sample) (form : Form) (layers : List Layer) (out : Estimate) : Prop :=
  Sum (LayerRun nu volume form) layers out

variable {nu volume : Sample} {form : Form} {out : Estimate} {layers : List Layer}

theorem LineRun.close {row : Line} (h : LineRun nu form row out) :
    out.Close (total nu.value form (lineVisits row)) := by
  rw [active_sum]
  exact Sum.close h _ Segment.Weighted.close

theorem LayerRun.close {rows : Layer} (h : LayerRun nu volume form rows out) :
    out.Close (volume.value * total nu.value form (layerVisits rows)) := by
  unfold LayerRun at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h
    simpa [total, layerVisits] using Estimate.zero_close
  obtain ⟨_, run, scale⟩ := h
  rw [layerVisits, total_chunks, mul_comm]
  exact scale.close (Sum.close run _ LineRun.close)

/-- Each rounding charge is computed from the actual inputs to that
operation. Flattening the visit list is only for the real-valued target. -/
theorem ReducedStage.close (h : ReducedStage nu volume form layers out) :
    out.Close (volume.value * total nu.value form (visits layers)) := by
  rw [visits, total_chunks]
  have distribute : volume.value * (layers.map fun l => total nu.value form (layerVisits l)).sum =
      (layers.map fun l => volume.value * total nu.value form (layerVisits l)).sum := by
    clear h
    induction layers with
    | nil => simp
    | cons l ls ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
  rw [distribute]
  exact Sum.close h _ LayerRun.close

theorem ReducedStage.nonneg (h : ReducedStage nu volume .squares layers out)
    (viscosity : 0 ≤ nu.value) (vol : 0 ≤ volume.value) : 0 ≤ out.out.value := by
  apply Sum.nonneg h
  intro _ _ layer
  unfold LayerRun at layer
  split at layer
  · rw [layer.2]
    exact Estimate.zero_nonneg
  obtain ⟨_, lines, scale⟩ := layer
  apply scale.nonneg _ vol
  apply Sum.nonneg lines
  intro _ _ row
  exact Sum.nonneg row (fun segment => segment.nonneg viscosity)

end Viscous

/-- info: 'Navier.RK3Capture.Viscous.active_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.active_squares

/-- info: 'Navier.RK3Capture.Viscous.active_rise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.active_rise

/-- info: 'Navier.RK3Capture.Viscous.ReducedStage.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.ReducedStage.close

/-- info: 'Navier.RK3Capture.Viscous.ReducedStage.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.ReducedStage.nonneg

end
end Navier.RK3Capture
