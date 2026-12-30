import Navier.RK3Capture.Residual
import Navier.ExactSumCapture.FaceTerms

/-! The finite words sampled by `Carried::set_source` and subtracted
by `ScalarLedger::residual`. Follow the captured additions up to the
operand of the final conversion. -/

namespace Navier.RK3Capture

open Finset NavierRK3Capture rk3 Navier.StaggeredCapture
open Navier.ExactSumCapture Navier.ExactSumCapture.Worker
open Aeneas Aeneas.Std Result
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

variable {C : Type} [Fintype C]

/-- Each cell is visited once. The list may be in any order. -/
theorem cell_integral (x : C → U64) (finite : ∀ i, exponent (x i) < 2047)
    (visits : List C) (all : visits.Perm (univ : Finset C).toList)
    (size : visits.length < 2^64) (dt volume : ℝ) :
    ∃ window a, (serial (visits.map x)).run = ok (window, a) ∧ Valid a window ∧
      ((stored a window : ℝ) / 2^4352) * dt * volume =
        dt * volume * ∑ i, realValue (x i) := by
  classical
  have hf : FiniteInputs (visits.map x) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact finite i
  have count : (visits.map x).length < 2^192 := by
    rw [List.length_map]
    exact lt_trans size (by decide)
  obtain ⟨window, a, run, valid, exactSum⟩ :=
    serial_exact _ hf (finite_capacity _ hf count)
  refine ⟨window, a, run, valid, ?_⟩
  rw [exactSum, List.map_map, (all.map (realValue ∘ x)).sum_eq,
    ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  simp only [Function.comp_apply]
  ring

namespace Report

structure Words where
  before : U64
  after : U64
  inflow : U64
  source : U64

variable (r : Words)

def Finite : Prop :=
  exponent r.before < 2047 ∧ exponent r.after < 2047 ∧
    exponent r.inflow < 2047 ∧ exponent r.source < 2047

def terms : List U64 := [r.after, negated r.before, negated r.inflow, negated r.source]

def remainder : ℝ :=
  realValue r.after - realValue r.before - realValue r.inflow - realValue r.source

theorem stored_residual (hf : Finite r) :
    ∃ window a, (serial (terms r)).run = ok (window, a) ∧ Valid a window ∧
      (stored a window : ℝ) / 2^4352 = remainder r := by
  obtain ⟨hb, ha, hi, hs⟩ := hf
  have finite : FiniteInputs (terms r) := by
    intro x hx
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · rwa [(negated_spec _).1]
    · rwa [(negated_spec _).1]
    · rwa [(negated_spec _).1]
  have count : (terms r).length < 2^192 := by
    change 4 < 2^192
    decide
  obtain ⟨window, a, run, valid, exactSum⟩ :=
    serial_exact _ finite (finite_capacity _ finite count)
  refine ⟨window, a, run, valid, ?_⟩
  rw [exactSum]
  simp only [terms, remainder, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    (negated_spec _).2]
  ring

variable {A : Type} [Fintype A] {m : Mesh A C} (w : Walls m) (c : Step C) (dt volume : ℝ)
  (sides : A → Side × Side) (k : ℝ) (q : C → ℝ) (u : Stage → A → C → ℝ)

/-- All differences are measured against the same stage samples.
The inflow error includes evaluation of the wall rates. -/
def reportingError : ℝ :=
  (realValue r.after - volume * ∑ i, c.after i) -
  (realValue r.before - volume * ∑ i, c.sample .First i) -
  (realValue r.inflow - volume * integrate dt (wallMass c w sides k)) -
  (realValue r.source - dt * volume * ∑ i, q i)

/-- Cancellation in the residual adds no intermediate rounding error.
Only the conversion of this signed result remains. -/
theorem decomposition (hf : Finite r) :
    ∃ window a, (serial (terms r)).run = ok (window, a) ∧ Valid a window ∧
      (stored a window : ℝ) / 2^4352 =
        transportError c dt w sides k q u volume + reportingError r w c dt volume sides k q := by
  obtain ⟨window, a, run, valid, h⟩ := stored_residual r hf
  refine ⟨window, a, run, valid, ?_⟩
  rw [h, ← mass_decomposition, reportingError, remainder]
  ring

/-- An exact stage evolution leaves the discrepancies in the four
reported integrals, which are rounded independently. -/
theorem exact_step (hf : Finite r) (step : c.Follows dt)
    (rate : ∀ s, c.rate s = w.sourced sides k (u s) (c.sample s) q) :
    ∃ window a, (serial (terms r)).run = ok (window, a) ∧ Valid a window ∧
      (stored a window : ℝ) / 2^4352 = reportingError r w c dt volume sides k q := by
  have h := decomposition r w c dt volume sides k q u hf
  rwa [transport_error_zero c dt w sides k q u volume step rate, zero_add] at h

end Report

/-- info: 'Navier.RK3Capture.cell_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_integral

/-- info: 'Navier.RK3Capture.Report.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.decomposition

/-- info: 'Navier.RK3Capture.Report.exact_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.exact_step

end
end Navier.RK3Capture
