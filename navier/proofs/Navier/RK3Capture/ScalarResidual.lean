import Navier.RK3Capture.SampleWord
import Navier.RK3Capture.UpdateDrift
import Navier.RK3Capture.InflowBalance

/-! The scalar mass residual with per-instruction RK3 error and signed spatial discrepancies. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Weighted

namespace Report

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
  (w : Walls m) {k : Sample} (dt volume : Sample) (x : Binary64.Field C)
  (q : C → ℝ) (boundary : A → Inflow.Axis k) (u : Stage → A → C → ℝ)

/-- The transport kernel adds its sampled rates. The reporter subtracts
inflow evaluated via the measured area and held gradients. -/
def spatialError : ℝ :=
  volume.value * integrate dt.value (fun s =>
    ∑ i, rateError x.step w (Inflow.sides ∘ boundary) k.value q u s i) -
  integrate dt.value (Inflow.evaluation w volume.value x.step boundary)

def measurementCost : ℝ :=
  entryBounds dt volume x.step q boundary +
    |volume.value| * ∑ i, Step.driftCost (x.charge dt.bits) i

variable {dt volume x q boundary} {r : Words}

theorem Mass.finite {z : C → U64} {word : U64}
    (h : Mass volume (fun i => realValue (z i)) word) (i : C) : exponent (z i) < 2047 := by
  cases h with
  | initial samples words | final samples words =>
    exact Sample.finite_of_value (s := samples i) (words i)

theorem Recorded.rounded (h : Recorded dt volume x.step q boundary r) :
    ∃ word, Correct (remainder r) (decide (remainder r < 0)) word ∧
      ∀ scratch, report (serial (terms r)).run scratch = ok word := by
  obtain ⟨win, data, call, valid, eq⟩ := stored_residual r h.finite
  obtain ⟨word, correct, runs⟩ := same_total call call valid eq
  exact ⟨word, correct, fun buf => (runs buf).1⟩

variable (hk : 0 ≤ k.value) (h : Recorded dt volume x.step q boundary r)
  (run : x.Scalar dt.bits)

include hk h run

/-- The last mass measurement witnesses finite output cells even
when the initial scratch is nonfinite. -/
theorem measured :
    |remainder r - spatialError w dt volume x q boundary u| ≤
      measurementCost dt volume x q boundary := by
  have charges := (run.bounded (Mass.finite (z := x.after) h.after)).mass
  have entries := conversions dt volume x.step q boundary r w hk h
  have eq : remainder r =
      transportError x.step dt.value w (Inflow.sides ∘ boundary) k.value q u volume.value +
      reportingError r w x.step dt.value volume.value (Inflow.sides ∘ boundary) k.value q := by
    rw [← mass_decomposition, remainder, reportingError]
    ring
  rw [eq, spatialError, transportError,
    show ∀ a b c d e : ℝ, a * (b + c) + d - (a * b - e) = d + e + a * c by intros; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add entries (mul_le_mul_of_nonneg_left charges (abs_nonneg _))

theorem scalar_error {word : U64} {scratch : Storage}
    (actual : report (serial (terms r)).run scratch = ok word)
    (finite : exponent word < 2047) :
    |realValue word - spatialError w dt volume x q boundary u| ≤
      errorBound (remainder r) + measurementCost dt volume x q boundary := by
  obtain ⟨out, correct, reads⟩ := h.rounded
  obtain rfl := Result.ok.inj ((reads scratch).symm.trans actual)
  exact (abs_sub_le _ (remainder r) _).trans (add_le_add (correct.error finite)
    (measured w u hk h run))

/-- A sufficient overflow check before the final residual conversion,
independent of the scratch contents used to read the signed sum. -/
theorem finite_scalar (room : |spatialError w dt volume x q boundary u| +
    measurementCost dt volume x q boundary < ExactRoundCapture.overflow) :
    ∃ word : U64, exponent word < 2047 ∧
      (∀ scratch, report (serial (terms r)).run scratch = ok word) ∧
      |realValue word - spatialError w dt volume x q boundary u| ≤
        errorBound (remainder r) + measurementCost dt volume x q boundary := by
  obtain ⟨word, correct, reads⟩ := h.rounded
  have enough := (abs_sub_abs_le_abs_sub _ _).trans (measured w u hk h run)
  have finite := correct.finite.mpr ((sub_le_iff_le_add'.mp enough).trans_lt room)
  exact ⟨word, finite, reads, scalar_error w u hk h run (reads zeroWords) finite⟩

end Report

/-- info: 'Navier.RK3Capture.Report.Mass.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.Mass.finite

/-- info: 'Navier.RK3Capture.Report.Recorded.rounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.Recorded.rounded

/-- info: 'Navier.RK3Capture.Report.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.measured

/-- info: 'Navier.RK3Capture.Report.scalar_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.scalar_error

/-- info: 'Navier.RK3Capture.Report.finite_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.finite_scalar

end
end Navier.RK3Capture
