import Navier.RK3Capture.CellWorkers
import Navier.RK3Capture.WeightWords

/-! Mass, fixed source, and the final residual in the scalar ledger. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset
open Navier.ExactSumCapture.Report (Scratch productSign scaled same_scaled)

variable {C : Type} [Fintype C]

/-- Last-stage samples pass through the exact worker merge and the same
multiplication by cell volume, even for a cancelling integral. -/
theorem Dispatch.after {slabs workers : List (List C)} (d : Dispatch slabs workers)
    (x : C → U64) (finite : ∀ i, exponent (x i) < 2047)
    (all : slabs.flatten.Perm (univ : Finset C).toList)
    (size : slabs.flatten.length < 2^64) (volume : U64) (hv : exponent volume < 2047) :
    ∃ word, Correct (realValue volume * ∑ i, realValue (x i))
        (productSign (∑ i, realValue (x i)) volume Weighted.one) word ∧
      ∀ scratch, scaled (serial (slabs.flatten.map x)).run volume Weighted.one 1#u32 scratch =
          ok word ∧
        scaled (batched (workers.map (List.map x))).run volume Weighted.one 1#u32 scratch =
          ok word := by
  obtain ⟨win, data, left, right, good, eq⟩ := d.integral x finite all size 1
  rw [mul_one, one_mul] at eq
  obtain ⟨word, correct, both⟩ :=
    same_scaled left right good eq volume Weighted.one 1#u32 hv Weighted.one_finite (by decide)
  rw [Weighted.one_value, mul_one, show (1#u32).val = 1 by rfl, Nat.cast_one, div_one,
    mul_comm] at correct
  exact ⟨word, correct, both⟩

/-- The fixed source uses one time and volume scaling over all cells. -/
theorem source_report (q : C → U64) (finite : ∀ i, exponent (q i) < 2047)
    (visits : List C) (all : visits.Perm (univ : Finset C).toList)
    (size : visits.length < 2^64) (dt volume : U64) (ht : exponent dt < 2047)
    (hv : exponent volume < 2047) :
    ∃ word, Correct (realValue dt * realValue volume * ∑ i, realValue (q i))
        (productSign (∑ i, realValue (q i)) dt volume) word ∧
      ∀ scratch, scaled (serial (visits.map q)).run dt volume 1#u32 scratch = ok word := by
  obtain ⟨win, data, call, good, eq⟩ := cell_integral q finite visits all size 1 1
  simp only [mul_one, one_mul] at eq
  obtain ⟨word, correct, runs⟩ :=
    same_scaled call call good eq dt volume 1#u32 ht hv (by decide)
  rw [show (1#u32).val = 1 by rfl, Nat.cast_one, div_one, mul_assoc, mul_comm] at correct
  exact ⟨word, correct, fun scratch => (runs scratch).1⟩

namespace Report

variable {A : Type} [Fintype A] {m : Mesh A C} (r : Words)
variable (w : Walls m) (c : Step C) (dt volume : ℝ)
variable (sides : A → Side × Side) (k : ℝ) (q : C → ℝ) (u : Stage → A → C → ℝ)

/-- The four-term residual rounds the signed transport and reporting
errors once. Large partial sums may cancel before conversion. -/
theorem residual (hf : Finite r) :
    let x := transportError c dt w sides k q u volume + reportingError r w c dt volume sides k q
    ∃ word, Correct x (decide (x < 0)) word ∧
      ∀ scratch, report (serial (terms r)).run scratch = ok word := by
  obtain ⟨win, data, run, valid, value⟩ := decomposition r w c dt volume sides k q u hf
  obtain ⟨word, correct, runs⟩ := same_total run run valid value
  exact ⟨word, correct, fun scratch => (runs scratch).1⟩

/-- Distance to transport error alone, including both the independently
rounded ledger entries and one final conversion of their residual. -/
theorem residual_error (hf : Finite r) (word : U64)
    (actual : report (serial (terms r)).run zeroWords = ok word)
    (finite : exponent word < 2047) :
    |realValue word - transportError c dt w sides k q u volume| ≤
      errorBound (remainder r) + |reportingError r w c dt volume sides k q| := by
  obtain ⟨result, correct, runs⟩ := residual r w c dt volume sides k q u hf
  obtain rfl := Result.ok.inj ((runs zeroWords).symm.trans actual)
  have identity : remainder r = transportError c dt w sides k q u volume +
      reportingError r w c dt volume sides k q := by
    rw [← mass_decomposition, remainder, reportingError]
    ring
  rw [identity]
  refine (abs_sub_le _ _ _).trans (add_le_add (correct.error finite) ?_)
  rw [add_sub_cancel_left]

end Report

/-- info: 'Navier.RK3Capture.Dispatch.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dispatch.after

/-- info: 'Navier.RK3Capture.source_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_report

/-- info: 'Navier.RK3Capture.Report.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.residual

/-- info: 'Navier.RK3Capture.Report.residual_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.residual_error

end
end Navier.RK3Capture
