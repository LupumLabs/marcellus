import Navier.RK3Capture.Wide
import Navier.WideCapture.Finite

/-! From raw finite normalization inputs to either energy-rate report. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open NavierWideCapture

namespace Weighted

/-- The input to the last Wide::new on a rate. The significand already
includes the rounding of the preceding floating-point operation. -/
structure Shifted where
  sample : Sample
  shift : I64

namespace Shifted

def finite (x : Shifted) := WideCapture.Admitted x.sample.bits x.shift

def value (x : Shifted) := WideCapture.stored x.sample.bits x.shift

def builds (x : Shifted) (w : Wide) : Prop :=
  normalize.split x.sample.bits x.shift = ok (w.digits, w.power)

theorem finite_iff (x : Shifted) : x.finite ↔ ∃ w, x.builds w := by
  constructor
  · intro h
    obtain ⟨⟨y, p⟩, call, norm, _⟩ := spec_imp_exists
      (WideCapture.finite_spec _ _ x.sample.finite h)
    exact ⟨⟨y, p, norm⟩, call⟩
  · rintro ⟨w, call⟩
    apply (WideCapture.finite_iff x.sample.finite call).mp
    rcases w.normal with zero | nonzero <;> omega

theorem measured {x : Shifted} {w : Wide} (run : x.builds w) :
    negative w.digits = negative x.sample.bits ∧ w.value = x.value := by
  have proof := WideCapture.finite_spec _ _ x.sample.finite (x.finite_iff.mpr ⟨w, run⟩)
  rw [builds] at run
  rw [run, spec_ok] at proof
  exact proof.2

/-- From the three captured normalizations to the single weighted
conversion. The time step and all three inputs may include signed zero. -/
theorem report (r : Stage → Shifted) (dt : Sample) (h : ∀ s, (r s).finite) :
    ∃ (w : Stage → Wide) (word : U64), (∀ s, (r s).builds (w s)) ∧
      Correct (integrate dt.value (fun s => (r s).value)) (Wide.sign w dt) word ∧
      ∀ buf, Wide.read w dt buf = ok word := by
  choose w calls using fun s => (r s).finite_iff.mp (h s)
  have values : Wide.values w = fun s => (r s).value :=
    funext fun s => (measured (calls s)).2
  obtain ⟨word, correct, runs⟩ := Wide.report w dt
  rw [values] at correct
  exact ⟨w, word, calls, correct, runs⟩

/-- No saturation term remains in the interior or at either endpoint. -/
theorem value_eq (x : Shifted) (h : WideCapture.InRange x.sample.bits x.shift) :
    x.value = x.sample.value * 2^x.shift.val := by
  rcases h with zero | range
  · have eq : x.sample.value = 0 := by
      rw [Sample.value, Navier.ExactRoundCapture.value_eq, zero]
      simp [Navier.ExactRoundCapture.signedBy]
    unfold value WideCapture.stored
    rw [eq, zero_mul, ← Sample.value, eq, zero_mul, ite_self]
  · rw [value, WideCapture.stored, if_neg (not_lt.mpr range.1)]
    rfl

end Shifted
end Weighted

/-- info: 'Navier.RK3Capture.Weighted.Shifted.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Shifted.finite_iff

/-- info: 'Navier.RK3Capture.Weighted.Shifted.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Shifted.measured

/-- info: 'Navier.RK3Capture.Weighted.Shifted.report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Shifted.report

/-- info: 'Navier.RK3Capture.Weighted.Shifted.value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Shifted.value_eq

end
end Navier.RK3Capture
