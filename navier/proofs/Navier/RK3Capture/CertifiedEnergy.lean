import Navier.RK3Capture.RateReports

/-! EnergyLedger::residual with measured stage reductions and explicit rounding bounds. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted Kinetic

namespace EnergyWord

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
  {nu volume : Sample} (v : A → Step C) (f : Stage → A → C → ℝ)
  (dt : Sample) (t : Reduction nu volume)

/-- Error incurred measuring the five ledger entries. The last rounding
of their signed sum is charged separately. -/
def diagnosticBound : ℝ :=
  kineticBounds v volume + integrate |dt.value| t.charge + conversions v f dt volume t.rates

variable [DecidableEq A] {w : Walls m} {ends : Ends A} {v f dt t} {r : EnergyWord}
  (p : Stage → C → ℝ) (h : Recorded v f dt volume t.rates r) (obs : t.Observed w ends v)
include h obs

theorem measurement :
    |r.remainder - (defectEnergy v dt.value volume.value +
        perturbation w ends nu.value v p f dt.value volume.value)| ≤ diagnosticBound v f dt t := by
  rw [decomposition w ends _ v p f dt volume t.rates r obs.closed,
    show ∀ a b c d : ℝ, a + b + c + d - a = b + c + d by intros; ring]
  apply (abs_add_le _ _).trans
  exact add_le_add ((abs_add_le _ _).trans
    (add_le_add h.kinetic_bound (obs.integrated dt.value))) h.bound

/-- Relative to the time defect plus the signed update, pressure and
rate perturbations, all remaining terms are local rounding allowances. -/
theorem measured_error {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    |realValue word - (defectEnergy v dt.value volume.value +
        perturbation w ends nu.value v p f dt.value volume.value)| ≤
      errorBound r.remainder + diagnosticBound v f dt t :=
  (abs_sub_le _ r.remainder _).trans
    (add_le_add ((r.observed actual).correct.error finite) (measurement p h obs))

/-- The stage reduction discrepancy in `ledger_error` is now bounded
from the common traversal. No exact energy-rate hypothesis is needed. -/
theorem certified_error {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    |realValue word - defectEnergy v dt.value volume.value| ≤
      errorBound r.remainder + diagnosticBound v f dt t +
        |perturbation w ends nu.value v p f dt.value volume.value| := by
  have bound := measured_error p h obs actual finite
  apply (abs_sub_le _ _ _).trans
  apply add_le_add bound
  rw [add_sub_cancel_left]

theorem exact_dynamics (steps : ∀ a, (v a).Follows dt.value)
    (sol : ∀ s, m.Solenoidal (velocity v s))
    (evolution : ∀ s a, (v a).rate s = w.momentum ends nu.value (velocity v s) (p s) (f s) a)
    {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    |realValue word - defectEnergy v dt.value volume.value| ≤
      errorBound r.remainder + diagnosticBound v f dt t := by
  have bound := measured_error p h obs actual finite
  rwa [perturbation_zero w ends _ v p f _ _ steps sol evolution, add_zero] at bound

/-- A sufficient condition for the residual conversion itself to stay
finite, valid for any initial scratch contents. -/
theorem finite_residual
    (room : |defectEnergy v dt.value volume.value +
        perturbation w ends nu.value v p f dt.value volume.value| +
        diagnosticBound v f dt t < ExactRoundCapture.overflow) :
    ∃ word : U64, exponent word < 2047 ∧ (∀ scratch, Ledger.read r.terms scratch = ok word) ∧
      |realValue word - defectEnergy v dt.value volume.value| ≤
        errorBound r.remainder + diagnosticBound v f dt t +
          |perturbation w ends nu.value v p f dt.value volume.value| := by
  obtain ⟨word, result⟩ := r.residual
  have enough := (abs_sub_abs_le_abs_sub _ _).trans (measurement p h obs)
  have finite := result.correct.finite.mpr ((sub_le_iff_le_add'.mp enough).trans_lt room)
  exact ⟨word, finite, result.runs, certified_error p h obs (result.runs default) finite⟩

end EnergyWord

/-- info: 'Navier.RK3Capture.EnergyWord.measurement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.measurement

/-- info: 'Navier.RK3Capture.EnergyWord.measured_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.measured_error

/-- info: 'Navier.RK3Capture.EnergyWord.certified_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.certified_error

/-- info: 'Navier.RK3Capture.EnergyWord.exact_dynamics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.exact_dynamics

/-- info: 'Navier.RK3Capture.EnergyWord.finite_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.finite_residual

end
end Navier.RK3Capture
