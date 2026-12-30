import Navier.RK3Capture.WallScan
import Navier.RK3Capture.ScalarResidual
import Navier.RK3Capture.RateReduction

/-! Absolute bounds on the measured change of scalar mass and the final ledger word. -/

namespace Navier.RK3Capture.Transport

open Aeneas Aeneas.Std Result NavierRK3Capture rk3 Navier.StaggeredCapture
open Navier.ExactSumCapture (realValue report serial Storage zeroWords)
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (errorBound overflow)
open BinaryMomentum (values)
open Finset Weighted

set_option autoImplicit false
noncomputable section

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C} {w : Walls m} {k : Sample}
  (p : Transport w k) (dt v : Sample) (u : Stage → A → C → U64) (x : Binary64.Field C)
  (d : A → Inflow.Plane) (r : Report.Words)

/-- One volume, source, mesh and set of wall inputs serve transport,
the wall scan and the four independently rounded entries. -/
structure Measured : Prop where
  diffusivity : 0 ≤ k.value
  run : p.Run dt u x
  walls : p.Scanned v x d
  entries : Report.Recorded dt v x.step p.heating p.boundary r

def rateCost :=
  |v.value| * integrate |dt.value| (fun s => ∑ i, p.charge u x s i)

def massCost :=
  Report.measurementCost dt v x p.heating p.boundary +
    (p.rateCost dt v u x + integrate |dt.value| (p.wallCost v d))

namespace Measured

variable {p dt v u x d r} (h : p.Measured dt v u x d r)
include h

theorem final (i : C) : exponent (x.after i) < 2047 :=
  Report.Mass.finite (z := x.after) h.entries.after i

/-- No divergence or elliptic accuracy hypothesis enters this bound. -/
theorem spatial :
    |Report.spatialError w dt v x p.heating p.boundary (values ∘ u)| ≤
      p.rateCost dt v u x + integrate |dt.value| (p.wallCost v d) := by
  rw [Report.spatialError, rateCost]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (EnergyWord.Reduction.weighted_bound _ _ _ (h.run.mass h.final)) (abs_nonneg _))
    (EnergyWord.Reduction.weighted_bound _ _ _ (Scanned.error _ _ _ _ h.walls))

theorem mass : |Report.remainder r| ≤ p.massCost dt v u x d := by
  have centered := Report.measured w (values ∘ u) h.diffusivity h.entries h.run.writes
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans centered)).trans
    (add_le_add le_rfl h.spatial)

theorem residual {word : U64} {scratch : Storage}
    (read : report (serial (Report.terms r)).run scratch = ok word)
    (finite : exponent word < 2047) :
    let bound := p.massCost dt v u x d
    |realValue word| ≤ errorBound bound + bound := by
  obtain ⟨out, correct, runs⟩ := h.entries.rounded
  obtain rfl := Result.ok.inj ((runs scratch).symm.trans read)
  have estimate := sub_le_iff_le_add.mp
    ((abs_sub_abs_le_abs_sub _ _).trans (correct.error finite))
  apply estimate.trans
  apply add_le_add _ h.mass
  unfold errorBound
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (h.mass.trans (le_abs_self _)) (by positivity))

/-- Sufficient room for the final signed conversion. The bound
does not use the value of the exact remainder or the output word. -/
theorem finite (room : p.massCost dt v u x d < overflow) :
    ∃ word : U64, exponent word < 2047 ∧
      (∀ scratch, report (serial (Report.terms r)).run scratch = ok word) ∧
      |realValue word| ≤ errorBound (p.massCost dt v u x d) + p.massCost dt v u x d := by
  obtain ⟨word, correct, runs⟩ := h.entries.rounded
  have ok := correct.finite.mpr (h.mass.trans_lt room)
  exact ⟨word, ok, runs, h.residual (runs zeroWords) ok⟩

end Measured

/-- info: 'Navier.RK3Capture.Transport.Measured.spatial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Measured.spatial

/-- info: 'Navier.RK3Capture.Transport.Measured.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Measured.mass

/-- info: 'Navier.RK3Capture.Transport.Measured.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Measured.residual

/-- info: 'Navier.RK3Capture.Transport.Measured.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Measured.finite

end
end Navier.RK3Capture.Transport
