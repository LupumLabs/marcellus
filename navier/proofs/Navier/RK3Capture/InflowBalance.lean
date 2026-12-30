import Navier.RK3Capture.LedgerInputs

/-! Error of a finite reported scalar residual relative to discrete
transport on the same samples. No rounding hypothesis on the wall averages. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Weighted
open Navier.ExactSumCapture.Report (Scratch)

namespace Report

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
variable {k : Sample} (dt volume : Sample) (c : Step C) (q : C → ℝ)
variable (boundary : A → Inflow.Axis k) (r : Words)

/-- Successful finite readings of the four fields. -/
structure Recorded : Prop where
  finite : Finite r
  before : Mass volume (c.sample .First) r.before
  after : Mass volume c.after r.after
  source : Heating dt volume q r.source
  axes : Fintype.card A < 2^61
  inflow : ∃ order : List A, order.Perm (univ : Finset A).toList ∧
    ∃ scratch : Scratch, Weighted.converted (Inflow.run boundary order) dt.bits one scratch =
      ok r.inflow

def entryBounds : ℝ :=
  errorBound (volume.value * ∑ i, c.after i) +
  errorBound (volume.value * ∑ i, c.sample .First i) +
  errorBound (integrate dt.value (Inflow.rates boundary)) +
  errorBound (dt.value * volume.value * ∑ i, q i)

variable (w : Walls m)

/-- Add the signed wall evaluation error back before charging the
four conversions. A positive inflow is subtracted in the ledger. -/
theorem conversions (hk : 0 ≤ k.value) (h : Recorded dt volume c q boundary r) :
    |reportingError r w c dt.value volume.value (Inflow.sides ∘ boundary) k.value q +
      integrate dt.value (Inflow.evaluation w volume.value c boundary)| ≤
        entryBounds dt volume c q boundary := by
  obtain ⟨_, initial⟩ := h.before.correct
  obtain ⟨_, final⟩ := h.after.correct
  obtain ⟨_, heating⟩ := h.source.correct
  obtain ⟨order, visits, scratch, run⟩ := h.inflow
  obtain ⟨hb, ha, hi, hs⟩ := h.finite
  obtain ⟨result, wall, eq⟩ :=
    Inflow.converted boundary order order visits visits h.axes dt.bits dt.finite
  rw [Result.ok.inj ((eq scratch).1.symm.trans run)] at wall
  rw [reportingError, show ∀ a b d e f : ℝ, a - (b - d) - e + f = a - (b - (d + f)) - e by
    intros; ring, ← Inflow.integrated w volume.value c boundary hk]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (final.error ha) (initial.error hb)))
      (wall.error hi))) (heating.error hs))

theorem entries (hk : 0 ≤ k.value) (h : Recorded dt volume c q boundary r) :
    |reportingError r w c dt.value volume.value (Inflow.sides ∘ boundary) k.value q| ≤
      entryBounds dt volume c q boundary +
        |integrate dt.value (Inflow.evaluation w volume.value c boundary)| := by
  have rows := conversions dt volume c q boundary r w hk h
  have triangle := (abs_sub _ _).trans (add_le_add rows
    (le_refl |integrate dt.value (Inflow.evaluation w volume.value c boundary)|))
  rwa [add_sub_cancel_right] at triangle

/-- Four entry roundings, one residual rounding and the signed wall
evaluation defect. Errors from transport itself remain in the center. -/
theorem ledger_error (hk : 0 ≤ k.value) (h : Recorded dt volume c q boundary r)
    (u : Stage → A → C → ℝ) (word : U64)
    (actual : report (serial (terms r)).run zeroWords = ok word)
    (finite : exponent word < 2047) :
    |realValue word - transportError c dt.value w (Inflow.sides ∘ boundary) k.value q u
        volume.value| ≤
      errorBound (remainder r) + (entryBounds dt volume c q boundary +
        |integrate dt.value (Inflow.evaluation w volume.value c boundary)|) :=
  (residual_error r w c dt.value volume.value (Inflow.sides ∘ boundary) k.value q u h.finite
    word actual finite).trans (add_le_add le_rfl (entries dt volume c q boundary r w hk h))

/-- If stage evolution and boundary evaluation are exact, only the
five conversions remain. -/
theorem ideal_step (hk : 0 ≤ k.value) (h : Recorded dt volume c q boundary r)
    (u : Stage → A → C → ℝ)
    (step : c.Follows dt.value)
    (rate : ∀ s, c.rate s = w.sourced (Inflow.sides ∘ boundary) k.value (u s) (c.sample s) q)
    (walls : ∀ s, Inflow.evaluation w volume.value c boundary s = 0)
    (word : U64) (actual : report (serial (terms r)).run zeroWords = ok word)
    (finite : exponent word < 2047) :
    |realValue word| ≤ errorBound (remainder r) + entryBounds dt volume c q boundary := by
  have bound := ledger_error dt volume c q boundary r w hk h u word actual finite
  have exactWall : integrate dt.value (Inflow.evaluation w volume.value c boundary) = 0 := by
    simp [integrate, walls]
  rwa [transport_error_zero c _ w _ _ q u _ step rate, exactWall, abs_zero, add_zero, sub_zero]
    at bound

end Report

/-- info: 'Navier.RK3Capture.Report.conversions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.conversions

/-- info: 'Navier.RK3Capture.Report.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.entries

/-- info: 'Navier.RK3Capture.Report.ledger_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.ledger_error

/-- info: 'Navier.RK3Capture.Report.ideal_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.ideal_step

end
end Navier.RK3Capture
