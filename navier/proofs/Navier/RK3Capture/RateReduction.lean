import Navier.RK3Capture.RateOwners
import Navier.RK3Capture.EnergyLedger

/-! A trace bound on the energy ledger's signed stage discrepancy. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted
open Viscous

namespace EnergyWord

/-- One traversal per stage, shared by the two channels. Each allowance
is constrained by its execution trace, down to the finite samples. -/
structure Reduction (nu volume : Sample) where
  layers : Stage → List Layer
  loss : Stage → Estimate
  wall : Stage → Estimate
  squares : ∀ s, ReducedStage nu volume .squares (layers s) (loss s)
  rises : ∀ s, ReducedStage nu volume .rise (layers s) (wall s)

namespace Reduction

variable {nu volume : Sample} (t : Reduction nu volume)

def rates : Rates where
  dissipation s := (t.loss s).out
  wallPower s := (t.wall s).out

def charge (s : Stage) := (t.loss s).allowance + (t.wall s).allowance

theorem loss_nonneg (viscosity : 0 ≤ nu.value) (vol : 0 ≤ volume.value) (s : Stage) :
    0 ≤ t.rates.loss s := (t.squares s).nonneg viscosity vol

/-- All three weights and the divisor are positive. This works for a
signed wall rate and does not rely on cancellation between stages. -/
theorem weighted_bound (dt : ℝ) (gap allowance : Stage → ℝ)
    (stages : ∀ s, |gap s| ≤ allowance s) :
    |integrate dt gap| ≤ integrate |dt| allowance := by
  rw [integrate, integrate, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6), abs_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add (stages .First) (stages .Second)))
    (mul_le_mul_of_nonneg_left (stages .Third) (by norm_num))

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] {m : Mesh A C}
  (w : Walls m) (ends : Ends A) (v : A → Step C)

/-- The traversal condition compares individual unweighted visits. It
requires neither the exact grid sum nor a bound on any computed sum. -/
structure Observed : Prop where
  closed : ∀ s, w.Closed (velocity v s)
  traversal : nu.value ≠ 0 → Isolated w ∧
    ∀ s, (visits (t.layers s)).Perm (movingFaces w ends (velocity v s))

variable {t w ends v}

theorem Observed.covers (h : t.Observed w ends v) (live : nu.value ≠ 0) (s : Stage) :
    Covered w ends (velocity v s) (t.layers s) :=
  covered w ends _ (h.traversal live).1 ((h.traversal live).2 s)

private theorem total_zero (form : WideCapture.Row.Form) (xs : List Visit) :
    total 0 form xs = 0 := by
  unfold Viscous.total
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.sum_cons, Visit.price, zero_mul, zero_mul,
      zero_mul, zero_add, ih]

theorem Observed.total_eq (h : t.Observed w ends v) (s : Stage) (form : WideCapture.Row.Form) :
    total nu.value form (visits (t.layers s)) =
      target w ends (velocity v s) nu.value form := by
  by_cases live : nu.value ≠ 0
  · exact (h.covers live s).total_eq w ends _ _ form (h.closed s)
  rw [← grid_total w ends _ _ _ (h.closed s), not_ne_iff.mp live, total_zero, total_zero]

theorem Observed.loss (h : t.Observed w ends v) (s : Stage) :
    |t.rates.loss s - volume.value * w.dissipation ends nu.value (velocity v s)| ≤
      (t.loss s).allowance := by
  have bound := (t.squares s).close
  rw [h.total_eq s .squares] at bound
  exact bound

theorem Observed.wall (h : t.Observed w ends v) (s : Stage) :
    |t.rates.wall s - volume.value * w.wallPower ends nu.value (velocity v s)| ≤
      (t.wall s).allowance := by
  have bound := (t.rises s).close
  rw [h.total_eq s .rise] at bound
  exact bound

theorem Observed.gap (h : t.Observed w ends v) (s : Stage) :
    |reductionGap w ends nu.value v volume t.rates s| ≤ t.charge s :=
  (abs_sub _ _).trans (add_le_add (h.loss s) (h.wall s))

theorem Observed.integrated (h : t.Observed w ends v) (dt : ℝ) :
    |integrate dt (reductionGap w ends nu.value v volume t.rates)| ≤
      integrate |dt| t.charge := weighted_bound _ _ _ h.gap

end Reduction
end EnergyWord

/-- info: 'Navier.RK3Capture.EnergyWord.Reduction.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Reduction.loss_nonneg

/-- info: 'Navier.RK3Capture.EnergyWord.Reduction.Observed.loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Reduction.Observed.loss

/-- info: 'Navier.RK3Capture.EnergyWord.Reduction.Observed.wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Reduction.Observed.wall

/-- info: 'Navier.RK3Capture.EnergyWord.Reduction.Observed.integrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Reduction.Observed.integrated

end
end Navier.RK3Capture
