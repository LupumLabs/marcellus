import Navier.RK3Capture.StencilReport

/-! The constant mode in the rounded Poisson problem. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Weighted BinaryDivergence

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}

namespace Kinetic

theorem total_zero (u : A → C → ℝ) : ∑ i, m.divergence u i = 0 := by
  simpa [pairing] using gauge (m := m) u (fun _ => 0) 1

def mean (f : C → ℝ) := (∑ i, f i) / Fintype.card C

/-- An exact closed-grid divergence has zero mean. A nonzero mean
in a measured row is covered by the row allowances. -/
theorem mean_error {u : A → C → ℝ} {f cost : C → ℝ}
    (bound : ∀ i, |f i - m.divergence u i| ≤ cost i) :
    |mean f| ≤ mean cost := by
  rw [mean, mean, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card C))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have le := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun i _ => bound i)
  rwa [sum_sub_distrib, total_zero, sub_zero] at le

theorem measured_mean {g : A → U64} {u : A → C → U64}
    (r : Evaluation m g u) (finite : r.Finite) : |mean r.value| ≤ mean r.cost :=
  mean_error (r.error finite)

/-- Remove any constant offset, including one computed inexactly.
The new error includes the mean of the original allowances. -/
theorem recenter [Nonempty C] {u : A → C → ℝ} {f cost : C → ℝ} {k : ℝ}
    (bound : ∀ i, |m.divergence u i - (f i + k)| ≤ cost i) (i : C) :
    |m.divergence u i - (f i - mean f)| ≤ cost i + mean cost := by
  have avg : |mean f + k| ≤ mean cost := by
    have hm := mean_error (f := fun j => f j + k) (m := m) (u := u) (cost := cost)
      (fun j => by rw [abs_sub_comm]; exact bound j)
    have n : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa only [mean, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ k n] using hm
  rw [show m.divergence u i - (f i - mean f) =
    m.divergence u i - (f i + k) + (mean f + k) by ring]
  exact (abs_add_le _ _).trans (add_le_add (bound i) avg)

end Kinetic

namespace Binary64.Projection.Stencil

open Kinetic

variable [Nonempty C] {w : Walls m} {x : Projection A C} {s : Stage} {dt : Sample}
  (t : x.Stencil w s) (level : Sample) (run : x.Run w dt) (last : x.Finite)
include run last

theorem centered_error (live : ∀ j, exponent (t.report level j) < 2047) (i : C) :
    let f := fun j => realValue (t.report level j)
    |x.projected (m := m) s i - (f i - mean f)| ≤
      t.allowance level i + mean (t.allowance level) :=
  recenter (t.comparison level run last live) i

/-- Even the peak alone suffices to bound the projected divergence
without a bound on the quality of the mean or the solve. -/
theorem peak_bound {p : U64} (peak : Maximum (t.report level) p)
    (finite : exponent p < 2047) (i : C) :
    |x.projected (m := m) s i| ≤
      2 * realValue p + (t.allowance level i + mean (t.allowance level)) := by
  let f := fun j => realValue (t.report level j)
  have n : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have avg : |mean f| ≤ realValue p := by
    rw [mean, abs_div, abs_of_pos n, div_le_iff₀ n, mul_comm]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun j _ => peak.upper finite j)
  have bound := t.centered_error level run last (peak.finite.mp finite) i
  have le := abs_sub_le (x.projected (m := m) s i) (f i - mean f) 0
  rw [sub_zero, sub_zero] at le
  apply le.trans
  rw [two_mul, add_comm (realValue p + realValue p)]
  exact add_le_add bound ((abs_sub _ _).trans (add_le_add (peak.upper finite i) avg))

end Binary64.Projection.Stencil

/-- info: 'Navier.RK3Capture.Kinetic.total_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.total_zero

/-- info: 'Navier.RK3Capture.Kinetic.measured_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.measured_mean

/-- info: 'Navier.RK3Capture.Kinetic.recenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.recenter

/-- info: 'Navier.RK3Capture.Binary64.Projection.Stencil.peak_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Stencil.peak_bound

end
end Navier.RK3Capture
