import Navier.Analysis.ShearFourierSpace
import Navier.Analysis.ShearWeakTest

/-!
# Fourier data for a moving test

The form space only needs a linear insertion for each Fourier mode.
Both summability and domination are stipulated in the scalar pairings
that enter the weak equation.
-/

namespace Navier.Shear.Nonlinear.Fourier

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Mode expansions of the trace, drift and derivative, with the estimates
needed to integrate a scalar series and test on energy balls. -/
structure TestData (P : EnergyForms V H) (a : MovingTest V H) (T : ℝ)
    (atom : K → Vec →ₗ[ℝ] V) (f g : K → ℝ → Vec) : Prop where
  continuous : ContinuousOn a.trace (Icc 0 T)
  traces : ∀ᵐ s ∂volume.restrict (Icc 0 T), P.lift (a.form s) = a.trace s
  energy : IntervalIntegrable (fun s => P.L (a.form s) (a.form s)) volume 0 T
  deriv : ∀ k s, s ∈ Icc 0 T → HasDerivWithinAt (f k) (g k s) (Icc 0 T) s
  rate : ∀ k, ContinuousOn (g k) (Icc 0 T)
  trace_sum : ∀ s ∈ Icc 0 T, HasSum (fun k => P.lift (atom k (f k s))) (a.trace s)
  drift_sum : ∀ (x : V) s, s ∈ Icc 0 T →
    HasSum (fun k => P.drift x (atom k (f k s))) (P.drift x (a.form s))
  dt_sum : ∀ (x : V) s, s ∈ Icc 0 T →
    HasSum (fun k => ⟪P.lift x, P.lift (atom k (g k s))⟫_ℝ) (a.dt s x)
  majorant : ∀ x : V, ∃ m : K → ℝ, Summable m ∧ ∀ k s, s ∈ Icc 0 T →
    |⟪P.lift x, P.lift (atom k (g k s))⟫_ℝ| ≤ m k
  bound : ∀ M : ℝ, ∃ C : ℝ, ∀ (S : Finset K) (x : V), ‖P.lift x‖ ≤ M → ∀ s ∈ Icc 0 T,
    (∑ k ∈ S, (|⟪P.lift x, P.lift (atom k (g k s))⟫_ℝ| + |P.drift x (atom k (f k s))|)) ≤
      C + |P.L x x|

/-- Combine two summable envelopes without imposing a sign on the pairings. -/
theorem test_sum_le {u v U W : K → ℝ} (S : Finset K) (hU : Summable U) (hW : Summable W)
    (hu : ∀ k, |u k| ≤ U k) (hv : ∀ k, |v k| ≤ W k) :
    (∑ k ∈ S, (|u k| + |v k|)) ≤ (∑' k, U k) + ∑' k, W k := by
  rw [← hU.tsum_add hW]
  refine (Finset.sum_le_sum fun k _ => add_le_add (hu k) (hv k)).trans ?_
  exact (hU.add hW).sum_le_tsum S fun k _ =>
    add_nonneg ((abs_nonneg _).trans (hu k)) ((abs_nonneg _).trans (hv k))

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.test_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.test_sum_le
