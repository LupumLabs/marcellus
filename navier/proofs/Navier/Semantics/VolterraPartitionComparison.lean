import Navier.Semantics.VolterraPartition
import Navier.Semantics.VolterraContinuationComparison

/-! Finite schedules propagate every inherited error through local stability. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory DissolutionKinetics VolterraComparison
open scoped NNReal Topology

noncomputable section

namespace Window

variable {law : Law} {stocks : StockRange}

def error (elapsed : ℝ≥0) (windows : List (Window law stocks))
    (mass initial background kernel prior : ℝ≥0) : ℝ≥0 :=
  match windows with
  | [] => prior
  | w :: rest => error (elapsed + w.duration) rest mass initial background kernel
      (Continuation.continuedError (T := elapsed) mass w.kernelMass w.gain initial background kernel prior)

theorem error_tendsto_zero (elapsed : ℝ≥0) (windows : List (Window law stocks)) (mass : ℝ≥0)
    (initial background kernel prior : ℕ → ℝ≥0)
    (hi : Tendsto (fun n => (initial n : ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun n => (background n : ℝ)) atTop (𝓝 0))
    (hk : Tendsto (fun n => (kernel n : ℝ)) atTop (𝓝 0))
    (hp : Tendsto (fun n => (prior n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (error elapsed windows mass (initial n) (background n) (kernel n) (prior n) : ℝ))
      atTop (𝓝 0) := by
  induction windows generalizing elapsed prior with
  | nil => exact hp
  | cons w rest ih =>
    exact ih (elapsed + w.duration) _
      (Continuation.continuedError_tendsto_zero (T := elapsed) mass w.kernelMass w.gain
        initial background kernel prior hi hb hk hp)

end Window

namespace ContinuationChain

variable {law : Law} {stocks : StockRange} {T : ℝ≥0} {a b : History T} {windows : List (Window law stocks)}

theorem rate_difference (ca : ContinuationChain law stocks a windows) (cb : ContinuationChain law stocks b windows)
    (mass initialError backgroundError kernelError priorError : ℝ≥0)
    (ha : IntervalIntegrable a.kernel volume 0 (Window.endTime T windows))
    (hb : IntervalIntegrable b.kernel volume 0 (Window.endTime T windows))
    (mass_bound : (∫ u in 0..(Window.endTime T windows : ℝ), |a.kernel u|) ≤ mass)
    (kernel_bound : (∫ u in 0..(Window.endTime T windows : ℝ), |a.kernel u - b.kernel u|) ≤ kernelError)
    (background_bound : ∀ t ∈ Icc (T : ℝ) (Window.endTime T windows), |a.background t - b.background t| ≤ backgroundError)
    (initial_bound : |a.initialStock - b.initialStock| ≤ initialError)
    (prior_bound : ∀ t ∈ Icc 0 (T : ℝ), |a.rate t - b.rate t| ≤ priorError) :
    ∀ t ∈ Icc 0 (Window.endTime T windows : ℝ), |ca.history.rate t - cb.history.rate t| ≤
      Window.error T windows mass initialError backgroundError kernelError priorError := by
  induction ca generalizing priorError with
  | nil => cases cb; exact prior_bound
  | @cons T a w rest stepA massA tailA ih =>
    cases cb with
    | cons stepB massB tailB =>
      have endpoint : (T + w.duration : ℝ) ≤ Window.endTime T (w :: rest) := by
        exact_mod_cast Window.le_endTime (T + w.duration) rest
      have local_mass : (∫ u in 0..(T + w.duration : ℝ), |a.kernel u|) ≤ mass :=
        (intervalIntegral.integral_mono_interval le_rfl (add_nonneg T.coe_nonneg w.duration.coe_nonneg)
          endpoint (Eventually.of_forall (fun _ => abs_nonneg _)) ha.abs).trans mass_bound
      have local_kernel : (∫ u in 0..(T + w.duration : ℝ), |a.kernel u - b.kernel u|) ≤ kernelError :=
        (intervalIntegral.integral_mono_interval le_rfl (add_nonneg T.coe_nonneg w.duration.coe_nonneg)
          endpoint (Eventually.of_forall (fun _ => abs_nonneg _)) (ha.sub hb).abs).trans kernel_bound
      have next := stepA.rate_difference stepB mass w.kernelMass kernelError backgroundError initialError priorError
        w.gain massA local_mass local_kernel
        (fun t ht => background_bound t ⟨ht.1, ht.2.trans endpoint⟩) initial_bound prior_bound
      exact ih tailB _ ha hb mass_bound kernel_bound
        (fun t ht => background_bound t ⟨by
          simp only [NNReal.coe_add] at ht
          linarith [ht.1, w.duration.coe_nonneg], ht.2⟩) initial_bound next

end ContinuationChain
end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.Window.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Window.error

/-- info: 'Navier.Semantics.VolterraDiffusion.Window.error_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Window.error_tendsto_zero

/-- info: 'Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.ContinuationChain.rate_difference
