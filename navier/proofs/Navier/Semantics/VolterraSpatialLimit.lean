import Navier.Semantics.CyclicIntegratedLimit
import Navier.Semantics.VolterraDiffusion

/-! Conditional nonlinear stability with the proved physical self-kernel limit. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory DissolutionKinetics VolterraComparison CoupledAmount HybridModel
open CyclicSpectrum CyclicTransport
open scoped NNReal Topology

noncomputable section

/-- A continuous rate defines a history; constitutive admissibility remains separate. -/
def continuumHistory (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (T : ℝ≥0) (stock : ℝ) (background rate : ℝ → ℝ)
    (continuous : ContinuousOn rate (Icc 0 (T : ℝ))) : History T where
  initialStock := stock
  background := background
  kernel := continuumSelfKernel D v length
  rate := rate
  rate_continuous := continuous
  kernel_integrable t ht := by
    simpa only [sub_self, sub_zero] using
      ((continuumSelfKernel_integrable D diffusion v length ht.1).comp_sub_left t).symm

theorem histories_converge_of_physical_self_kernel
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T : ℝ≥0) (p : Law) (r : StockRange) (a : ℕ → History T) (b : History T)
    (ha : ∀ n, Admissible p r (a n)) (hb : Admissible p r b)
    (discrete : ∀ n, (a n).kernel = (m n).responseKernel () ())
    (continuum : b.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩)
    (stockError backgroundError : ℕ → ℝ≥0)
    (initial : ∀ n, |(a n).initialStock - b.initialStock| ≤ stockError n)
    (background : ∀ n t, t ∈ Icc 0 (T : ℝ) → |(a n).background t - b.background t| ≤ backgroundError n)
    (stocks_vanish : Tendsto (fun n => (stockError n : ℝ)) atTop (𝓝 0))
    (backgrounds_vanish : Tendsto (fun n => (backgroundError n : ℝ)) atTop (𝓝 0))
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r *
      smoothingMass (2 * D / L ^ 2) ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ T < 1)
    {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
      |(a n).rate t - b.rate t| < ε ∧ |(a n).stock t - b.stock t| < ε := by
  have length_positive : 0 < L := Fact.out
  let d : ℝ := 2 * D / L ^ 2
  let C : ℝ≥0 := ⟨1 / L, by positivity⟩
  let mass : ℝ≥0 := ⟨smoothingMass d C T, smoothingMass_nonnegative d C T.property⟩
  let error (n : ℕ) : ℝ≥0 := ⟨∫ t in 0..(T : ℝ),
    |(m n).responseKernel () () t - continuumSelfKernel D v ⟨L, length_positive⟩ t|,
    intervalIntegral.integral_nonneg T.property (fun _ _ => abs_nonneg _)⟩
  have error_limit : Tendsto (fun n => (error n : ℝ)) atTop (𝓝 0) :=
    Model.selfResponse_deposit_integral_tendsto m D diffusion v transport volume () position weights T.property
  let estimate (n : ℕ) : ℝ :=
    (p.stockLip r * stockError n + p.sampleLip r * (backgroundError n + error n * p.rateCap r)) /
      (1 - ((p.stockLip r : ℝ) * T + p.sampleLip r * mass))
  have bound (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) : |(a n).rate t - b.rate t| ≤ estimate n := by
    apply rate_stability T.property p r (a n) b (ha n) hb mass (error n) (backgroundError n) (stockError n)
      (initial n) (background n) ?_ ?_ gain t ht
    · intro u hu
      rw [discrete]
      exact ((m n).responseKernel_smoothing_integral
        ((m n).diffusiveScaling_physical D diffusion v ⟨L, length_positive⟩ (transport n) (volume n))
        () () hu.1).trans (smoothingMass_mono d C hu.2)
    · intro u hu
      rw [discrete, continuum]
      exact (m n).selfResponse_error_prefix_le D diffusion v ⟨L, length_positive⟩ () hu
  have estimate_limit : Tendsto estimate atTop (𝓝 0) := by
    have limit := ((stocks_vanish.const_mul (p.stockLip r : ℝ)).add
      ((backgrounds_vanish.add (error_limit.mul_const (p.rateCap r : ℝ))).const_mul (p.sampleLip r : ℝ))).div_const
        (1 - ((p.stockLip r : ℝ) * T + p.sampleLip r * mass))
    simpa only [estimate, mul_zero, zero_mul, add_zero, zero_div] using limit
  have stock_limit : Tendsto (fun n => (stockError n : ℝ) + T * estimate n) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using stocks_vanish.add (estimate_limit.const_mul (T : ℝ))
  filter_upwards [(tendsto_order.mp estimate_limit).2 ε tolerance,
    (tendsto_order.mp stock_limit).2 ε tolerance] with n hn hs
  intro t ht
  refine ⟨(bound n t ht).trans_lt hn, ?_⟩
  have error_nonnegative : 0 ≤ estimate n := (abs_nonneg _).trans (bound n 0 ⟨le_rfl, T.property⟩)
  have stock_bound := stock_difference (a n) b ht
    (fun u hu => bound n u ⟨hu.1, hu.2.trans ht.2⟩)
  exact (stock_bound.trans (add_le_add (initial n)
    (mul_le_mul_of_nonneg_right ht.2 error_nonnegative))).trans_lt hs

end
end Navier.Semantics.VolterraDiffusion


/-- info: 'Navier.Semantics.VolterraDiffusion.continuumHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.continuumHistory

/-- info: 'Navier.Semantics.VolterraDiffusion.histories_converge_of_physical_self_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.histories_converge_of_physical_self_kernel
