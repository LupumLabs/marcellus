import Navier.Semantics.VolterraAdmission
import Navier.Semantics.VolterraDynamics
import Navier.Semantics.VolterraSpatialLimit

/-! Short-window admission for actual ODE solutions and continuum constitutive histories. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory DissolutionKinetics VolterraComparison CoupledAmount HybridModel FieldSampling
open CyclicTransport CyclicSpectrum
open scoped NNReal Topology

noncomputable section

/-- Uniform cell amounts represent the same physical background on every mesh. -/
theorem responseHistory_uniform_background {cells : ℕ} (m : Model cells Unit)
    (concentration stock T : ℝ) (rate : ℝ → ℝ) (continuous : ContinuousOn rate (Icc 0 T)) (t : ℝ) :
    (m.responseHistory () (fun _ => concentration / m.inverseVolume) stock T rate continuous).background t =
      concentration := by
  simp only [Model.responseHistory, evolve_constant, FieldSampling.sample, ← Finset.sum_mul, m.weight_sum, one_mul]
  field_simp [m.inverseVolume.property.ne']

/-- The ODE and initial margin replace trajectory-wide stock-range assumptions. -/
def admissible_of_solution_on_short_window {cells : ℕ} (m : Model cells Unit) (p : Law) (r : StockRange)
    (T : ℝ≥0) (x : ℝ → State cells Unit)
    (equation : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt x (m.rhs (x t)) (Icc 0 (T : ℝ)) t)
    (field_nonnegative : ∀ j, 0 ≤ x 0 (.inl j))
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : x 0 (.inr ()) ≤ r.upper)
    (budget : (T : ℝ) * p.rateCap r < x 0 (.inr ()) - r.floor) :
    Admissible p r (m.responseHistory () (fun j => x 0 (.inl j)) (x 0 (.inr ())) T
      (fun t => m.rate (x t) ())
      (rate_continuous m p saturation conductance (HasDerivWithinAt.continuousOn equation))) := by
  let continuous := rate_continuous m p saturation conductance (HasDerivWithinAt.continuousOn equation)
  apply admissible_of_short_window T p r _ initial budget
  · intro t ht
    apply mul_nonneg m.inverseVolume.property.le
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (m.weight_nonneg j ())
      (evolve_nonnegative m.transport ht.1 _ field_nonnegative j))
  · intro t ht
    exact m.responseKernel_nonnegative () () ht.1
  · intro t ht
    change m.rate (x t) () = _
    rw [trajectory_eq_state m x continuous equation ht,
      p.coupled_rate m () saturation conductance,
      state_sample m _ _ _ _ continuous ht]
    rfl

theorem solution_stock_range_on_short_window {cells : ℕ} (m : Model cells Unit) (p : Law) (r : StockRange)
    (T : ℝ≥0) (x : ℝ → State cells Unit)
    (equation : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt x (m.rhs (x t)) (Icc 0 (T : ℝ)) t)
    (field_nonnegative : ∀ j, 0 ≤ x 0 (.inl j))
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : x 0 (.inr ()) ≤ r.upper)
    (budget : (T : ℝ) * p.rateCap r < x 0 (.inr ()) - r.floor) :
    ∀ t ∈ Icc 0 (T : ℝ), r.Contains (x t (.inr ())) := by
  have admitted := admissible_of_solution_on_short_window m p r T x equation field_nonnegative
    saturation conductance initial budget
  intro t ht
  rw [trajectory_eq_state m x
    (rate_continuous m p saturation conductance (HasDerivWithinAt.continuousOn equation)) equation ht]
  exact admitted.stock t ht

/-- Initial margins provide both trajectories' stock domains for local uniqueness. -/
theorem solutions_equal_on_short_window {cells : ℕ} (m : Model cells Unit) (p : Law) (r : StockRange)
    (T kernelMass : ℝ≥0) (x y : ℝ → State cells Unit)
    (hx : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt x (m.rhs (x t)) (Icc 0 (T : ℝ)) t)
    (hy : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt y (m.rhs (y t)) (Icc 0 (T : ℝ)) t)
    (initial_state : x 0 = y 0) (field_nonnegative : ∀ j, 0 ≤ x 0 (.inl j))
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : x 0 (.inr ()) ≤ r.upper)
    (budget : (T : ℝ) * p.rateCap r < x 0 (.inr ()) - r.floor)
    (mass : ∀ t ∈ Icc 0 (T : ℝ), (∫ u in 0..t, |m.responseKernel () () (t - u)|) ≤ kernelMass)
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r * kernelMass < 1) :
    ∀ t ∈ Icc 0 (T : ℝ), x t = y t := by
  apply solutions_equal_of_kernel_mass m p r T kernelMass x y hx hy initial_state field_nonnegative
    saturation conductance
    (solution_stock_range_on_short_window m p r T x hx field_nonnegative saturation conductance initial budget)
    ?_ mass gain
  apply solution_stock_range_on_short_window m p r T y hy
  · simpa only [← initial_state] using field_nonnegative
  · exact saturation
  · exact conductance
  · simpa only [← initial_state] using initial
  · simpa only [← initial_state] using budget

def continuum_admissible_on_short_window (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (T : ℝ≥0) (p : Law) (r : StockRange)
    (stock : ℝ) (background rate : ℝ → ℝ) (continuous : ContinuousOn rate (Icc 0 (T : ℝ)))
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor)
    (nonnegative : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ background t)
    (equation : ∀ t ∈ Icc 0 (T : ℝ), rate t =
      p.rate ((continuumHistory D diffusion v length T stock background rate continuous).stock t)
        ((continuumHistory D diffusion v length T stock background rate continuous).sample t)) :
    Admissible p r (continuumHistory D diffusion v length T stock background rate continuous) := by
  apply admissible_of_short_window T p r _ initial budget nonnegative ?_ equation
  intro t ht
  rcases ht.1.eq_or_lt with zero | positive
  · simp [← zero, continuumHistory, continuumSelfKernel_zero]
  · exact continuumSelfKernel_nonnegative D diffusion v length positive


/-- Existing ODE solutions refine a constitutive continuum history from the same uniform bath. -/
theorem solutions_converge_of_uniform_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T : ℝ≥0) (p : Law) (r : StockRange) (stock : ℝ) (concentration : ℝ≥0)
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (x : ∀ n : ℕ, ℝ → State (n + 1) Unit)
    (equation : ∀ n t, t ∈ Icc 0 (T : ℝ) →
      HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t)
    (initial_state : ∀ n, x n 0 = Sum.elim (fun _ => (concentration : ℝ) / (m n).inverseVolume) (fun _ => stock))
    (rate : ℝ → ℝ) (continuous : ContinuousOn rate (Icc 0 (T : ℝ)))
    (constitutive : ∀ t ∈ Icc 0 (T : ℝ), rate t =
      p.rate ((continuumHistory D diffusion v ⟨L, Fact.out⟩ T stock (fun _ => concentration) rate continuous).stock t)
        ((continuumHistory D diffusion v ⟨L, Fact.out⟩ T stock (fun _ => concentration) rate continuous).sample t))
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor)
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r *
      smoothingMass (2 * D / L ^ 2) ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ T < 1)
    {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
      |(m n).rate (x n t) () - rate t| < ε ∧
      |x n t (.inr ()) - (stock - ∫ u in 0..t, rate u)| < ε := by
  let cx n := rate_continuous (m n) p (saturation n) (conductance n)
    (HasDerivWithinAt.continuousOn (equation n))
  let a n := (m n).responseHistory () (fun j => x n 0 (.inl j)) (x n 0 (.inr ())) T
    (fun t => (m n).rate (x n t) ()) (cx n)
  let b := continuumHistory D diffusion v ⟨L, Fact.out⟩ T stock (fun _ => concentration) rate continuous
  have ha n : Admissible p r (a n) := admissible_of_solution_on_short_window (m n) p r T (x n)
    (equation n) (by intro j; rw [initial_state]; exact div_nonneg concentration.property (m n).inverseVolume.property.le)
    (saturation n) (conductance n)
    (by simpa only [initial_state, Sum.elim_inr] using initial)
    (by simpa only [initial_state, Sum.elim_inr] using budget)
  have hb : Admissible p r b := continuum_admissible_on_short_window D diffusion v ⟨L, Fact.out⟩ T p r
    stock (fun _ => concentration) rate continuous initial budget (fun _ _ => concentration.property) constitutive
  have background_eq n t : (a n).background t = (concentration : ℝ) := by
    change ((m n).responseHistory () _ _ T _ (cx n)).background t = _
    simp only [initial_state, Sum.elim_inl, Sum.elim_inr]
    exact responseHistory_uniform_background (m n) concentration stock T _ _ t
  have limit := histories_converge_of_physical_self_kernel m D diffusion v transport volume position weights T p r
    a b ha hb (fun _ => rfl) rfl (fun _ => 0) (fun _ => 0)
    (by intro n; simp [a, b, Model.responseHistory, continuumHistory, initial_state])
    (by intro n t _; simp [background_eq, b, continuumHistory])
    tendsto_const_nhds tendsto_const_nhds gain tolerance
  filter_upwards [limit] with n hn
  intro t ht
  refine ⟨(hn t ht).1, ?_⟩
  have stocks : x n t (.inr ()) = (a n).stock t := by
    rw [trajectory_eq_state (m n) (x n) (cx n) (equation n) ht]
    rfl
  rw [stocks]
  exact (hn t ht).2

end
end Navier.Semantics.VolterraDiffusion


/-- info: 'Navier.Semantics.VolterraDiffusion.responseHistory_uniform_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.responseHistory_uniform_background

/-- info: 'Navier.Semantics.VolterraDiffusion.admissible_of_solution_on_short_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.admissible_of_solution_on_short_window

/-- info: 'Navier.Semantics.VolterraDiffusion.solution_stock_range_on_short_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.solution_stock_range_on_short_window

/-- info: 'Navier.Semantics.VolterraDiffusion.solutions_equal_on_short_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.solutions_equal_on_short_window

/-- info: 'Navier.Semantics.VolterraDiffusion.continuum_admissible_on_short_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.continuum_admissible_on_short_window

/-- info: 'Navier.Semantics.VolterraDiffusion.solutions_converge_of_uniform_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.solutions_converge_of_uniform_background
