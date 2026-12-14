import Navier.Semantics.VolterraExistence
import Navier.Semantics.VolterraInitialValue

/-! Constructed local ODE solutions and their one-dimensional continuum limit. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory DissolutionKinetics VolterraComparison CoupledAmount HybridModel
open CyclicTransport CyclicSpectrum FieldSampling
open scoped NNReal Topology

noncomputable section

def continuumProblem (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (T : ℝ≥0) (p : Law) (r : StockRange)
    (stock : ℝ) (background : C(ℝ, ℝ))
    (nonnegative : ∀ t ∈ Icc 0 (T : ℝ), 0 ≤ background t)
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor)
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r *
      smoothingMass (2 * D / (length : ℝ) ^ 2) ⟨1 / length, div_nonneg zero_le_one length.property.le⟩ T < 1) :
    Problem T where
  law := p
  stocks := r
  initialStock := stock
  initial_upper := initial
  depletion := budget
  background := background
  background_nonnegative := nonnegative
  kernel := continuumSelfKernel D v length
  kernel_integrable := continuumSelfKernel_integrable D diffusion v length T.coe_nonneg
  kernel_nonnegative t ht := by
    rcases ht.1.eq_or_lt with zero | positive
    · simp [← zero, continuumSelfKernel_zero]
    · exact continuumSelfKernel_nonnegative D diffusion v length positive
  kernelMass := ⟨_, smoothingMass_nonnegative _ _ T.coe_nonneg⟩
  kernel_mass := continuumSelfKernel_mass D diffusion v length T.coe_nonneg
  gain := gain

def fieldProblem {cells : ℕ} (m : Model cells Unit) (T kernelMass : ℝ≥0)
    (p : Law) (r : StockRange) (stock : ℝ) (initialField : Field cells)
    (field_nonnegative : ∀ j, 0 ≤ initialField j)
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor)
    (mass : (∫ t in 0..(T : ℝ), |m.responseKernel () () t|) ≤ kernelMass)
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r * kernelMass < 1) : Problem T where
  law := p
  stocks := r
  initialStock := stock
  initial_upper := initial
  depletion := budget
  background := ⟨fun t => m.inverseVolume * sample (fun j => m.weight j ())
    (evolve m.transport t initialField),
    (sample_continuous m.transport (fun j => m.weight j ()) initialField).const_mul _⟩
  background_nonnegative _ ht := mul_nonneg m.inverseVolume.property.le
    (Finset.sum_nonneg (fun j _ => mul_nonneg (m.weight_nonneg j ())
      (evolve_nonnegative m.transport ht.1 initialField field_nonnegative j)))
  kernel := m.responseKernel () ()
  kernel_integrable := (m.responseKernel_continuous () ()).intervalIntegrable 0 T
  kernel_nonnegative _ ht := m.responseKernel_nonnegative () () ht.1
  kernelMass := kernelMass
  kernel_mass := mass
  gain := gain

/-- Matching the history data transfers its fixed-point law to the actual finite-grid ODE. -/
theorem solution_state_derivative {cells : ℕ} {T : ℝ≥0} (m : Model cells Unit) (p : Problem T)
    (initial : Field cells)
    (background : ∀ t, p.background t = m.inverseVolume *
      FieldSampling.sample (fun j => m.weight j ()) (evolve m.transport t initial))
    (kernel : p.kernel = m.responseKernel () ())
    (saturation : m.saturation = p.law.saturation)
    (conductance : ∀ s, m.conductance () s = p.law.coefficient * s ^ (1 / 3 : ℝ))
    {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    HasDerivWithinAt (state m initial p.initialStock p.solution.rate)
      (m.rhs (state m initial p.initialStock p.solution.rate t)) (Icc 0 (T : ℝ)) t := by
  exact admitted_state_derivative m p.law p.stocks p.solution p.solution_admissible initial
    background kernel saturation conductance time

/-- Existence and uniform rate/stock refinement on a shared admissible time window. -/
theorem exists_refining_solutions_of_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T : ℝ≥0) (p : Law) (r : StockRange) (stock : ℝ)
    (initialField : ∀ n : ℕ, HybridModel.Field (n + 1))
    (field_nonnegative : ∀ n j, 0 ≤ initialField n j)
    (background : C(ℝ, ℝ)) (error : ℕ → ℝ≥0)
    (background_error : ∀ n t, t ∈ Icc 0 (T : ℝ) →
      |(m n).inverseVolume * sample (fun j => (m n).weight j ())
        (evolve (m n).transport t (initialField n)) - background t| ≤ error n)
    (error_vanishes : Tendsto (fun n => (error n : ℝ)) atTop (𝓝 0))
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor)
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r *
      smoothingMass (2 * D / L ^ 2) ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ T < 1) :
    ∃ (reference : History T) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧ reference.background = background ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (initialField n) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (T : ℝ) →
        HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  let length : {L : ℝ // 0 < L} := ⟨L, Fact.out⟩
  let C : ℝ≥0 := ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩
  let mass : ℝ≥0 := ⟨smoothingMass (2 * D / L ^ 2) C T, smoothingMass_nonnegative _ _ T.coe_nonneg⟩
  have mass_bound n : (∫ t in 0..(T : ℝ), |(m n).responseKernel () () t|) ≤ mass := by
    have bound := (m n).responseKernel_smoothing_integral
      ((m n).diffusiveScaling_physical D diffusion v length (transport n) (volume n)) () () T.coe_nonneg
    rw [intervalIntegral.integral_comp_sub_left (f := fun u => |(m n).responseKernel () () u|),
      sub_self, sub_zero] at bound
    exact bound
  let discrete n := fieldProblem (m n) T mass p r stock (initialField n) (field_nonnegative n)
    initial budget (mass_bound n) gain
  have background_nonnegative t (ht : t ∈ Icc 0 (T : ℝ)) : 0 ≤ background t := by
    have lower n : -(error n : ℝ) ≤ background t := by
      have positive := (discrete n).background_nonnegative t ht
      have bound := (abs_le.mp (background_error n t ht)).2
      change 0 ≤ (m n).inverseVolume * sample (fun j => (m n).weight j ())
        (evolve (m n).transport t (initialField n)) at positive
      linarith
    exact le_of_tendsto (by simpa only [neg_zero] using error_vanishes.neg)
      (Eventually.of_forall lower)
  let continuum := continuumProblem D diffusion v length T p r stock
    background background_nonnegative initial budget gain
  let reference := continuum.solution
  let x n := state (m n) (initialField n) stock (discrete n).solution.rate
  have rates n t (ht : t ∈ Icc 0 (T : ℝ)) : (m n).rate (x n t) () = (discrete n).solution.rate t := by
    rw [(discrete n).solution_admissible.equation t ht, p.coupled_rate (m n) () (saturation n) (conductance n),
      state_sample (m n) _ stock T _ (discrete n).solution.rate_continuous ht]
    congr 1
  refine ⟨reference, x, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact continuum.solution_admissible
  · intro n
    exact state_zero (m n) _ _ _
  · intro n t ht
    exact solution_state_derivative (m n) (discrete n) _ (fun _ => rfl) rfl (saturation n) (conductance n) ht
  · intro ε positive
    have limit := histories_converge_of_physical_self_kernel m D diffusion v transport volume position weights T p r
      (fun n => (discrete n).solution) reference (fun n => (discrete n).solution_admissible)
      continuum.solution_admissible (fun _ => rfl) rfl (fun _ => 0) error
      (by intro n; simp [discrete, reference, continuum, fieldProblem, continuumProblem])
      (by intro n t ht; exact background_error n t ht)
      tendsto_const_nhds error_vanishes gain positive
    filter_upwards [limit] with n hn
    intro t ht
    rw [rates n t ht]
    exact hn t ht


/-- Existence and uniform rate/stock refinement on a shared admissible time window. -/
theorem exists_refining_solutions_of_uniform_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T : ℝ≥0) (p : Law) (r : StockRange) (stock : ℝ) (concentration : ℝ≥0)
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor)
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r *
      smoothingMass (2 * D / L ^ 2) ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ T < 1) :
    ∃ (reference : History T) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧ reference.background = (fun _ => (concentration : ℝ)) ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (fun _ => (concentration : ℝ) / (m n).inverseVolume) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (T : ℝ) →
        HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  apply exists_refining_solutions_of_background m D diffusion v transport volume position weights T p r stock
    (fun n _ => (concentration : ℝ) / (m n).inverseVolume)
    (fun n _ => div_nonneg concentration.coe_nonneg (m n).inverseVolume.property.le)
    ⟨fun _ => concentration, continuous_const⟩ (fun _ => 0) ?_ tendsto_const_nhds
    saturation conductance initial budget gain
  intro n t _
  have background := responseHistory_uniform_background (m n) concentration stock T
    (fun _ => 0) continuousOn_const t
  change |(m n).inverseVolume * sample (fun j => (m n).weight j ())
    (evolve (m n).transport t (fun _ => (concentration : ℝ) / (m n).inverseVolume)) - concentration| ≤ 0
  change (m n).inverseVolume * sample (fun j => (m n).weight j ())
    (evolve (m n).transport t (fun _ => (concentration : ℝ) / (m n).inverseVolume)) = concentration at background
  rw [background, sub_self, abs_zero]

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.continuumProblem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.continuumProblem

/-- info: 'Navier.Semantics.VolterraDiffusion.fieldProblem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.fieldProblem

/-- info: 'Navier.Semantics.VolterraDiffusion.solution_state_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.solution_state_derivative

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_refining_solutions_of_uniform_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_refining_solutions_of_uniform_background

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_refining_solutions_of_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_refining_solutions_of_background
