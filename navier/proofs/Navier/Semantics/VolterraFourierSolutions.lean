import Navier.Semantics.FourierBackground
import Navier.Semantics.VolterraContinuedSolutions
import Navier.Semantics.VolterraHorizonSolutions

/-! Constructed nonlinear ODE refinement from a nonnegative, nonuniform initial profile. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set HybridModel CoupledAmount DissolutionKinetics VolterraComparison
open CyclicTransport CyclicSpectrum FieldSampling
open scoped NNReal Topology

noncomputable section

/-- Existence and uniform rate/stock refinement on a shared admissible time window. -/
theorem exists_refining_solutions_of_fourier_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T : ℝ≥0) (p : Law) (r : StockRange) (stock : ℝ) (profile : FourierBackground.Profile)
    (nonnegative : ∀ x, 0 ≤ profile.density ⟨L, Fact.out⟩ x)
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor)
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r *
      smoothingMass (2 * D / L ^ 2) ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ T < 1) :
    ∃ (reference : History T) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧ reference.background = profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (profile.initialAmount (m n).inverseVolume) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (T : ℝ) →
        HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  apply exists_refining_solutions_of_background m D diffusion v transport volume position weights T p r stock
    (fun n => profile.initialAmount (m n).inverseVolume)
    (fun n => profile.initialAmount_nonnegative ⟨L, Fact.out⟩ (m n).inverseVolume nonnegative)
    (profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ))
    (fun n => profile.error (n + 1) D v ⟨L, Fact.out⟩ T) ?_
    (profile.error_tendsto_zero D v ⟨L, Fact.out⟩ T) saturation conductance initial budget gain
  intro n t ht
  rw [transport n, weights n]
  exact profile.background_error D v T position (m n).inverseVolume ht


/-- Retained-memory refinement requires only a contraction condition on each window. -/
theorem exists_refining_continued_solutions_of_fourier_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T S : ℝ≥0) (p : Law) (r : StockRange) (stock : ℝ) (profile : FourierBackground.Profile)
    (nonnegative : ∀ x, 0 ≤ profile.density ⟨L, Fact.out⟩ x)
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : stock ≤ r.upper) (budget : (T + S : ℝ) * p.rateCap r < stock - r.floor)
    (first_gain : (p.stockLip r : ℝ) * T + p.sampleLip r *
      smoothingMass (2 * D / L ^ 2) ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ T < 1)
    (next_gain : (p.stockLip r : ℝ) * S + p.sampleLip r *
      smoothingMass (2 * D / L ^ 2) ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ S < 1) :
    ∃ (reference : History (T + S : ℝ≥0)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧ reference.background = profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (profile.initialAmount (m n).inverseVolume) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (T + S : ℝ) →
        HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T + S : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T + S : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  apply exists_refining_continued_solutions_of_background m D diffusion v transport volume position weights T S p r stock
    (fun n => profile.initialAmount (m n).inverseVolume)
    (fun n => profile.initialAmount_nonnegative ⟨L, Fact.out⟩ (m n).inverseVolume nonnegative)
    (profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ))
    (fun n => profile.error (n + 1) D v ⟨L, Fact.out⟩ (T + S)) ?_
    (profile.error_tendsto_zero D v ⟨L, Fact.out⟩ (T + S)) saturation conductance initial budget first_gain next_gain
  intro n t ht
  rw [transport n, weights n]
  exact profile.background_error D v (T + S) position (m n).inverseVolume ht


/-- A finite schedule refines the physical ODE from a nonnegative Fourier profile. -/
theorem exists_refining_partitioned_solutions_of_fourier_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (p : Law) (r : StockRange) (windows : List (Window p r)) (stock : ℝ) (profile : FourierBackground.Profile)
    (nonnegative : ∀ x, 0 ≤ profile.density ⟨L, Fact.out⟩ x)
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : stock ≤ r.upper) (budget : (Window.endTime 0 windows : ℝ) * p.rateCap r < stock - r.floor)
    (window_mass : ∀ w ∈ windows, smoothingMass (2 * D / L ^ 2)
      ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ w.duration ≤ w.kernelMass) :
    ∃ (reference : History (Window.endTime 0 windows)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧ reference.background = profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (profile.initialAmount (m n).inverseVolume) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (Window.endTime 0 windows : ℝ) →
        HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (Window.endTime 0 windows : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (Window.endTime 0 windows : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  apply exists_refining_partitioned_solutions_of_background m D diffusion v transport volume position weights p r windows stock
    (fun n => profile.initialAmount (m n).inverseVolume)
    (fun n => profile.initialAmount_nonnegative ⟨L, Fact.out⟩ (m n).inverseVolume nonnegative)
    (profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ))
    (fun n => profile.error (n + 1) D v ⟨L, Fact.out⟩ (Window.endTime 0 windows)) ?_
    (profile.error_tendsto_zero D v ⟨L, Fact.out⟩ (Window.endTime 0 windows)) saturation conductance initial budget window_mass
  intro n t ht
  rw [transport n, weights n]
  exact profile.background_error D v (Window.endTime 0 windows) position (m n).inverseVolume ht


/-- The requested horizon needs a stock budget, with no caller-supplied gain or schedule. -/
theorem exists_refining_horizon_solutions_of_fourier_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T : ℝ≥0) (p : Law) (r : StockRange) (stock : ℝ) (profile : FourierBackground.Profile)
    (nonnegative : ∀ x, 0 ≤ profile.density ⟨L, Fact.out⟩ x)
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor) :
    ∃ (reference : History T) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧ reference.background = profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (profile.initialAmount (m n).inverseVolume) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (T : ℝ) →
        HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  apply exists_refining_horizon_solutions_of_background m D diffusion v transport volume position weights T p r stock
    (fun n => profile.initialAmount (m n).inverseVolume)
    (fun n => profile.initialAmount_nonnegative ⟨L, Fact.out⟩ (m n).inverseVolume nonnegative)
    (profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ))
    (fun n => profile.error (n + 1) D v ⟨L, Fact.out⟩ T) ?_
    (profile.error_tendsto_zero D v ⟨L, Fact.out⟩ T) saturation conductance initial budget
  intro n t ht
  rw [transport n, weights n]
  exact profile.background_error D v T position (m n).inverseVolume ht


end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_refining_solutions_of_fourier_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_refining_solutions_of_fourier_background

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_refining_continued_solutions_of_fourier_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_refining_continued_solutions_of_fourier_background

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_refining_partitioned_solutions_of_fourier_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_refining_partitioned_solutions_of_fourier_background

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_refining_horizon_solutions_of_fourier_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_refining_horizon_solutions_of_fourier_background
