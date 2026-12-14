import Navier.Semantics.VolterraPartitionSolutions
import Navier.Semantics.VolterraSchedule

/-! Requested-horizon refinement under the total positive-stock budget. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set HybridModel CoupledAmount DissolutionKinetics VolterraComparison
open CyclicTransport CyclicSpectrum FieldSampling
open scoped NNReal Topology

noncomputable section

/-- Local gains are derived from physical smoothing, with one schedule for every mesh. -/
theorem exists_refining_horizon_solutions_of_background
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
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor) :
    ∃ (reference : History T) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧ reference.background = background ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (initialField n) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (T : ℝ) →
        HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  let schedule := SmoothingSchedule.ofHorizon p r (2 * D / L ^ 2)
    ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ T
  have solutions := exists_refining_partitioned_solutions_of_background m D diffusion v
    transport volume position weights p r schedule.windows stock initialField field_nonnegative background error
    (by simpa only [schedule.endTime] using background_error) error_vanishes saturation conductance initial
    (by simpa only [schedule.endTime] using budget) schedule.mass
  rw [schedule.endTime] at solutions
  exact solutions

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_refining_horizon_solutions_of_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_refining_horizon_solutions_of_background
