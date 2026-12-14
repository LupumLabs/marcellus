import Navier.Semantics.VolterraPartitionSolutions

/-! Constructed ODE and continuum refinement across two local windows. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory DissolutionKinetics VolterraComparison CoupledAmount HybridModel
open CyclicTransport CyclicSpectrum FieldSampling
open scoped NNReal Topology

noncomputable section

/-- Each window has its own contraction budget; all earlier emissions remain in the second. -/
theorem exists_refining_continued_solutions_of_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T S : ℝ≥0) (p : Law) (r : StockRange) (stock : ℝ)
    (initialField : ∀ n : ℕ, HybridModel.Field (n + 1))
    (field_nonnegative : ∀ n j, 0 ≤ initialField n j)
    (background : C(ℝ, ℝ)) (error : ℕ → ℝ≥0)
    (background_error : ∀ n t, t ∈ Icc 0 (T + S : ℝ) →
      |(m n).inverseVolume * sample (fun j => (m n).weight j ())
        (evolve (m n).transport t (initialField n)) - background t| ≤ error n)
    (error_vanishes : Tendsto (fun n => (error n : ℝ)) atTop (𝓝 0))
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : stock ≤ r.upper) (budget : (T + S : ℝ) * p.rateCap r < stock - r.floor)
    (first_gain : (p.stockLip r : ℝ) * T + p.sampleLip r *
      smoothingMass (2 * D / L ^ 2) ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ T < 1)
    (next_gain : (p.stockLip r : ℝ) * S + p.sampleLip r *
      smoothingMass (2 * D / L ^ 2) ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ S < 1) :
    ∃ (reference : History (T + S : ℝ≥0)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧ reference.background = background ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (initialField n) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (T + S : ℝ) →
        HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T + S : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T + S : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  let first : Window p r := ⟨T, ⟨smoothingMass (2 * D / L ^ 2)
    ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ T, smoothingMass_nonnegative _ _ T.coe_nonneg⟩, first_gain⟩
  let second : Window p r := ⟨S, ⟨smoothingMass (2 * D / L ^ 2)
    ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ S, smoothingMass_nonnegative _ _ S.coe_nonneg⟩, next_gain⟩
  have result := exists_refining_partitioned_solutions_of_background m D diffusion v transport volume position weights
    p r [first, second] stock initialField field_nonnegative background error
    (by simpa only [Window.endTime, first, second, zero_add, NNReal.coe_add] using background_error)
    error_vanishes saturation conductance initial
    (by simpa only [Window.endTime, first, second, zero_add, NNReal.coe_add] using budget)
    (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact le_rfl)
  have elapsed : Window.endTime 0 [first, second] = T + S := by simp [Window.endTime, first, second]
  rw [elapsed] at result
  simpa only [NNReal.coe_add] using result

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_refining_continued_solutions_of_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_refining_continued_solutions_of_background
