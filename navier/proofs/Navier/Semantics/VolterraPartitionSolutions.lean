import Navier.Semantics.VolterraPartitionComparison
import Navier.Semantics.VolterraLocalSolutions

/-! Constructed finite-schedule ODE solutions and their physical continuum limit. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory DissolutionKinetics VolterraComparison CoupledAmount HybridModel
open CyclicTransport CyclicSpectrum FieldSampling
open scoped NNReal Topology

noncomputable section

/-- A finite schedule constructs both solutions and propagates every retained-memory error. -/
theorem exists_refining_partitioned_solutions_of_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (p : Law) (r : StockRange) (windows : List (Window p r)) (stock : ℝ)
    (initialField : ∀ n : ℕ, HybridModel.Field (n + 1))
    (field_nonnegative : ∀ n j, 0 ≤ initialField n j)
    (background : C(ℝ, ℝ)) (error : ℕ → ℝ≥0)
    (background_error : ∀ n t, t ∈ Icc 0 (Window.endTime 0 windows : ℝ) →
      |(m n).inverseVolume * sample (fun j => (m n).weight j ())
        (evolve (m n).transport t (initialField n)) - background t| ≤ error n)
    (error_vanishes : Tendsto (fun n => (error n : ℝ)) atTop (𝓝 0))
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : stock ≤ r.upper) (budget : (Window.endTime 0 windows : ℝ) * p.rateCap r < stock - r.floor)
    (window_mass : ∀ w ∈ windows, smoothingMass (2 * D / L ^ 2)
      ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩ w.duration ≤ w.kernelMass) :
    ∃ (reference : History (Window.endTime 0 windows)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧ reference.background = background ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (initialField n) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (Window.endTime 0 windows : ℝ) →
        HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (Window.endTime 0 windows : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (Window.endTime 0 windows : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  let H := Window.endTime 0 windows
  let length : {L : ℝ // 0 < L} := ⟨L, Fact.out⟩
  let C : ℝ≥0 := ⟨1 / L, div_nonneg zero_le_one (Fact.out : 0 < L).le⟩
  let mass (U : ℝ≥0) : ℝ≥0 :=
    ⟨smoothingMass (2 * D / L ^ 2) C U, smoothingMass_nonnegative _ _ U.coe_nonneg⟩
  have mass_bound n (U : ℝ≥0) : (∫ t in 0..(U : ℝ), |(m n).responseKernel () () t|) ≤ mass U := by
    have bound := (m n).responseKernel_smoothing_integral
      ((m n).diffusiveScaling_physical D diffusion v length (transport n) (volume n)) () () U.coe_nonneg
    rw [intervalIntegral.integral_comp_sub_left (f := fun u => |(m n).responseKernel () () u|),
      sub_self, sub_zero] at bound
    exact bound
  have stock_margin : 0 < stock - r.floor :=
    (mul_nonneg H.coe_nonneg (p.rateCap r).coe_nonneg).trans_lt budget
  have background_nonnegative t (ht : t ∈ Icc 0 (H : ℝ)) : 0 ≤ background t := by
    have lower n : -(error n : ℝ) ≤ background t := by
      have positive : 0 ≤ (m n).inverseVolume * sample (fun j => (m n).weight j ())
          (evolve (m n).transport t (initialField n)) := mul_nonneg (m n).inverseVolume.property.le
        (Finset.sum_nonneg (fun j _ => mul_nonneg ((m n).weight_nonneg j ())
          (evolve_nonnegative (m n).transport ht.1 (initialField n) (field_nonnegative n) j)))
      have bound := (abs_le.mp (background_error n t ht)).2
      linarith
    exact le_of_tendsto (by simpa only [neg_zero] using error_vanishes.neg) (Eventually.of_forall lower)
  let discrete n := fieldProblem (m n) 0 0 p r stock (initialField n) (field_nonnegative n)
    initial (by simpa using stock_margin) (by simp) (by simp)
  let continuum := continuumProblem D diffusion v length 0 p r stock background
    (fun t ht => background_nonnegative t ⟨ht.1, ht.2.trans H.coe_nonneg⟩)
    initial (by simpa using stock_margin) (by simp [smoothingMass_zero])
  let ca n := ContinuationChain.build windows (discrete n).solution (discrete n).solution_admissible
    (discrete n).solution_rate_continuous (discrete n).solution_rate_bound (discrete n).background.continuous
    (fun t ht => mul_nonneg (m n).inverseVolume.property.le
      (Finset.sum_nonneg (fun j _ => mul_nonneg ((m n).weight_nonneg j ())
        (evolve_nonnegative (m n).transport ht.1 (initialField n) (field_nonnegative n) j))))
    ((m n).responseKernel_continuous () () |>.intervalIntegrable 0 H)
    (fun _ ht => (m n).responseKernel_nonnegative () () ht.1) budget
    (fun w hw => (mass_bound n w.duration).trans (window_mass w hw))
  let cb := ContinuationChain.build windows continuum.solution continuum.solution_admissible
    continuum.solution_rate_continuous continuum.solution_rate_bound background.continuous
    background_nonnegative (continuumSelfKernel_integrable D diffusion v length H.coe_nonneg)
    (fun t ht => by
      rcases ht.1.eq_or_lt with zero | positive
      · simp [← zero, continuum, continuumProblem, continuumSelfKernel_zero]
      · exact continuumSelfKernel_nonnegative D diffusion v length positive)
    budget (fun w hw => (continuumSelfKernel_mass D diffusion v length w.duration.coe_nonneg).trans (window_mass w hw))
  let kernelError n : ℝ≥0 := ⟨∫ u in 0..(H : ℝ),
    |(m n).responseKernel () () u - continuumSelfKernel D v length u|,
    intervalIntegral.integral_nonneg H.coe_nonneg (fun _ _ => abs_nonneg _)⟩
  have kernel_limit : Tendsto (fun n => (kernelError n : ℝ)) atTop (𝓝 0) :=
    Model.selfResponse_deposit_integral_tendsto m D diffusion v transport volume () position weights H.coe_nonneg
  let prior n := p.sampleLip r * error n
  have prior_bound n t (ht : t ∈ Icc 0 (0 : ℝ)) :
      |(discrete n).solution.rate t - continuum.solution.rate t| ≤ prior n := by
    have time : t = 0 := le_antisymm ht.2 ht.1
    subst t
    rw [(discrete n).solution_rate_zero, continuum.solution_rate_zero]
    have range : r.Contains stock := ⟨by linarith, initial⟩
    have bound := p.rate_lipschitz r (c := (discrete n).background 0) range range
      (background_nonnegative 0 ⟨le_rfl, H.coe_nonneg⟩)
    simp only [sub_self, abs_zero, mul_zero, zero_add] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left (background_error n 0 ⟨le_rfl, H.coe_nonneg⟩) (p.sampleLip r).coe_nonneg)
  let joined n := Window.error 0 windows (mass H) 0 (error n) (kernelError n) (prior n)
  have joined_bound n t (ht : t ∈ Icc 0 (H : ℝ)) :
      |(ca n).history.rate t - cb.history.rate t| ≤ joined n :=
    (ca n).rate_difference cb (mass H) 0 (error n) (kernelError n) (prior n)
      ((m n).responseKernel_continuous () () |>.intervalIntegrable 0 H)
      (continuumSelfKernel_integrable D diffusion v length H.coe_nonneg)
      (mass_bound n H) le_rfl (background_error n)
      (by simp [discrete, continuum, fieldProblem, continuumProblem]) (prior_bound n) t ht
  have prior_limit : Tendsto (fun n => (prior n : ℝ)) atTop (𝓝 0) := by
    simpa only [prior, NNReal.coe_mul, mul_zero] using error_vanishes.const_mul (p.sampleLip r : ℝ)
  have joined_limit : Tendsto (fun n => (joined n : ℝ)) atTop (𝓝 0) :=
    Window.error_tendsto_zero 0 windows (mass H) (fun _ => 0) error kernelError prior
      tendsto_const_nhds error_vanishes kernel_limit prior_limit
  let x n := state (m n) (initialField n) stock (ca n).history.rate
  have rates n t (ht : t ∈ Icc 0 (H : ℝ)) : (m n).rate (x n t) () = (ca n).history.rate t := by
    rw [((ca n).admissible (discrete n).solution_admissible).equation t ht,
      p.coupled_rate (m n) () (saturation n) (conductance n),
      state_sample (m n) _ stock H _ (ca n).history.rate_continuous ht]
    have same : (ca n).history.initialStock = stock := (ca n).initialStock
    have bg := (ca n).background
    have ker := (ca n).kernel
    change p.rate _ _ = p.rate _ _
    congr 1
    · exact congrArg (fun s => s - ∫ u in 0..t, (ca n).history.rate u) same.symm
    · unfold History.sample
      rw [bg, ker]
      rfl
  refine ⟨cb.history, x, cb.initialStock, cb.background, cb.kernel,
    cb.admissible continuum.solution_admissible, ?_, ?_, ?_⟩
  · intro n
    exact state_zero (m n) _ _ _
  · intro n t ht
    exact (ca n).state_derivative (discrete n).solution_admissible (m n) (initialField n)
      (fun _ => rfl) rfl (saturation n) (conductance n) ht
  · intro ε positive
    have stock_limit : Tendsto (fun n => (H : ℝ) * joined n) atTop (𝓝 0) := by
      simpa only [mul_zero] using joined_limit.const_mul (H : ℝ)
    filter_upwards [(tendsto_order.mp joined_limit).2 ε positive,
      (tendsto_order.mp stock_limit).2 ε positive] with n hn hs
    intro t ht
    rw [rates n t ht]
    refine ⟨(joined_bound n t ht).trans_lt hn, ?_⟩
    have bound := stock_difference (ca n).history cb.history ht
      (fun u hu => joined_bound n u ⟨hu.1, hu.2.trans ht.2⟩)
    have sa : (ca n).history.initialStock = stock := (ca n).initialStock
    have sb : cb.history.initialStock = stock := cb.initialStock
    rw [sa, sb, sub_self, abs_zero, zero_add] at bound
    change |stock - (∫ u in 0..t, (ca n).history.rate u) - cb.history.stock t| < ε
    rw [History.stock, sa] at bound
    exact (bound.trans (mul_le_mul_of_nonneg_right ht.2 (joined n).coe_nonneg)).trans_lt hs

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_refining_partitioned_solutions_of_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_refining_partitioned_solutions_of_background
