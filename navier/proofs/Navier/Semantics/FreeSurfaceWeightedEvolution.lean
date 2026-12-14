import Navier.Semantics.FreeSurfaceWeightedStateSpace
import Navier.Semantics.FreeSurfaceGlobalEnergy

/-! Physical s=2 input data and diagonal transport of actual weak solutions. -/

namespace Navier.Semantics.FreeSurfaceWeightedEvolution

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace FreeSurfaceCountableEnergy
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative formPivot)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTractionContinuous
open scoped Topology ENNReal BigOperators ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem physicalLoad_smul (p : Point) (k : Frequency) (c : ℝ)
    (n l t : ℝ → PhaseVector) (r : ℝ) :
    physicalLoad p k (fun r => c • n r) (fun r => c • l r) (fun r => c • t r) r =
      c • physicalLoad p k n l t r := by
  simp only [physicalLoad, FreeSurfaceModeTraction.tractionLoad, map_smul, smul_add]

theorem budget_smul (p : Point) (k : Frequency) (c : ℝ)
    (n l t : ℝ → PhaseVector) (r : ℝ) :
    tractionBudgetDensity p k (fun r => c • n r) (fun r => c • l r) (fun r => c • t r) r =
      c ^ 2 * tractionBudgetDensity p k n l t r := by
  simp only [tractionBudgetDensity, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

structure Input (p : Point) (a b : ℝ) where
  normal : Index → ℝ → PhaseVector
  longitudinal : Index → ℝ → PhaseVector
  transverse : Index → ℝ → PhaseVector
  normal_memL2 : ∀ i, MemLp (normal i) 2 (timeMeasure a b)
  longitudinal_memL2 : ∀ i, MemLp (longitudinal i) 2 (timeMeasure a b)
  transverse_memL2 : ∀ i, MemLp (transverse i) 2 (timeMeasure a b)
  budget_summable : Summable (fun i => ∫ r, weight i ^ 2 *
    tractionBudgetDensity p (frequency i) (normal i) (longitudinal i) (transverse i) r ∂timeMeasure a b)

def budgetDensity {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) (r : ℝ) : ℝ :=
  weight i ^ 2 * tractionBudgetDensity p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i) r

theorem budgetDensity_physical_weights {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) (r : ℝ) :
    budgetDensity f i r = weight i ^ 2 *
      ((‖f.normal i r‖ ^ 2 + ‖f.longitudinal i r‖ ^ 2) / (2 * p.1.viscosity * waveNumber (frequency i)) +
        ‖f.transverse i r‖ ^ 2 / (p.1.viscosity * waveNumber (frequency i))) := rfl

def scaledInput {p : Point} {a b : ℝ} (f : Input p a b) : FreeSurfaceGlobalTraction.Input p a b where
  normal := fun i r => weight i • f.normal i r
  longitudinal := fun i r => weight i • f.longitudinal i r
  transverse := fun i r => weight i • f.transverse i r
  normal_memL2 := fun i => (f.normal_memL2 i).const_smul (weight i)
  longitudinal_memL2 := fun i => (f.longitudinal_memL2 i).const_smul (weight i)
  transverse_memL2 := fun i => (f.transverse_memL2 i).const_smul (weight i)
  budget_summable := by simpa only [budget_smul] using f.budget_summable

theorem scaled_budgetDensity {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) (r : ℝ) :
    FreeSurfaceGlobalTraction.budgetDensity (scaledInput f) i r = budgetDensity f i r :=
  budget_smul p (frequency i) (weight i) (f.normal i) (f.longitudinal i) (f.transverse i) r

theorem scaled_modalLoad {p : Point} {a b : ℝ} (f : Input p a b) (i : Index) (r : ℝ) :
    FreeSurfaceGlobalTraction.modalLoad (scaledInput f) i r =
      weight i • physicalLoad p (frequency i) (f.normal i) (f.longitudinal i) (f.transverse i) r :=
  physicalLoad_smul p (frequency i) (weight i) (f.normal i) (f.longitudinal i) (f.transverse i) r

theorem unscale_budget (p : Point) (i : Index) (n l t : ℝ → PhaseVector) (r : ℝ) :
    weight i ^ 2 * tractionBudgetDensity p (frequency i)
      (fun r => (weight i)⁻¹ • n r) (fun r => (weight i)⁻¹ • l r) (fun r => (weight i)⁻¹ • t r) r =
        tractionBudgetDensity p (frequency i) n l t r := by
  rw [budget_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (weight_ne_zero i), one_pow, one_mul]

def ofScaledInput {p : Point} {a b : ℝ} (f : FreeSurfaceGlobalTraction.Input p a b) : Input p a b where
  normal := fun i r => (weight i)⁻¹ • f.normal i r
  longitudinal := fun i r => (weight i)⁻¹ • f.longitudinal i r
  transverse := fun i r => (weight i)⁻¹ • f.transverse i r
  normal_memL2 := fun i => (f.normal_memL2 i).const_smul ((weight i)⁻¹)
  longitudinal_memL2 := fun i => (f.longitudinal_memL2 i).const_smul ((weight i)⁻¹)
  transverse_memL2 := fun i => (f.transverse_memL2 i).const_smul ((weight i)⁻¹)
  budget_summable := by simpa only [unscale_budget] using f.budget_summable

def eraseInput {p : Point} {a b : ℝ} (f : Input p a b) : FreeSurfaceGlobalTraction.Input p a b where
  normal := f.normal
  longitudinal := f.longitudinal
  transverse := f.transverse
  normal_memL2 := f.normal_memL2
  longitudinal_memL2 := f.longitudinal_memL2
  transverse_memL2 := f.transverse_memL2
  budget_summable := by
    have integrable (i : Index) := tractionBudgetDensity_integrable p (frequency i)
      (f.normal_memL2 i) (f.longitudinal_memL2 i) (f.transverse_memL2 i)
    have nonnegative (i : Index) (r : ℝ) : 0 ≤ tractionBudgetDensity p (frequency i)
        (f.normal i) (f.longitudinal i) (f.transverse i) r := by
      have μ := p.2.viscosity
      have κ := waveNumber_pos (frequency i)
      unfold tractionBudgetDensity
      positivity
    have pointwise (i : Index) (r : ℝ) : tractionBudgetDensity p (frequency i)
        (f.normal i) (f.longitudinal i) (f.transverse i) r ≤ budgetDensity f i r := by
      have w : 1 ≤ weight i ^ 2 := by nlinarith [weight_ge_one i]
      exact le_mul_of_one_le_left (nonnegative i r) w
    exact Summable.of_nonneg_of_le (fun i => integral_nonneg (nonnegative i))
      (fun i => integral_mono (integrable i)
        (show Integrable (fun r => weight i ^ 2 * tractionBudgetDensity p (frequency i)
          (f.normal i) (f.longitudinal i) (f.transverse i) r) (timeMeasure a b) from
            (integrable i).const_mul (weight i ^ 2)) (pointwise i))
      f.budget_summable

theorem weak_derivative_smul (p : Point) (k : Frequency) {a b : ℝ} (c : ℝ)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (weak : HasWeakTimeDerivative p k a b u g) :
    HasWeakTimeDerivative p k a b (fun r => c • u r) (fun r => c • g r) := by
  apply (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mpr
  intro θ smooth compact support
  have original := (FreeSurfaceModeWeakEnergy.hasWeakTimeDerivative_iff p k a b _ _).mp weak
    θ smooth compact support
  simp_rw [map_smul, smul_comm (deriv θ _) c, smul_comm (θ _) c]
  rw [integral_smul, integral_smul, original, smul_neg]

theorem evolutionRhs_smul (p : Point) (k : Frequency) (c : ℝ)
    (f : ℝ → StrongDual ℝ (V p k)) (u : ℝ → W p k) (r : ℝ) :
    evolutionRhs p k (fun r => c • f r) (fun r => c • u r) r =
      c • evolutionRhs p k f u r := by
  simp only [evolutionRhs, map_smul, smul_sub]

/-- The stored solution is scaled; raw and erasedSolution expose actual physical histories. -/
structure Solution {p : Point} {a b : ℝ} (f : Input p a b) (initial : State p) where
  scaled : FreeSurfaceGlobalEvolution.Solution (scaledInput f) initial.scaled

def trace {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (r : ℝ) : State p := ⟨solution.scaled.trace r⟩

def raw {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) (r : ℝ) : W p (frequency i) :=
  (weight i)⁻¹ • solution.scaled.raw i r

theorem scale_raw {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) (r : ℝ) :
    weight i • raw solution i r = solution.scaled.raw i r := by
  rw [raw, smul_smul, mul_inv_cancel₀ (weight_ne_zero i), one_smul]

def erasedSolution {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) : FreeSurfaceGlobalEvolution.Solution (eraseInput f) (erase p initial) where
  raw := raw solution
  trace := fun r => erase p (trace solution r)
  raw_memL2 := fun i => (solution.scaled.raw_memL2 i).const_smul ((weight i)⁻¹)
  equation := fun i => by
    have weak := weak_derivative_smul p (frequency i) ((weight i)⁻¹) (solution.scaled.equation i)
    have load (r : ℝ) : (weight i)⁻¹ • FreeSurfaceGlobalTraction.modalLoad (scaledInput f) i r =
        FreeSurfaceGlobalTraction.modalLoad (eraseInput f) i r := by
      rw [scaled_modalLoad, smul_smul, inv_mul_cancel₀ (weight_ne_zero i), one_smul]
      rfl
    have rhs : (fun r => (weight i)⁻¹ • evolutionRhs p (frequency i)
        (FreeSurfaceGlobalTraction.modalLoad (scaledInput f) i) (solution.scaled.raw i) r) =
        evolutionRhs p (frequency i) (FreeSurfaceGlobalTraction.modalLoad (eraseInput f) i)
          (raw solution i) := by
      funext r
      rw [← evolutionRhs_smul]
      congr 1
      funext s
      exact load s
    rw [rhs] at weak
    exact weak
  continuous := (erase p).continuous.comp_continuousOn
    ((scaling p).symm.continuous.comp_continuousOn solution.scaled.continuous)
  trace_ae := fun i => by
    filter_upwards [solution.scaled.trace_ae i] with r hr
    change (weight i)⁻¹ • solution.scaled.trace r i =
      stateInclusion p (frequency i) ((weight i)⁻¹ • solution.scaled.raw i r)
    rw [hr, map_smul]
  initial_eq := congrArg (fun x : FreeSurfaceGlobalStateSpace.State p => erase p ⟨x⟩) solution.scaled.initial_eq

theorem erasedSolution_trace {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (r : ℝ) :
    (erasedSolution solution).trace r = erase p (trace solution r) := rfl

theorem erasedSolution_raw {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) : (erasedSolution solution).raw i = raw solution i := rfl

theorem physical_equation {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) :
    HasWeakTimeDerivative p (frequency i) a b (raw solution i)
      (evolutionRhs p (frequency i) (physicalLoad p (frequency i)
        (f.normal i) (f.longitudinal i) (f.transverse i)) (raw solution i)) :=
  (erasedSolution solution).equation i

theorem physical_trace_ae {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
    (solution : Solution f initial) (i : Index) :
    (fun r => physicalCoordinate p (trace solution r) i) =ᵐ[timeMeasure a b]
      fun r => stateInclusion p (frequency i) (raw solution i r) :=
  (erasedSolution solution).trace_ae i

theorem solution_exists (p : Point) (a b : ℝ) (ordered : a < b)
    (f : Input p a b) (initial : State p) :
    ∃ solution : Solution f initial, ContinuousOn (trace solution) (Icc a b) ∧
      trace solution a = initial ∧ (∀ r, r ∉ Icc a b → trace solution r = 0) := by
  obtain ⟨solution, outside⟩ := FreeSurfaceGlobalEvolution.solution_exists p a b ordered (scaledInput f) initial.scaled
  refine ⟨⟨solution⟩, (scaling p).symm.continuous.comp_continuousOn solution.continuous,
    congrArg State.mk solution.initial_eq, ?_⟩
  intro r hr
  change State.mk (solution.trace r) = 0
  rw [outside r hr]
  rfl

theorem solution_unique {p : Point} {a b : ℝ} (ordered : a < b) {f : Input p a b}
    {initial : State p} (u v : Solution f initial) :
    EqOn (trace u) (trace v) (Icc a b) ∧ (∀ i, raw u i =ᵐ[timeMeasure a b] raw v i) := by
  have same := FreeSurfaceGlobalEvolution.solution_unique ordered u.scaled v.scaled
  refine ⟨fun r hr => congrArg State.mk (same.1 hr), ?_⟩
  intro i
  filter_upwards [same.2 i] with r hr
  exact congrArg (fun z : W p (frequency i) => (weight i)⁻¹ • z) hr

end
end Navier.Semantics.FreeSurfaceWeightedEvolution
