import Navier.Semantics.FreeSurfaceModeWeakUniqueness
import Navier.Semantics.FreeSurfaceModeTraction

/-! Continuous admissibility of prescribed physical temporal L2 tractions.
The solution is constructed from the actual modal implicit histories, with
arbitrary kinetic initial data and tangential input only in the form dual. -/

namespace Navier.Semantics.FreeSurfaceModeTractionContinuous

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTraction
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def physicalLoad (p : Point) (k : Frequency) (n l t : ℝ → PhaseVector)
    (r : ℝ) : StrongDual ℝ (V p k) := tractionLoad p k (n r) (l r) (t r)

theorem physicalLoad_memL2 (p : Point) (k : Frequency) {a b : ℝ}
    {n l t : ℝ → PhaseVector}
    (hn : MemLp n 2 (timeMeasure a b)) (hl : MemLp l 2 (timeMeasure a b))
    (ht : MemLp t 2 (timeMeasure a b)) :
    MemLp (physicalLoad p k n l t) 2 (timeMeasure a b) :=
  (((normalLoad p k).comp_memLp' hn).add ((longitudinalLoad p k).comp_memLp' hl)).add
    ((transverseLoad p k).comp_memLp' ht)

def physicalWork (p : Point) (k : Frequency) (n l t : ℝ → PhaseVector)
    (u : ℝ → W p k) (r : ℝ) : ℝ :=
  inner ℝ (n r) (normalVelocityTrace p k (formVelocity p k (u r))) +
    inner ℝ (l r) (longitudinalVelocityTrace p k (formVelocity p k (u r))) +
    inner ℝ (t r) (transverseVelocityTrace p k (formVelocity p k (u r)))

theorem physicalLoad_work (p : Point) (k : Frequency) (n l t : ℝ → PhaseVector)
    (u : ℝ → W p k) (r : ℝ) :
    physicalLoad p k n l t r (formVelocity p k (u r)) = physicalWork p k n l t u r := rfl

def tractionBudgetDensity (p : Point) (k : Frequency) (n l t : ℝ → PhaseVector)
    (r : ℝ) : ℝ :=
  (‖n r‖ ^ 2 + ‖l r‖ ^ 2) / (2 * p.1.viscosity * waveNumber k) +
    ‖t r‖ ^ 2 / (p.1.viscosity * waveNumber k)

theorem physicalLoad_norm_sq_le (p : Point) (k : Frequency) (n l t : ℝ → PhaseVector)
    (r : ℝ) : ‖physicalLoad p k n l t r‖ ^ 2 ≤ tractionBudgetDensity p k n l t r :=
  tractionLoad_norm_sq_le p k (n r) (l r) (t r)

theorem tractionBudgetDensity_integrable (p : Point) (k : Frequency) {a b : ℝ}
    {n l t : ℝ → PhaseVector}
    (hn : MemLp n 2 (timeMeasure a b)) (hl : MemLp l 2 (timeMeasure a b))
    (ht : MemLp t 2 (timeMeasure a b)) :
    Integrable (tractionBudgetDensity p k n l t) (timeMeasure a b) :=
  (((hn.integrable_norm_pow (by norm_num)).add (hl.integrable_norm_pow (by norm_num))).div_const
    (2 * p.1.viscosity * waveNumber k)).add
      ((ht.integrable_norm_pow (by norm_num)).div_const (p.1.viscosity * waveNumber k))

private theorem intervalIntegrable_of_time {E : Type*} [NormedAddCommGroup E]
    {a b s t : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  change IntegrableOn f (Icc a b) at hf
  exact hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))

/-- The boundary work maps retain the physical channels and their real phases. -/
theorem physical_energy_identity (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {n l t : ℝ → PhaseVector} {u : ℝ → W p k} (U : ℝ → X p k)
    (hn : MemLp n 2 (timeMeasure a b)) (hl : MemLp l 2 (timeMeasure a b))
    (ht : MemLp t 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (physicalLoad p k n l t) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) :
    ∀ s ∈ Icc a b, ∀ r ∈ Icc a b,
      ‖U r‖ ^ 2 - ‖U s‖ ^ 2 + 2 * ∫ x in s..r, ‖formVelocity p k (u x)‖ ^ 2 =
        2 * ∫ x in s..r, physicalWork p k n l t u x :=
  FreeSurfaceModeWeakUniqueness.solution_energy_identity p k ordered U
    (physicalLoad_memL2 p k hn hl ht) hu weak continuousU aeU

/-- The state-and-dissipation bound uses only the measurable physical traction norms. -/
theorem physical_energy_bound (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {n l t : ℝ → PhaseVector} {u : ℝ → W p k} (U : ℝ → X p k)
    (hn : MemLp n 2 (timeMeasure a b)) (hl : MemLp l 2 (timeMeasure a b))
    (ht : MemLp t 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (physicalLoad p k n l t) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) :
    ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≤ r →
      ‖U r‖ ^ 2 + (∫ x in s..r, ‖formVelocity p k (u x)‖ ^ 2) ≤
        ‖U s‖ ^ 2 + ∫ x in s..r, tractionBudgetDensity p k n l t x := by
  have hf := physicalLoad_memL2 p k hn hl ht
  intro s hs r hr order
  have energy := FreeSurfaceModeWeakUniqueness.energy_dissipation_bound p k ordered U
    hf hu weak continuousU aeU s hs r hr order
  have compared := intervalIntegral.integral_mono_on order
    (intervalIntegrable_of_time (hf.integrable_norm_pow (by norm_num)) hs hr)
    (intervalIntegrable_of_time (tractionBudgetDensity_integrable p k hn hl ht) hs hr)
    (fun x _ => physicalLoad_norm_sq_le p k n l t x)
  linarith

/-- Existence and solution uniqueness for actual physical temporal L2 tractions.
There is no supplied weak trajectory, initial form lift, or bounded shear insertion. -/
theorem physical_traction_solution_exists_unique (p : Point) (k : Frequency)
    (a b : ℝ) (ordered : a < b) (n l t : ℝ → PhaseVector)
    (hn : MemLp n 2 (timeMeasure a b)) (hl : MemLp l 2 (timeMeasure a b))
    (ht : MemLp t 2 (timeMeasure a b)) (initial : X p k) :
    ∃ (u : ℝ → W p k) (U : ℝ → X p k),
      MemLp u 2 (timeMeasure a b) ∧
      HasWeakTimeDerivative p k a b u (evolutionRhs p k (physicalLoad p k n l t) u) ∧
      ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun r => stateInclusion p k (u r)) ∧ U a = initial ∧
      (∀ s ∈ Icc a b, ∀ r ∈ Icc a b,
        ‖U r‖ ^ 2 - ‖U s‖ ^ 2 + 2 * ∫ x in s..r, ‖formVelocity p k (u x)‖ ^ 2 =
          2 * ∫ x in s..r, physicalWork p k n l t u x) ∧
      (∀ r ∈ Icc a b, ‖U r‖ ^ 2 + (∫ x in a..r, ‖formVelocity p k (u x)‖ ^ 2) ≤
        ‖initial‖ ^ 2 + ∫ x in a..r, tractionBudgetDensity p k n l t x) ∧
      ∀ (v : ℝ → W p k) (Z : ℝ → X p k), MemLp v 2 (timeMeasure a b) →
        HasWeakTimeDerivative p k a b v (evolutionRhs p k (physicalLoad p k n l t) v) →
        ContinuousOn Z (Icc a b) →
        (Z =ᵐ[timeMeasure a b] fun r => stateInclusion p k (v r)) → Z a = initial →
        EqOn Z U (Icc a b) ∧ (v =ᵐ[timeMeasure a b] u) := by
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, unique⟩ :=
    FreeSurfaceModeWeakUniqueness.weak_solution_exists_unique p k a b ordered
      (physicalLoad p k n l t) (physicalLoad_memL2 p k hn hl ht) initial
  refine ⟨u, U, hu, weak, continuousU, aeU, atInitial,
    physical_energy_identity p k ordered U hn hl ht hu weak continuousU aeU, ?_, unique⟩
  intro r hr
  simpa only [atInitial] using physical_energy_bound p k ordered U hn hl ht hu weak continuousU aeU
    a ⟨le_rfl, ordered.le⟩ r hr hr.1

end
end Navier.Semantics.FreeSurfaceModeTractionContinuous
