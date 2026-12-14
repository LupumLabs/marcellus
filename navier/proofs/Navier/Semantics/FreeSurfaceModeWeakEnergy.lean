import Navier.Semantics.FreeSurfaceHilbertWeakEnergy
import Navier.Semantics.FreeSurfaceModeStateSpace

/-! Conditional time regularity and physical energy on the actual modal carriers. -/

namespace Navier.Semantics.FreeSurfaceModeWeakEnergy

open Set Filter MeasureTheory FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure regularizedForm regularizedDual)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem generic_pivot (p : Point) (k : Frequency) :
    FreeSurfaceHilbertTimeRegularization.pivot (stateInclusion p k) = pivot p k := by
  ext x w
  rw [FreeSurfaceHilbertTimeRegularization.pivot_apply, pivot_apply]

def formPivot (p : Point) (k : Frequency) : W p k →L[ℝ] StrongDual ℝ (W p k) :=
  (pivot p k).comp (stateInclusion p k)

theorem generic_formPivot (p : Point) (k : Frequency) :
    FreeSurfaceHilbertTimeRegularization.formPivot (stateInclusion p k) = formPivot p k := by
  rw [FreeSurfaceHilbertTimeRegularization.formPivot, generic_pivot]
  rfl

theorem formPivot_apply (p : Point) (k : Frequency) (v w : W p k) :
    formPivot p k v w = inner ℝ (stateInclusion p k v) (stateInclusion p k w) :=
  pivot_apply p k _ _

theorem formPivot_norm_le (p : Point) (k : Frequency) (v : W p k) :
    ‖formPivot p k v‖ ≤ ‖stateInclusion p k‖ ^ 2 * ‖v‖ := by
  rw [← generic_formPivot]
  exact FreeSurfaceHilbertWeakEnergy.formPivot_norm_le _ _

abbrev HasWeakTimeDerivative (p : Point) (k : Frequency) (a b : ℝ)
    (u : ℝ → W p k) (g : ℝ → StrongDual ℝ (W p k)) : Prop :=
  FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative (stateInclusion p k) a b u g

theorem hasWeakTimeDerivative_iff (p : Point) (k : Frequency) (a b : ℝ)
    (u : ℝ → W p k) (g : ℝ → StrongDual ℝ (W p k)) :
    HasWeakTimeDerivative p k a b u g ↔
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
        (∫ t, deriv θ t • formPivot p k (u t) ∂timeMeasure a b) =
          -(∫ t, θ t • g t ∂timeMeasure a b) := by
  unfold HasWeakTimeDerivative FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative
  simp only [generic_formPivot]

theorem graph_approximation (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g) :
    (∀ n, ContDiff ℝ ∞ (regularizedForm a b hab u n)) ∧
      (∀ n, ContDiff ℝ ∞ (regularizedDual a b hab g n)) ∧
      (∀ n t, t ∈ Icc a b →
        formPivot p k (deriv (regularizedForm a b hab u n) t) = regularizedDual a b hab g n t) ∧
      Tendsto (fun n => eLpNorm (regularizedForm a b hab u n - u) 2 (timeMeasure a b)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (regularizedDual a b hab g n - g) 2 (timeMeasure a b)) atTop (𝓝 0) := by
  simpa only [generic_formPivot] using
    FreeSurfaceHilbertTimeRegularization.graph_approximation (stateInclusion p k) hab hu hg weak

theorem classical_interval_trace_bound (p : Point) (k : Frequency) {a b t : ℝ} (hab : a < b)
    (v dv : ℝ → W p k) (g : ℝ → StrongDual ℝ (W p k))
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hg : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot p k (dv x) = g x) (ht : t ∈ Icc a b) :
    ‖stateInclusion p k (v t)‖ ^ 2 ≤
      (‖stateInclusion p k‖ ^ 2 * (b - a)⁻¹ + 1) * (∫ x in Icc a b, ‖v x‖ ^ 2) +
        ∫ x in Icc a b, ‖g x‖ ^ 2 := by
  apply FreeSurfaceHilbertWeakEnergy.classical_interval_trace_bound (stateInclusion p k)
    hab v dv g hv hg _ ht
  simpa only [generic_formPivot] using graph

theorem weak_energy_representative (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, g x (u x)) ∧
      (∀ V : ℝ → X p k, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) → EqOn V U (Icc a b)) :=
  FreeSurfaceHilbertWeakEnergy.weak_energy_representative (stateInclusion p k) hab hu hg weak

/-- The forcing lives in the velocity dual and is explicitly inserted into the form dual. -/
def evolutionRhs (p : Point) (k : Frequency) (f : ℝ → StrongDual ℝ (V p k))
    (u : ℝ → W p k) (t : ℝ) : StrongDual ℝ (W p k) :=
  momentumInsert p k (f t) - coupledForm p k (u t)

theorem evolutionRhs_apply (p : Point) (k : Frequency) (f : ℝ → StrongDual ℝ (V p k))
    (u : ℝ → W p k) (t : ℝ) (w : W p k) :
    evolutionRhs p k f u t w = f t (formVelocity p k w) - coupledForm p k (u t) w := rfl

theorem evolutionRhs_self (p : Point) (k : Frequency) (f : ℝ → StrongDual ℝ (V p k))
    (u : ℝ → W p k) (t : ℝ) :
    evolutionRhs p k f u t (u t) =
      f t (formVelocity p k (u t)) - ‖formVelocity p k (u t)‖ ^ 2 := by
  rw [evolutionRhs_apply, coupledForm_self]

theorem evolutionRhs_norm_le (p : Point) (k : Frequency) (f : ℝ → StrongDual ℝ (V p k))
    (u : ℝ → W p k) (t : ℝ) :
    ‖evolutionRhs p k f u t‖ ≤ ‖f t‖ + ‖coupledForm p k‖ * ‖u t‖ := by
  exact (norm_sub_le _ _).trans
    (add_le_add (momentumInsert_norm_le p k _) ((coupledForm p k).le_opNorm _))

theorem evolutionRhs_memL2 (p : Point) (k : Frequency) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b)) :
    MemLp (evolutionRhs p k f u) 2 (timeMeasure a b) :=
  ((momentumInsert p k).comp_memLp' hf).sub ((coupledForm p k).comp_memLp' hu)

theorem forcing_work_integrable (p : Point) (k : Frequency) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b)) :
    Integrable (fun t => f t (formVelocity p k (u t))) (timeMeasure a b) :=
  FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b)
    (fun t => formVelocity p k (u t)) f ((formVelocity p k).comp_memLp' hu) hf

theorem dissipation_integrable (p : Point) (k : Frequency) {a b : ℝ}
    {u : ℝ → W p k} (hu : MemLp u 2 (timeMeasure a b)) :
    Integrable (fun t => ‖formVelocity p k (u t)‖ ^ 2) (timeMeasure a b) := by
  let v : ℝ → V p k := fun t => formVelocity p k (u t)
  let R : V p k →L[ℝ] StrongDual ℝ (V p k) :=
    (InnerProductSpace.toDual ℝ (V p k)).toContinuousLinearEquiv.toContinuousLinearMap
  have hv : MemLp v 2 (timeMeasure a b) := (formVelocity p k).comp_memLp' hu
  have paired := FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b)
    v (fun t => R (v t)) hv (R.comp_memLp' hv)
  change Integrable (fun t => inner ℝ (v t) (v t)) (timeMeasure a b) at paired
  simpa only [real_inner_self_eq_norm_sq] using paired

/-- A supplied modal weak history has a unique closed-cell trace and exact physical energy. -/
theorem forced_weak_energy_representative (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k f u)) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        stateNormSq p k (velocity p k (U t)) (physicalHeight p k (U t)) -
          stateNormSq p k (velocity p k (U s)) (physicalHeight p k (U s)) +
          2 * ∫ x in s..t, ‖formVelocity p k (u x)‖ ^ 2 =
            2 * ∫ x in s..t, f x (formVelocity p k (u x))) ∧
      (∀ V : ℝ → X p k, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) → EqOn V U (Icc a b)) := by
  obtain ⟨U, continuousU, aeU, energy, unique⟩ := weak_energy_representative p k hab hu
    (evolutionRhs_memL2 p k hf hu) weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  intro s hs t ht
  have work := forcing_work_integrable p k hf hu
  have dissipation := dissipation_integrable p k hu
  have split : (∫ x in s..t, evolutionRhs p k f u x (u x)) =
      (∫ x in s..t, f x (formVelocity p k (u x))) -
        ∫ x in s..t, ‖formVelocity p k (u x)‖ ^ 2 := by
    simp_rw [evolutionRhs_self]
    rw [FreeSurfaceHilbertWeakEnergy.interval_integral_restrict hs ht,
      FreeSurfaceHilbertWeakEnergy.interval_integral_restrict hs ht,
      FreeSurfaceHilbertWeakEnergy.interval_integral_restrict hs ht,
      integral_sub work.integrableOn dissipation.integrableOn,
      integral_sub work.integrableOn dissipation.integrableOn]
    ring
  have identity := energy s hs t ht
  rw [split] at identity
  rw [stateNormSq, stateNormSq, ← physical_state_norm_sq p k (U t), ← physical_state_norm_sq p k (U s)]
  linarith

end
end Navier.Semantics.FreeSurfaceModeWeakEnergy
