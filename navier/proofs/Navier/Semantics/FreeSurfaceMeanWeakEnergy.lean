import Navier.Semantics.FreeSurfaceHilbertWeakEnergy
import Navier.Semantics.FreeSurfaceMeanState

/-! Weak time regularity and energy for the Cartesian mean heat form. -/

namespace Navier.Semantics.FreeSurfaceMeanWeakEnergy

open Set Filter MeasureTheory FreeSurfaceMeanState
open FreeSurfaceHilbertTimeRegularization (timeMeasure regularizedForm regularizedDual)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem generic_pivot (p : Point) :
    FreeSurfaceHilbertTimeRegularization.pivot (stateInclusion p) = pivot p := by
  ext x w
  rw [FreeSurfaceHilbertTimeRegularization.pivot_apply, pivot_apply]

def formPivot (p : Point) : W p →L[ℝ] StrongDual ℝ (W p) :=
  (pivot p).comp (stateInclusion p)

theorem generic_formPivot (p : Point) :
    FreeSurfaceHilbertTimeRegularization.formPivot (stateInclusion p) = formPivot p := by
  rw [FreeSurfaceHilbertTimeRegularization.formPivot, generic_pivot]
  rfl

theorem formPivot_apply (p : Point) (v w : W p) :
    formPivot p v w = inner ℝ (stateInclusion p v) (stateInclusion p w) :=
  pivot_apply p _ _

theorem formPivot_norm_le (p : Point) (v : W p) :
    ‖formPivot p v‖ ≤ ‖stateInclusion p‖ ^ 2 * ‖v‖ := by
  rw [← generic_formPivot]
  exact FreeSurfaceHilbertWeakEnergy.formPivot_norm_le _ _

abbrev HasWeakTimeDerivative (p : Point) (a b : ℝ)
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p)) : Prop :=
  FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative (stateInclusion p) a b u g

theorem hasWeakTimeDerivative_iff (p : Point) (a b : ℝ)
    (u : ℝ → W p) (g : ℝ → StrongDual ℝ (W p)) :
    HasWeakTimeDerivative p a b u g ↔
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a b →
        (∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) =
          -(∫ t, θ t • g t ∂timeMeasure a b) := by
  unfold HasWeakTimeDerivative FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative
  simp only [generic_formPivot]

theorem graph_approximation (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g) :
    (∀ n, ContDiff ℝ ∞ (regularizedForm a b hab u n)) ∧
      (∀ n, ContDiff ℝ ∞ (regularizedDual a b hab g n)) ∧
      (∀ n t, t ∈ Icc a b →
        formPivot p (deriv (regularizedForm a b hab u n) t) = regularizedDual a b hab g n t) ∧
      Tendsto (fun n => eLpNorm (regularizedForm a b hab u n - u) 2 (timeMeasure a b)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (regularizedDual a b hab g n - g) 2 (timeMeasure a b)) atTop (𝓝 0) := by
  simpa only [generic_formPivot] using
    FreeSurfaceHilbertTimeRegularization.graph_approximation (stateInclusion p) hab hu hg weak

theorem classical_interval_trace_bound (p : Point) {a b t : ℝ} (hab : a < b)
    (v dv : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hg : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, formPivot p (dv x) = g x) (ht : t ∈ Icc a b) :
    ‖stateInclusion p (v t)‖ ^ 2 ≤
      (‖stateInclusion p‖ ^ 2 * (b - a)⁻¹ + 1) * (∫ x in Icc a b, ‖v x‖ ^ 2) +
        ∫ x in Icc a b, ‖g x‖ ^ 2 := by
  apply FreeSurfaceHilbertWeakEnergy.classical_interval_trace_bound (stateInclusion p)
    hab v dv g hv hg _ ht
  simpa only [generic_formPivot] using graph

theorem weak_energy_representative (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g) :
    ∃ U : ℝ → H p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, g x (u x)) ∧
      (∀ V : ℝ → H p, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn V U (Icc a b)) :=
  FreeSurfaceHilbertWeakEnergy.weak_energy_representative (stateInclusion p) hab hu hg weak

/-- The forcing lives in the velocity dual and is explicitly inserted into the form dual. -/
def evolutionRhs (p : Point) (f : ℝ → StrongDual ℝ (V p))
    (u : ℝ → W p) (t : ℝ) : StrongDual ℝ (W p) :=
  momentumInsert p (f t) - coupledForm p (u t)

theorem evolutionRhs_apply (p : Point) (f : ℝ → StrongDual ℝ (V p))
    (u : ℝ → W p) (t : ℝ) (w : W p) :
    evolutionRhs p f u t w = f t (formVelocity p w) - coupledForm p (u t) w := rfl

theorem evolutionRhs_self (p : Point) (f : ℝ → StrongDual ℝ (V p))
    (u : ℝ → W p) (t : ℝ) :
    evolutionRhs p f u t (u t) =
      f t (formVelocity p (u t)) - ‖formVelocity p (u t)‖ ^ 2 := by
  rw [evolutionRhs_apply, coupledForm_self]

theorem evolutionRhs_norm_le (p : Point) (f : ℝ → StrongDual ℝ (V p))
    (u : ℝ → W p) (t : ℝ) :
    ‖evolutionRhs p f u t‖ ≤ ‖f t‖ + ‖coupledForm p‖ * ‖u t‖ := by
  exact (norm_sub_le _ _).trans
    (add_le_add (momentumInsert_norm_le p _) ((coupledForm p).le_opNorm _))

theorem evolutionRhs_memL2 (p : Point) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p)} {u : ℝ → W p}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b)) :
    MemLp (evolutionRhs p f u) 2 (timeMeasure a b) :=
  ((momentumInsert p).comp_memLp' hf).sub ((coupledForm p).comp_memLp' hu)

theorem forcing_work_integrable (p : Point) {a b : ℝ}
    {f : ℝ → StrongDual ℝ (V p)} {u : ℝ → W p}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b)) :
    Integrable (fun t => f t (formVelocity p (u t))) (timeMeasure a b) :=
  FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b)
    (fun t => formVelocity p (u t)) f ((formVelocity p).comp_memLp' hu) hf

theorem dissipation_integrable (p : Point) {a b : ℝ}
    {u : ℝ → W p} (hu : MemLp u 2 (timeMeasure a b)) :
    Integrable (fun t => ‖formVelocity p (u t)‖ ^ 2) (timeMeasure a b) := by
  let v : ℝ → V p := fun t => formVelocity p (u t)
  let R : V p →L[ℝ] StrongDual ℝ (V p) :=
    (InnerProductSpace.toDual ℝ (V p)).toContinuousLinearEquiv.toContinuousLinearMap
  have hv : MemLp v 2 (timeMeasure a b) := (formVelocity p).comp_memLp' hu
  have paired := FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b)
    v (fun t => R (v t)) hv (R.comp_memLp' hv)
  change Integrable (fun t => inner ℝ (v t) (v t)) (timeMeasure a b) at paired
  simpa only [real_inner_self_eq_norm_sq] using paired

/-- A supplied modal weak history has a unique closed-cell trace and exact physical energy. -/
theorem forced_weak_energy_representative (p : Point) {a b : ℝ} (hab : a < b)
    {f : ℝ → StrongDual ℝ (V p)} {u : ℝ → W p}
    (hf : MemLp f 2 (timeMeasure a b)) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (evolutionRhs p f u)) :
    ∃ U : ℝ → H p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        ‖U t‖ ^ 2 - ‖U s‖ ^ 2 +
          2 * ∫ x in s..t, ‖formVelocity p (u x)‖ ^ 2 =
            2 * ∫ x in s..t, f x (formVelocity p (u x))) ∧
      (∀ V : ℝ → H p, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn V U (Icc a b)) := by
  obtain ⟨U, continuousU, aeU, energy, unique⟩ := weak_energy_representative p hab hu
    (evolutionRhs_memL2 p hf hu) weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  intro s hs t ht
  have work := forcing_work_integrable p hf hu
  have dissipation := dissipation_integrable p hu
  have split : (∫ x in s..t, evolutionRhs p f u x (u x)) =
      (∫ x in s..t, f x (formVelocity p (u x))) -
        ∫ x in s..t, ‖formVelocity p (u x)‖ ^ 2 := by
    simp_rw [evolutionRhs_self]
    rw [FreeSurfaceHilbertWeakEnergy.interval_integral_restrict hs ht,
      FreeSurfaceHilbertWeakEnergy.interval_integral_restrict hs ht,
      FreeSurfaceHilbertWeakEnergy.interval_integral_restrict hs ht,
      integral_sub work.integrableOn dissipation.integrableOn,
      integral_sub work.integrableOn dissipation.integrableOn]
    ring
  have identity := energy s hs t ht
  rw [split] at identity

  linarith

end
end Navier.Semantics.FreeSurfaceMeanWeakEnergy
