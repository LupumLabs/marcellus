import Navier.Semantics.FreeSurfaceModeKineticTrace
import Navier.Semantics.FreeSurfaceModeWeakUniqueness
import Navier.Semantics.FreeSurfaceWeakStability

/-! Mixed kinetic and form-dual forcing in the original admitted mode equation. -/

namespace Navier.Semantics.FreeSurfaceModeKineticStability

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeKineticTrace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

noncomputable section

def mixedLoad (p : Point) (k : Frequency) (h : ℝ → H p k)
    (r : ℝ → StrongDual ℝ (V p k)) (t : ℝ) : StrongDual ℝ (V p k) :=
  kineticLoad p k (h t) + r t

theorem mixedLoad_memL2 (p : Point) (k : Frequency) {a b : ℝ}
    {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)}
    (hh : MemLp h 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b)) :
    MemLp (mixedLoad p k h r) 2 (timeMeasure a b) :=
  ((kineticLoad p k).comp_memLp' hh).add hr

theorem mixed_pairing_bound (p : Point) (k : Frequency) (u : ℝ → W p k)
    (h : ℝ → H p k) (r : ℝ → StrongDual ℝ (V p k)) (t : ℝ) :
    evolutionRhs p k (mixedLoad p k h r) u t (u t) ≤
      ‖r t‖ ^ 2 / 4 + ‖h t‖ * ‖stateInclusion p k (u t)‖ := by
  have residual : r t (formVelocity p k (u t)) ≤ ‖r t‖ * ‖formVelocity p k (u t)‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (r t).le_opNorm _)
  have kinetic : inner ℝ (h t) (inclusion p k (formVelocity p k (u t))) ≤
      ‖h t‖ * ‖stateInclusion p k (u t)‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (velocity_norm p k (stateInclusion p k (u t))) (norm_nonneg _)))
  simp only [evolutionRhs, sub_apply, momentumInsert_apply, mixedLoad, add_apply,
    kineticLoad_apply, coupledForm_self]
  nlinarith [sq_nonneg (‖formVelocity p k (u t)‖ - ‖r t‖ / 2)]

theorem intervalIntegrable_of_time {E : Type*} [NormedAddCommGroup E]
    {a b s t : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  change IntegrableOn f (Icc a b) at hf
  exact hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))

/-- The supplied continuous trace is the actual representative of the original
weak equation. The kinetic force is integrated in time without a trace upgrade. -/
theorem mixed_forcing_state_bound (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)}
    (U : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (mixedLoad p k h r) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t‖ ≤ Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
        ∫ x in s..t, ‖h x‖ := by
  have hf := mixedLoad_memL2 p k hh hr
  have hg := FreeSurfaceModeWeakSolution.evolutionRhs_memL2 p k hf hu
  obtain ⟨Q, _, _, energyQ, unique⟩ :=
    FreeSurfaceModeWeakEnergy.weak_energy_representative p k ordered hu hg weak
  have same := unique U continuousU aeU
  have energy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, evolutionRhs p k (mixedLoad p k h r) u x (u x) := by
    intro s hs t ht
    simpa only [same hs, same ht] using energyQ s hs t ht
  have actionIntegrable := FreeSurfaceHilbertWeakEnergy.dual_action_integrable
    (timeMeasure a b) u (evolutionRhs p k (mixedLoad p k h r) u) hu hg
  have rIntegrable := hr.norm.integrable_sq
  have hIntegrable := hh.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  intro s hs t ht order
  have hInterval := intervalIntegrable_of_time hIntegrable hs ht
  have rInterval := intervalIntegrable_of_time rIntegrable hs ht
  have nonnegativeR : 0 ≤ ∫ x in s..t, ‖r x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall order (fun _ => sq_nonneg _)
  apply FreeSurfaceWeakStability.scalar_mixed_comparison order (fun x => ‖U x‖)
    (fun x => ‖h x‖) (continuousU.norm.mono (Icc_subset_Icc hs.1 ht.2))
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hInterval
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) nonnegativeR))
  intro x hx
  have inside : x ∈ Icc a b := (Icc_subset_Icc hs.1 ht.2) hx
  have hSmall := intervalIntegrable_of_time hIntegrable hs inside
  have rSmall := intervalIntegrable_of_time rIntegrable hs inside
  have actionSmall := intervalIntegrable_of_time actionIntegrable hs inside
  have continuousNorm : ContinuousOn (fun y => ‖U y‖) (uIcc s x) := by
    rw [uIcc_of_le hx.1]
    exact continuousU.norm.mono (Icc_subset_Icc hs.1 inside.2)
  have hProduct := hSmall.mul_continuousOn continuousNorm
  have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 inside.2) aeU
  have pointwise : (fun y => evolutionRhs p k (mixedLoad p k h r) u y (u y)) ≤ᵐ[volume.restrict (Icc s x)]
      fun y => ‖r y‖ ^ 2 / 4 + ‖h y‖ * ‖U y‖ := by
    filter_upwards [agree] with y hy
    rw [hy]
    exact mixed_pairing_bound p k u h r y
  have comparison := intervalIntegral.integral_mono_ae_restrict hx.1 actionSmall
    ((rSmall.div_const 4).add hProduct) pointwise
  rw [intervalIntegral.integral_add (rSmall.div_const 4) hProduct,
    intervalIntegral.integral_div] at comparison
  have residualPrefix := intervalIntegral.integral_mono_interval (a := s) (b := x) (c := s) (d := t)
    le_rfl hx.1 hx.2 (ae_of_all _ (fun _ => sq_nonneg _)) rInterval
  have identity := energy s hs x inside
  nlinarith

end
end Navier.Semantics.FreeSurfaceModeKineticStability
