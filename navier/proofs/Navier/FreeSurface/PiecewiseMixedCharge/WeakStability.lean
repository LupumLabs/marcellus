import Navier.Semantics.FreeSurfaceModalCandidateLift
import Navier.Semantics.FreeSurfaceModeWeakUniqueness
import Navier.Semantics.FreeSurfaceWeakStability

/-! Full-state Hilbert forcing from the standard weak derivative and energy
representative. No error-energy inequality is an input. -/

namespace Navier.FreeSurface.PiecewiseMixedCharge.WeakStability

open Navier.Semantics
open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def mixedDerivative (p : Point) (k : Frequency) (u : ℝ → W p k) (r : ℝ → StrongDual ℝ (V p k))
    (f : ℝ → X p k) (t : ℝ) : StrongDual ℝ (W p k) :=
  -coupledForm p k (u t) + momentumInsert p k (r t) +
    pivot p k (f t)

theorem mixedDerivative_memL2 (p : Point) (k : Frequency) (a b : ℝ)
    (u : ℝ → W p k) (r : ℝ → StrongDual ℝ (V p k)) (f : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hf : MemLp f 2 (timeMeasure a b)) :
    MemLp (mixedDerivative p k u r f) 2 (timeMeasure a b) := by
  exact (((coupledForm p k).comp_memLp' hu).neg.add ((momentumInsert p k).comp_memLp' hr)).add
    ((pivot p k).comp_memLp' hf)

theorem mixedDerivative_pairing (p : Point) (k : Frequency) (u : ℝ → W p k)
    (r : ℝ → StrongDual ℝ (V p k)) (f : ℝ → X p k) (t : ℝ) :
    mixedDerivative p k u r f t (u t) = -‖formVelocity p k (u t)‖ ^ 2 +
      r t (formVelocity p k (u t)) +
        inner ℝ (f t) (stateInclusion p k (u t)) := by
  simp only [mixedDerivative, add_apply, neg_apply,
    coupledForm_self, momentumInsert_apply, pivot_apply]

theorem mixedDerivative_pairing_bound (p : Point) (k : Frequency) (u : ℝ → W p k)
    (r : ℝ → StrongDual ℝ (V p k)) (f : ℝ → X p k) (t : ℝ) :
    mixedDerivative p k u r f t (u t) ≤ ‖r t‖ ^ 2 / 4 +
      ‖f t‖ * ‖stateInclusion p k (u t)‖ := by
  rw [mixedDerivative_pairing]
  have momentum : r t (formVelocity p k (u t)) ≤ ‖r t‖ * ‖formVelocity p k (u t)‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (r t).le_opNorm _)
  have hilbert : inner ℝ (f t) (stateInclusion p k (u t)) ≤
      ‖f t‖ * ‖stateInclusion p k (u t)‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  nlinarith [sq_nonneg (‖formVelocity p k (u t)‖ - ‖r t‖ / 2)]

private theorem intervalIntegrable_of_time {E : Type*} [NormedAddCommGroup E]
    {a b s t : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  change IntegrableOn f (Icc a b) at hf
  exact hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))

private theorem representative_mixed_bound (p : Point) (k : Frequency) {a b s t : ℝ}
    (u : ℝ → W p k) (r : ℝ → StrongDual ℝ (V p k)) (f : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hf : MemLp f 2 (timeMeasure a b)) (U : ℝ → X p k)
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun x => stateInclusion p k (u x))
    (energy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
      2 * ∫ x in s..t, mixedDerivative p k u r f x (u x))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    ‖U t‖ ≤ Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
      ∫ x in s..t, ‖f x‖ := by
  have gLp := mixedDerivative_memL2 p k a b u r f hu hr hf
  have actionIntegrable := FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) u
    (mixedDerivative p k u r f) hu gLp
  have rIntegrable := hr.norm.integrable_sq
  have hIntegrable := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hf.norm
  have hInterval := intervalIntegrable_of_time hIntegrable hs ht
  have rInterval := intervalIntegrable_of_time rIntegrable hs ht
  have subinterval : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have nonnegativeR : 0 ≤ ∫ x in s..t, ‖r x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall order (fun _ => sq_nonneg _)
  apply FreeSurfaceWeakStability.scalar_mixed_comparison order (fun x => ‖U x‖)
    (fun x => ‖f x‖) (continuousU.norm.mono subinterval)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hInterval
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) nonnegativeR))
  intro x hx
  have inside : x ∈ Icc a b := subinterval hx
  have hSmall := intervalIntegrable_of_time hIntegrable hs inside
  have rSmall := intervalIntegrable_of_time rIntegrable hs inside
  have actionSmall := intervalIntegrable_of_time actionIntegrable hs inside
  have continuousNorm : ContinuousOn (fun x => ‖U x‖) (uIcc s x) := by
    rw [uIcc_of_le hx.1]
    exact continuousU.norm.mono (Icc_subset_Icc hs.1 inside.2)
  have hProduct := hSmall.mul_continuousOn continuousNorm
  have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) := by
    exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 inside.2) aeU
  have pointwise : (fun y => mixedDerivative p k u r f y (u y)) ≤ᵐ[volume.restrict (Icc s x)]
      (fun y => ‖r y‖ ^ 2 / 4 + ‖f y‖ * ‖U y‖) := by
    filter_upwards [agree] with y hy
    rw [hy]
    exact mixedDerivative_pairing_bound p k u r f y
  have comparison := intervalIntegral.integral_mono_ae_restrict hx.1 actionSmall
    ((rSmall.div_const 4).add hProduct) pointwise
  rw [intervalIntegral.integral_add (rSmall.div_const 4) hProduct,
    intervalIntegral.integral_div] at comparison
  have momentumPrefix := intervalIntegral.integral_mono_interval (a := s) (b := x) (c := s) (d := t)
    le_rfl hx.1 hx.2 (ae_of_all _ (fun _ => sq_nonneg _)) rInterval
  have identity := energy s hs x inside
  nlinarith

theorem weak_stability (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p k) (r : ℝ → StrongDual ℝ (V p k)) (f : ℝ → X p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hf : MemLp f 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (mixedDerivative p k u r f)) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ≤ Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
          ∫ x in s..t, ‖f x‖) ∧
      (∀ Q : ℝ → X p k, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) → EqOn Q U (Icc a b)) := by
  obtain ⟨U, continuousU, aeU, energy, unique⟩ := FreeSurfaceHilbertWeakEnergy.weak_energy_representative (stateInclusion p k) hab hu
    (mixedDerivative_memL2 p k a b u r f hu hr hf) weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  intro s hs t ht order
  exact representative_mixed_bound p k u r f hu hr hf U continuousU aeU energy hs ht order

end
end Navier.FreeSurface.PiecewiseMixedCharge.WeakStability
