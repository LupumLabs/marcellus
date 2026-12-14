import Navier.Semantics.FreeSurfaceModalCandidateStability
import Navier.Semantics.FreeSurfaceModePortStability

/-! Port stability with a kinematic discrepancy channel.

The error of a reference whose height rate differs from its surface velocity
obeys the coupled derivative with a form-dual residual and a kinematic
discrepancy. A port load on the error and a kinetic defect are added to the
momentum forcing. The tube gains `exp (κ (t - s))` and keeps all channels. -/

namespace Navier.Semantics.FreeSurfaceModalPortStability

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeKineticTrace FreeSurfaceModalCandidateStability FreeSurfaceModePortStability
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

/-- Momentum forcing of the error: certified residual, kinetic defect, port. -/
def portForcing (p : Point) (k : Frequency) (r : ℝ → StrongDual ℝ (V p k)) (h : ℝ → H p k)
    (g : ℝ → StrongDual ℝ (V p k)) (t : ℝ) : StrongDual ℝ (V p k) :=
  r t + kineticLoad p k (h t) + g t

theorem portForcing_memL2 (p : Point) (k : Frequency) {a b : ℝ}
    {r g : ℝ → StrongDual ℝ (V p k)} {h : ℝ → H p k}
    (hr : MemLp r 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hg : MemLp g 2 (timeMeasure a b)) :
    MemLp (portForcing p k r h g) 2 (timeMeasure a b) :=
  (hr.add ((kineticLoad p k).comp_memLp' hh)).add hg

theorem coupled_port_pairing_bound (p : Point) (k : Frequency) (u : ℝ → W p k)
    (r g : ℝ → StrongDual ℝ (V p k)) (h : ℝ → H p k) (zeta : ℝ → PhaseVector) {κ : ℝ}
    (port : PortBound p k g u κ) (t : ℝ) :
    coupledDerivative p k u (portForcing p k r h g) zeta t (u t) ≤
      ‖r t‖ ^ 2 / 4 +
        (‖physicalKinematicInsert p k (zeta t)‖ + ‖h t‖) * ‖stateInclusion p k (u t)‖ +
          κ * ‖stateInclusion p k (u t)‖ ^ 2 := by
  rw [coupledDerivative_pairing]
  have momentum : r t (formVelocity p k (u t)) ≤ ‖r t‖ * ‖formVelocity p k (u t)‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (r t).le_opNorm _)
  have kinetic : inner ℝ (h t) (inclusion p k (formVelocity p k (u t))) ≤
      ‖h t‖ * ‖stateInclusion p k (u t)‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (velocity_norm p k (stateInclusion p k (u t))) (norm_nonneg _)))
  have kinematic : -inner ℝ (physicalKinematicInsert p k (zeta t)) (stateInclusion p k (u t)) ≤
      ‖physicalKinematicInsert p k (zeta t)‖ * ‖stateInclusion p k (u t)‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have feedback := port t
  simp only [portForcing, add_apply, kineticLoad_apply]
  nlinarith [sq_nonneg (‖formVelocity p k (u t)‖ - ‖r t‖ / 2)]

private theorem intervalIntegrable_of_time {E : Type*} [NormedAddCommGroup E]
    {a b s t : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  change IntegrableOn f (Icc a b) at hf
  exact hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))

/-- Port stability of the coupled derivative. -/
theorem port_weak_stability (p : Point) (k : Frequency) {a b κ : ℝ} (hab : a < b) (rate : 0 ≤ κ)
    (u : ℝ → W p k) (r g : ℝ → StrongDual ℝ (V p k)) (h : ℝ → H p k) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hh : MemLp h 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b)) (port : PortBound p k g u κ)
    (weak : HasWeakTimeDerivative p k a b u
      (coupledDerivative p k u (portForcing p k r h g) zeta)) :
    ∃ U : ℝ → X p k, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ≤ Real.exp (κ * (t - s)) *
          (Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
            ∫ x in s..t, Real.exp (-(κ * (x - s))) *
              (‖physicalKinematicInsert p k (zeta x)‖ + ‖h x‖))) ∧
      (∀ Q : ℝ → X p k, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t)) → EqOn Q U (Icc a b)) := by
  have forcing := portForcing_memL2 p k hr hh hg
  have gLp := coupledDerivative_memL2 p k a b u (portForcing p k r h g) zeta hu forcing hzeta
  obtain ⟨U, continuousU, aeU, energy, unique⟩ :=
    FreeSurfaceHilbertWeakEnergy.weak_energy_representative (stateInclusion p k) hab hu gLp weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  have actionIntegrable := FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) u
    (coupledDerivative p k u (portForcing p k r h g) zeta) hu gLp
  have rIntegrable := hr.norm.integrable_sq
  have kinematicIntegrable := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (((physicalKinematicInsert p k).comp_memLp' hzeta).norm)
  have kineticIntegrable := hh.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have channelIntegrable : Integrable
      (fun x => ‖physicalKinematicInsert p k (zeta x)‖ + ‖h x‖) (timeMeasure a b) :=
    kinematicIntegrable.add kineticIntegrable
  intro s hs t ht order
  have channelInterval := intervalIntegrable_of_time channelIntegrable hs ht
  have rInterval := intervalIntegrable_of_time rIntegrable hs ht
  have nonnegativeR : 0 ≤ ∫ x in s..t, ‖r x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall order (fun _ => sq_nonneg _)
  apply scalar_growth_comparison order rate (fun x => ‖U x‖)
    (fun x => ‖physicalKinematicInsert p k (zeta x)‖ + ‖h x‖)
    (continuousU.norm.mono (Icc_subset_Icc hs.1 ht.2)) (fun _ => norm_nonneg _)
    (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) channelInterval
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) nonnegativeR))
  intro x hx
  have inside : x ∈ Icc a b := (Icc_subset_Icc hs.1 ht.2) hx
  have channelSmall := intervalIntegrable_of_time channelIntegrable hs inside
  have rSmall := intervalIntegrable_of_time rIntegrable hs inside
  have actionSmall := intervalIntegrable_of_time actionIntegrable hs inside
  have continuousNorm : ContinuousOn (fun y => ‖U y‖) (uIcc s x) := by
    rw [uIcc_of_le hx.1]
    exact continuousU.norm.mono (Icc_subset_Icc hs.1 inside.2)
  have channelProduct := channelSmall.mul_continuousOn continuousNorm
  have growth : IntervalIntegrable (fun y => κ * ‖U y‖ ^ 2) volume s x :=
    (continuousOn_const.mul (continuousNorm.pow 2)).intervalIntegrable
  have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p k (u y) :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 inside.2) aeU
  have pointwise : (fun y => coupledDerivative p k u (portForcing p k r h g) zeta y (u y))
      ≤ᵐ[volume.restrict (Icc s x)] fun y => ‖r y‖ ^ 2 / 4 +
        (κ * ‖U y‖ ^ 2 + (‖physicalKinematicInsert p k (zeta y)‖ + ‖h y‖) * ‖U y‖) := by
    filter_upwards [agree] with y hy
    rw [hy]
    have bound := coupled_port_pairing_bound p k u r g h zeta port y
    linarith
  have comparison := intervalIntegral.integral_mono_ae_restrict hx.1 actionSmall
    ((rSmall.div_const 4).add (growth.add channelProduct)) pointwise
  rw [intervalIntegral.integral_add (rSmall.div_const 4) (growth.add channelProduct),
    intervalIntegral.integral_div] at comparison
  have residualPrefix := intervalIntegral.integral_mono_interval (a := s) (b := x) (c := s) (d := t)
    le_rfl hx.1 hx.2 (ae_of_all _ (fun _ => sq_nonneg _)) rInterval
  have identity := energy s hs x inside
  nlinarith

end
end Navier.Semantics.FreeSurfaceModalPortStability
