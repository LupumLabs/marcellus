import Navier.Semantics.FreeSurfaceModalCandidateStability

/-! Path energy for the actual mixed modal weak equation. -/

namespace Navier.Semantics.FreeSurfaceModalPathEnergy

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModalCandidateStability
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section

def pathEnergy (p : Point) (k : Frequency) (a b : ℝ)
    (e : ℝ → W p k) (E : ℝ → X p k) : ℝ :=
  sSup ((fun t => ‖E t‖ ^ 2) '' Icc a b) +
    ∫ t in a..b, ‖formVelocity p k (e t)‖ ^ 2

private theorem intervalIntegrable_of_time {F : Type*} [NormedAddCommGroup F]
    {a b s t : ℝ} {f : ℝ → F} (hf : Integrable f (timeMeasure a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  change IntegrableOn f (Icc a b) at hf
  exact hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))

private theorem integral_norm_sq_bound {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} {f : ℝ → F} (hf : MemLp f 2 (timeMeasure a b)) (hab : a ≤ b) :
    (∫ t in a..b, ‖f t‖) ^ 2 ≤ (b - a) * ∫ t in a..b, ‖f t‖ ^ 2 := by
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : ℝ => zero_le_one))
    (Eventually.of_forall (fun t => norm_nonneg (f t)))
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (1 : ℝ) : MemLp _ 2 (timeMeasure a b)))
    (by simpa only [ENNReal.ofReal_ofNat] using hf.norm)
  have bound : (∫ t, ‖f t‖ ∂timeMeasure a b) ≤ Real.sqrt (b - a) *
      Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b) := by
    simpa only [one_mul, Real.rpow_two, one_pow, integral_const, timeMeasure,
      measureReal_restrict_apply_univ, Real.volume_real_Icc, sub_nonneg.mpr hab,
      max_eq_left, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow] using holder
  have square := (sq_le_sq₀ (integral_nonneg (fun t => norm_nonneg (f t)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr bound
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (integral_nonneg (fun t => sq_nonneg ‖f t‖))] at square
  simpa only [timeMeasure, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab] using square

/-- Initial uncertainty is a bound on the prescribed trace at the original start. -/
theorem mixed_path_energy_bound (p : Point) (k : Frequency) {a b E0 Qm Qk : ℝ}
    (hab : a < b) (e : ℝ → W p k) (E : ℝ → X p k)
    (r : ℝ → StrongDual ℝ (V p k)) (kap : ℝ → PhaseVector)
    (he : MemLp e 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hk : MemLp kap 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b e (coupledDerivative p k e r kap))
    (continuousE : ContinuousOn E (Icc a b))
    (represents : E =ᵐ[timeMeasure a b] fun t => stateInclusion p k (e t))
    (initial : ‖E a‖ ^ 2 ≤ E0)
    (momentum : (∫ t in a..b, ‖r t‖ ^ 2) ≤ Qm)
    (kinematic : (∫ t in a..b, ‖physicalKinematicInsert p k (kap t)‖ ^ 2) ≤ Qk) :
    pathEnergy p k a b e E ≤ 4 * E0 + 4 * Qm + 8 * (b - a) * Qk := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have rTime := hr.norm.integrable_sq
  have hLp := (physicalKinematicInsert p k).comp_memLp' hk
  have hTime := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hLp.norm
  have rInterval := intervalIntegrable_of_time rTime ha hb
  have hInterval := intervalIntegrable_of_time hTime ha hb
  let A := E0 + Qm
  let L := ∫ t in a..b, ‖physicalKinematicInsert p k (kap t)‖
  let M := Real.sqrt A + L
  have nonnegativeR : 0 ≤ ∫ t in a..b, ‖r t‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _)
  have nonnegativeQm : 0 ≤ Qm := nonnegativeR.trans momentum
  have nonnegativeE0 : 0 ≤ E0 := (sq_nonneg _).trans initial
  have nonnegativeA : 0 ≤ A := add_nonneg nonnegativeE0 nonnegativeQm
  have nonnegativeL : 0 ≤ L :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => norm_nonneg _)
  have nonnegativeM : 0 ≤ M := add_nonneg (Real.sqrt_nonneg _) nonnegativeL
  have squareRoot : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt nonnegativeA
  obtain ⟨U, _, _, stability, unique⟩ := weak_stability p k hab e r kap he hr hk weak
  have same := unique E continuousE represents
  have stateBound (t : ℝ) (ht : t ∈ Icc a b) : ‖E t‖ ≤ M := by
    have bound := stability a ha t ht ht.1
    rw [← same ha, ← same ht] at bound
    have prefixR := intervalIntegral.integral_mono_interval (a := a) (b := t) (c := a) (d := b)
      le_rfl ht.1 ht.2 (ae_of_all _ (fun _ => sq_nonneg _)) rInterval
    have prefixH := intervalIntegral.integral_mono_interval (a := a) (b := t) (c := a) (d := b)
      le_rfl ht.1 ht.2 (ae_of_all _ (fun _ => norm_nonneg _)) hInterval
    have rootBound : ‖E a‖ ^ 2 + (1 / 2 : ℝ) * (∫ x in a..t, ‖r x‖ ^ 2) ≤ A := by
      dsimp only [A]
      linarith
    exact bound.trans (add_le_add (Real.sqrt_le_sqrt rootBound) prefixH)
  have gLp := coupledDerivative_memL2 p k a b e r kap he hr hk
  have actionTime := FreeSurfaceHilbertWeakEnergy.dual_action_integrable (timeMeasure a b) e
    (coupledDerivative p k e r kap) he gLp
  have actionInterval := intervalIntegrable_of_time actionTime ha hb
  have dissipationInterval := intervalIntegrable_of_time
    (FreeSurfaceModeWeakEnergy.dissipation_integrable p k he) ha hb
  obtain ⟨D, _, _, energy, uniqueD⟩ :=
    FreeSurfaceModeWeakEnergy.weak_energy_representative p k hab he gLp weak
  have sameD := uniqueD E continuousE represents
  have identity := energy a ha b hb
  rw [← sameD ha, ← sameD hb] at identity
  have pointwise : (fun t => 2 * coupledDerivative p k e r kap t (e t) +
      ‖formVelocity p k (e t)‖ ^ 2) ≤ᵐ[volume.restrict (Icc a b)]
      (fun t => ‖r t‖ ^ 2 + 2 * ‖physicalKinematicInsert p k (kap t)‖ * M) := by
    filter_upwards [represents, ae_restrict_mem measurableSet_Icc] with t ht member
    have young := FreeSurfaceHilbertWeakEnergy.dual_action_young (r t) (formVelocity p k (e t))
    have signed := mul_le_mul_of_nonneg_left (le_abs_self (r t (formVelocity p k (e t))))
      (by norm_num : (0 : ℝ) ≤ 2)
    have innerBound : -inner ℝ (physicalKinematicInsert p k (kap t))
        (stateInclusion p k (e t)) ≤ ‖physicalKinematicInsert p k (kap t)‖ *
          ‖stateInclusion p k (e t)‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have traceBound : ‖stateInclusion p k (e t)‖ ≤ M := by
      rw [← ht]
      exact stateBound t member
    have productBound := mul_le_mul_of_nonneg_left traceBound
      (norm_nonneg (physicalKinematicInsert p k (kap t)))
    rw [coupledDerivative_pairing]
    nlinarith
  have compared := intervalIntegral.integral_mono_ae_restrict hab.le
    ((actionInterval.const_mul 2).add dissipationInterval)
    (rInterval.add ((hInterval.const_mul 2).mul_const M)) pointwise
  rw [intervalIntegral.integral_add (actionInterval.const_mul 2) dissipationInterval,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add rInterval ((hInterval.const_mul 2).mul_const M),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at compared
  simp only [Function.comp_apply] at compared
  have dissipationBound : (∫ t in a..b, ‖formVelocity p k (e t)‖ ^ 2) ≤ A + 2 * L * M := by
    dsimp only [A, L]
    nlinarith [sq_nonneg ‖E b‖]
  have traceSquareBound : M ^ 2 ≤ 2 * A + 2 * L ^ 2 := by
    dsimp only [M]
    nlinarith [sq_nonneg (Real.sqrt A - L)]
  have dissipationSquareBound : (∫ t in a..b, ‖formVelocity p k (e t)‖ ^ 2) ≤
      2 * A + 3 * L ^ 2 := by
    dsimp only [M] at dissipationBound
    nlinarith [sq_nonneg (Real.sqrt A - L)]
  have supremumBound : sSup ((fun t => ‖E t‖ ^ 2) '' Icc a b) ≤ 2 * A + 2 * L ^ 2 := by
    apply csSup_le (Nonempty.image _ ⟨a, ha⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact ((sq_le_sq₀ (norm_nonneg _) nonnegativeM).mpr (stateBound t ht)).trans traceSquareBound
  have kinematicSquareBound : L ^ 2 ≤ (b - a) * Qk :=
    (integral_norm_sq_bound hLp hab.le).trans
      (mul_le_mul_of_nonneg_left kinematic (sub_nonneg.mpr hab.le))
  unfold pathEnergy
  dsimp only [A] at supremumBound dissipationSquareBound
  nlinarith [sq_nonneg L]

end
end Navier.Semantics.FreeSurfaceModalPathEnergy
