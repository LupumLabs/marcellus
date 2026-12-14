import Navier.Semantics.FreeSurfaceWeakEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Conditional weak stability on the concrete weighted state triple. -/

namespace Navier.Semantics.FreeSurfaceWeakStability

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace
open FreeSurfaceTimeRegularization FreeSurfaceWeakEnergy FreeSurfaceCellCertificate
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def coupledDerivative (p : Point) (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p))
    (zeta : ℝ → PhaseVector) (t : ℝ) : StrongDual ℝ (W p) :=
  -coupledForm p (u t) + momentumInsert p (r t) -
    pivot p (physicalKinematicInsert p (zeta t))

theorem coupledDerivative_memL2 (p : Point) (a b : ℝ)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b)) :
    MemLp (coupledDerivative p u r zeta) 2 (timeMeasure a b) := by
  exact (((coupledForm p).comp_memLp' hu).neg.add ((momentumInsert p).comp_memLp' hr)).sub
    (((pivot p).comp (physicalKinematicInsert p)).comp_memLp' hzeta)

theorem coupledDerivative_pairing (p : Point) (u : ℝ → W p)
    (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector) (t : ℝ) :
    coupledDerivative p u r zeta t (u t) = -‖formVelocity p (u t)‖ ^ 2 +
      r t (formVelocity p (u t)) -
        inner ℝ (physicalKinematicInsert p (zeta t)) (stateInclusion p (u t)) := by
  simp only [coupledDerivative, sub_apply, add_apply, neg_apply,
    coupledForm_self, momentumInsert_apply, pivot_apply]

theorem coupledDerivative_pairing_bound (p : Point) (u : ℝ → W p)
    (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector) (t : ℝ) :
    coupledDerivative p u r zeta t (u t) ≤ ‖r t‖ ^ 2 / 4 +
      ‖physicalKinematicInsert p (zeta t)‖ * ‖stateInclusion p (u t)‖ := by
  rw [coupledDerivative_pairing]
  have momentum : r t (formVelocity p (u t)) ≤ ‖r t‖ * ‖formVelocity p (u t)‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (r t).le_opNorm _)
  have kinematic : -inner ℝ (physicalKinematicInsert p (zeta t)) (stateInclusion p (u t)) ≤
      ‖physicalKinematicInsert p (zeta t)‖ * ‖stateInclusion p (u t)‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  nlinarith [sq_nonneg (‖formVelocity p (u t)‖ - ‖r t‖ / 2)]

private theorem sqrt_dist_bound {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    dist (Real.sqrt x) (Real.sqrt y) ≤ (1 / Real.sqrt c) * dist x y := by
  have sx := Real.sq_sqrt (hc.le.trans hx)
  have sy := Real.sq_sqrt (hc.le.trans hy)
  have denominator : Real.sqrt c ≤ Real.sqrt x + Real.sqrt y :=
    (Real.sqrt_le_sqrt hx).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have identity : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    nlinarith
  have bound : |Real.sqrt x - Real.sqrt y| * Real.sqrt c ≤ |x - y| := by
    calc
      _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
        mul_le_mul_of_nonneg_left denominator (abs_nonneg _)
      _ = |x - y| := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
          ← abs_mul, identity]
  rw [Real.dist_eq, Real.dist_eq]
  have result := (le_div_iff₀ (Real.sqrt_pos.2 hc)).2 bound
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using result

private theorem sqrt_absolutelyContinuous {f : ℝ → ℝ} {a b c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hc : 0 < c)
    (lower : ∀ t ∈ uIcc a b, c ≤ f t) :
    AbsolutelyContinuousOnInterval (fun t => Real.sqrt (f t)) a b := by
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  apply squeeze_zero' (Eventually.of_forall (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))) ?_
    (by simpa using hf.const_mul (1 / Real.sqrt c))
  rw [eventually_inf_principal]
  filter_upwards with E hE
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  simpa only [one_div] using
    sqrt_dist_bound hc (lower _ (hE.1 i hi).1) (lower _ (hE.1 i hi).2)

private theorem scalar_mixed_comparison_pos {a b A epsilon : ℝ} (hab : a ≤ b)
    (N h : ℝ → ℝ) (continuousN : ContinuousOn N (Icc a b))
    (nonnegativeN : ∀ t, 0 ≤ N t) (nonnegativeH : ∀ t, 0 ≤ h t)
    (integrableH : IntervalIntegrable h volume a b) (nonnegativeA : 0 ≤ A)
    (positive : 0 < epsilon)
    (energy : ∀ t ∈ Icc a b, (N t) ^ 2 ≤ A + 2 * ∫ x in a..t, h x * N x) :
    N b ≤ Real.sqrt (A + epsilon) + ∫ x in a..b, h x := by
  have continuousN' : ContinuousOn N (uIcc a b) := by rwa [uIcc_of_le hab]
  have action : IntervalIntegrable (fun x => h x * N x) volume a b :=
    integrableH.mul_continuousOn continuousN'
  let F : ℝ → ℝ := fun t => A + epsilon + 2 * ∫ x in a..t, h x * N x
  have lower : ∀ t ∈ Icc a b, epsilon ≤ F t := by
    intro t ht
    have integralNonnegative := intervalIntegral.integral_nonneg_of_forall (μ := volume) ht.1
      (fun x => mul_nonneg (nonnegativeH x) (nonnegativeN x))
    dsimp [F]
    linarith
  have normBound : ∀ t ∈ Icc a b, N t ≤ Real.sqrt (F t) := by
    intro t ht
    apply Real.le_sqrt_of_sq_le
    have := energy t ht
    dsimp [F]
    linarith
  have primitiveAC := action.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have constantAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => A + epsilon) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => A + epsilon)).contDiffOn.absolutelyContinuousOnInterval
  have fac : AbsolutelyContinuousOnInterval F a b := constantAC.add (primitiveAC.const_mul 2)
  have rootAC : AbsolutelyContinuousOnInterval (fun t => Real.sqrt (F t)) a b :=
    sqrt_absolutelyContinuous fac positive (by simpa only [uIcc_of_le hab] using lower)
  have rootDerivativeBound : ∀ᵐ t, t ∈ Icc a b → deriv (fun x => Real.sqrt (F x)) t ≤ h t := by
    filter_upwards [action.ae_hasDerivAt_integral] with t derivative ht
    have lowerAt := lower t ht
    have positiveAt : 0 < F t := positive.trans_le lowerAt
    have derivativeF : HasDerivAt F (2 * (h t * N t)) t :=
      ((derivative (by simpa only [uIcc_of_le hab] using ht) a (by simp)).const_mul 2).const_add _
    rw [(derivativeF.sqrt positiveAt.ne').deriv]
    apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 positiveAt))).2
    have product := mul_le_mul_of_nonneg_left (normBound t ht) (nonnegativeH t)
    nlinarith
  have comparison := intervalIntegral.integral_mono_ae_restrict hab rootAC.intervalIntegrable_deriv integrableH
    ((ae_restrict_iff' measurableSet_Icc).mpr rootDerivativeBound)
  rw [rootAC.integral_deriv_eq_sub] at comparison
  have initial : F a = A + epsilon := by simp only [F, intervalIntegral.integral_same, mul_zero, add_zero]
  rw [initial] at comparison
  have terminal := normBound b ⟨hab, le_rfl⟩
  linarith

theorem scalar_mixed_comparison {a b A : ℝ} (hab : a ≤ b)
    (N h : ℝ → ℝ) (continuousN : ContinuousOn N (Icc a b))
    (nonnegativeN : ∀ t, 0 ≤ N t) (nonnegativeH : ∀ t, 0 ≤ h t)
    (integrableH : IntervalIntegrable h volume a b) (nonnegativeA : 0 ≤ A)
    (energy : ∀ t ∈ Icc a b, (N t) ^ 2 ≤ A + 2 * ∫ x in a..t, h x * N x) :
    N b ≤ Real.sqrt A + ∫ x in a..b, h x := by
  apply le_of_forall_pos_le_add
  intro delta positive
  have estimate := scalar_mixed_comparison_pos hab N h continuousN nonnegativeN nonnegativeH
    integrableH nonnegativeA (sq_pos_of_pos positive) energy
  have root : Real.sqrt (A + delta ^ 2) ≤ Real.sqrt A + delta := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (Real.sqrt_nonneg _) positive.le, ?_⟩
    nlinarith [Real.sq_sqrt nonnegativeA, mul_nonneg (Real.sqrt_nonneg A) positive.le]
  linarith

private theorem intervalIntegrable_of_time {E : Type*} [NormedAddCommGroup E]
    {a b s t : ℝ} {f : ℝ → E} (hf : Integrable f (timeMeasure a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  change IntegrableOn f (Icc a b) at hf
  exact hf.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht))

private theorem representative_mixed_bound (p : Point) {a b s t : ℝ}
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b)) (U : ℝ → X p)
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun x => stateInclusion p (u x))
    (energy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
      2 * ∫ x in s..t, coupledDerivative p u r zeta x (u x))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    ‖U t‖ ≤ Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
      ∫ x in s..t, ‖physicalKinematicInsert p (zeta x)‖ := by
  have gLp := coupledDerivative_memL2 p a b u r zeta hu hr hzeta
  have actionIntegrable := dual_action_integrable p (timeMeasure a b) u
    (coupledDerivative p u r zeta) hu gLp
  have rIntegrable := hr.norm.integrable_sq
  have hIntegrable := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (((physicalKinematicInsert p).comp_memLp' hzeta).norm)
  have hInterval := intervalIntegrable_of_time hIntegrable hs ht
  have rInterval := intervalIntegrable_of_time rIntegrable hs ht
  have subinterval : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have nonnegativeR : 0 ≤ ∫ x in s..t, ‖r x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall order (fun _ => sq_nonneg _)
  apply scalar_mixed_comparison order (fun x => ‖U x‖)
    (fun x => ‖physicalKinematicInsert p (zeta x)‖) (continuousU.norm.mono subinterval)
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
  have agree : U =ᵐ[volume.restrict (Icc s x)] fun y => stateInclusion p (u y) := by
    exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 inside.2) aeU
  have pointwise : (fun y => coupledDerivative p u r zeta y (u y)) ≤ᵐ[volume.restrict (Icc s x)]
      (fun y => ‖r y‖ ^ 2 / 4 + ‖physicalKinematicInsert p (zeta y)‖ * ‖U y‖) := by
    filter_upwards [agree] with y hy
    rw [hy]
    exact coupledDerivative_pairing_bound p u r zeta y
  have comparison := intervalIntegral.integral_mono_ae_restrict hx.1 actionSmall
    ((rSmall.div_const 4).add hProduct) pointwise
  rw [intervalIntegral.integral_add (rSmall.div_const 4) hProduct,
    intervalIntegral.integral_div] at comparison
  simp only [Function.comp_apply] at comparison
  have momentumPrefix := intervalIntegral.integral_mono_interval (a := s) (b := x) (c := s) (d := t)
    le_rfl hx.1 hx.2 (ae_of_all _ (fun _ => sq_nonneg _)) rInterval
  have identity := energy s hs x inside
  nlinarith

theorem weak_stability (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p)) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u r zeta)) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ≤ Real.sqrt (‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) +
          ∫ x in s..t, ‖physicalKinematicInsert p (zeta x)‖) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) := by
  obtain ⟨U, continuousU, aeU, energy, unique⟩ := weak_energy_representative p hab hu
    (coupledDerivative_memL2 p a b u r zeta hu hr hzeta) weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  intro s hs t ht order
  exact representative_mixed_bound p u r zeta hu hr hzeta U continuousU aeU energy hs ht order

theorem kinematic_integral_physical (p : Point) (zeta : ℝ → PhaseVector) (s t : ℝ) :
    (∫ x in s..t, ‖physicalKinematicInsert p (zeta x)‖) =
      Real.sqrt (FreeSurfacePhysical.kappa p.1) * ∫ x in s..t, ‖zeta x‖ := by
  simp only [physicalKinematicInsert_norm, intervalIntegral.integral_const_mul]

theorem pure_momentum_stability (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p))
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u r (fun _ => 0))) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ^ 2 ≤ ‖U s‖ ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) := by
  obtain ⟨U, continuousU, aeU, bound, unique⟩ := weak_stability p hab u r (fun _ => 0) hu hr
    (memLp_const _) weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  intro s hs t ht order
  have estimate := bound s hs t ht order
  simp only [map_zero, norm_zero, intervalIntegral.integral_zero, add_zero] at estimate
  exact (Real.le_sqrt (norm_nonneg _) (by
    have nonnegative := intervalIntegral.integral_nonneg_of_forall (μ := volume) order
      (fun x => sq_nonneg ‖r x‖)
    positivity)).mp estimate

theorem zero_start_momentum_gain (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (r : ℝ → StrongDual ℝ (V p))
    (hu : MemLp u 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u r (fun _ => 0))) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → U s = 0 →
        ‖U t‖ ≤ (1 / Real.sqrt 2) * Real.sqrt (∫ x in s..t, ‖r x‖ ^ 2)) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) := by
  obtain ⟨U, continuousU, aeU, bound, unique⟩ := pure_momentum_stability p hab u r hu hr weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  intro s hs t ht order zero
  have estimate := bound s hs t ht order
  simp only [zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at estimate
  calc
    ‖U t‖ ≤ Real.sqrt ((1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) :=
      Real.le_sqrt_of_sq_le estimate
    _ = (1 / Real.sqrt 2) * Real.sqrt (∫ x in s..t, ‖r x‖ ^ 2) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]

theorem kinematic_only_stability (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (zeta : ℝ → PhaseVector)
    (hu : MemLp u 2 (timeMeasure a b)) (hzeta : MemLp zeta 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (coupledDerivative p u (fun _ => 0) zeta)) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
        ‖U t‖ ≤ ‖U s‖ + ∫ x in s..t, ‖physicalKinematicInsert p (zeta x)‖) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) := by
  obtain ⟨U, continuousU, aeU, bound, unique⟩ := weak_stability p hab u (fun _ => 0) zeta
    hu (memLp_const _) hzeta weak
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  intro s hs t ht order
  have estimate := bound s hs t ht order
  simpa only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), intervalIntegral.integral_zero,
    mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using estimate

theorem homogeneous_contraction (p : Point) {a b : ℝ} (hab : a < b)
    (u : ℝ → W p) (hu : MemLp u 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u (fun t => -coupledForm p (u t))) :
    ∃ U : ℝ → X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖U t‖ ≤ ‖U s‖) ∧
      (∀ Q : ℝ → X p, ContinuousOn Q (Icc a b) →
        (Q =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t)) → EqOn Q U (Icc a b)) := by
  have weak' : HasWeakTimeDerivative p a b u
      (coupledDerivative p u (fun _ => 0) (fun _ => 0)) := by
    have same : coupledDerivative p u (fun _ => 0) (fun _ => 0) =
        (fun t => -coupledForm p (u t)) := by
      funext t
      simp only [coupledDerivative, map_zero, add_zero, sub_zero]
    rw [same]
    exact weak
  obtain ⟨U, continuousU, aeU, bound, unique⟩ := pure_momentum_stability p hab u (fun _ => 0)
    hu (memLp_const _) weak'
  refine ⟨U, continuousU, aeU, ?_, unique⟩
  intro s hs t ht order
  have estimate := bound s hs t ht order
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), intervalIntegral.integral_zero,
    mul_zero, add_zero] at estimate
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp estimate

theorem same_reference_jump_bound (p : Point) (reference before after : X p) :
    ‖reference - after‖ ≤ ‖reference - before‖ + ‖after - before‖ := by
  have identity : reference - after = (reference - before) - (after - before) := by abel
  rw [identity]
  exact norm_sub_le _ _

end
end Navier.Semantics.FreeSurfaceWeakStability
