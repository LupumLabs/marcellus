import Navier.Semantics.FreeSurfaceModeKineticCandidate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Physical height error with an additional time integration of the actual
mixed residual estimate. The initial state and height mismatches remain explicit. -/

namespace Navier.Semantics.FreeSurfaceModeKineticHeight

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeKineticTrace FreeSurfaceModeKineticStability FreeSurfaceModeKineticCandidate
open FreeSurfaceModeTraction
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable section

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (continuous : Continuous f) (a b : ℝ) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨D, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  refine (memLp_const D).mono' continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact bound x hx

private theorem residual_memL2 (p : Point) (k : Frequency) {a b : ℝ}
    {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)} (C dC : ℝ → W p k)
    (hh : MemLp h 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC) :
    MemLp (kineticResidual p k h dC) 2 (timeMeasure a b) ∧
      MemLp (formResidual p k r C) 2 (timeMeasure a b) := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  exact ⟨hh.sub ((candidateAcceleration p k).comp_memLp' (continuous_memL2 dC continuousDC a b)),
    hr.sub ((candidateMomentum p k).comp_memLp' (continuous_memL2 C continuousC a b))⟩

def residualRadius (p : Point) (k : Frequency) (E : ℝ)
    (h : ℝ → H p k) (r : ℝ → StrongDual ℝ (V p k)) (s t : ℝ) : ℝ :=
  Real.sqrt (E ^ 2 + (1 / 2 : ℝ) * ∫ x in s..t, ‖r x‖ ^ 2) + ∫ x in s..t, ‖h x‖

theorem residualRadius_continuousOn (p : Point) (k : Frequency) {a b s t : ℝ}
    (E : ℝ) {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)}
    (hh : MemLp h 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    ContinuousOn (residualRadius p k E h r s) (Icc s t) := by
  have hInterval := intervalIntegrable_of_time
    (hh.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hs ht
  have rInterval := intervalIntegrable_of_time hr.norm.integrable_sq hs ht
  have hPrefix := intervalIntegral.continuousOn_primitive_interval' hInterval
    (a := s) left_mem_uIcc
  have rPrefix := intervalIntegral.continuousOn_primitive_interval' rInterval
    (a := s) left_mem_uIcc
  rw [uIcc_of_le order] at hPrefix rPrefix
  exact (continuousOn_const.add (continuousOn_const.mul rPrefix)).sqrt.add hPrefix

/-- Every radius here is derived from the original equation through subtraction;
there is no supplied error bound or assumed evolution operator. -/
theorem reference_candidate_height_bound (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)}
    (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (mixedLoad p k h r) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t))) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖physicalHeight p k (U t) - formPhysicalHeight p k (C t)‖ ≤
        ‖physicalHeight p k (U s) - formPhysicalHeight p k (C s)‖ +
          Real.sqrt (waveNumber k / p.1.density) *
            ∫ x in s..t, residualRadius p k ‖U s - stateInclusion p k (C s)‖
              (kineticResidual p k h dC) (formResidual p k r C) s x := by
  have continuousC : Continuous C := continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt
  obtain ⟨hhResidual, hrResidual⟩ := residual_memL2 p k C dC hh hr derivative continuousDC
  have stateBound := reference_candidate_state_bound p k ordered U C dC hu hh hr
    weak continuousU aeU derivative continuousDC kinematic
  intro s hs t ht order
  have radiusContinuous := residualRadius_continuousOn p k
    ‖U s - stateInclusion p k (C s)‖ hhResidual hrResidual hs ht order
  have velocityContinuous : ContinuousOn
      (fun x => velocity p k (U x) - candidateAcceleration p k (C x)) (Icc s t) :=
    (((velocity p k).continuous.comp_continuousOn continuousU).sub
      ((candidateAcceleration p k).continuous.comp continuousC).continuousOn).mono
        (Icc_subset_Icc hs.1 ht.2)
  have integrated :
      (∫ x in s..t, ‖velocity p k (U x) - candidateAcceleration p k (C x)‖) ≤
        ∫ x in s..t, residualRadius p k ‖U s - stateInclusion p k (C s)‖
          (kineticResidual p k h dC) (formResidual p k r C) s x := by
    apply intervalIntegral.integral_mono_on order
      (velocityContinuous.norm.intervalIntegrable_of_Icc order)
      (radiusContinuous.intervalIntegrable_of_Icc order)
    intro x hx
    have projected : ‖velocity p k (U x) - candidateAcceleration p k (C x)‖ ≤
        ‖U x - stateInclusion p k (C x)‖ := by
      simpa only [map_sub, stateInclusion_velocity, candidateAcceleration,
        ContinuousLinearMap.comp_apply] using velocity_norm p k (U x - stateInclusion p k (C x))
    exact projected.trans (stateBound s hs x ((Icc_subset_Icc hs.1 ht.2) hx) hx.1)
  exact (reference_candidate_height_integral p k U C dC (mixedLoad_memL2 p k hh hr)
    hu weak continuousU aeU derivative kinematic s hs t ht order).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left integrated (Real.sqrt_nonneg _)))

private theorem integral_shift_pow (a t : ℝ) (n : ℕ) :
    (∫ x in a..t, (x - a) ^ n) = (t - a) ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ n), sub_self,
    _root_.integral_pow]
  simp

private theorem integral_shift_three_halves {a t : ℝ} (ordered : a ≤ t) :
    (∫ x in a..t, (x - a) * Real.sqrt (x - a)) =
      (2 / 5 : ℝ) * (t - a) ^ 2 * Real.sqrt (t - a) := by
  have power (x : ℝ) (hx : 0 ≤ x) : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)).symm
      _ = _ := by norm_num
  have changeIntegral : (∫ x in a..t, (x - a) * Real.sqrt (x - a)) =
      ∫ x in a..t, (x - a) ^ (3 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ordered] at hx
    exact power _ (sub_nonneg.mpr hx.1)
  rw [changeIntegral, intervalIntegral.integral_comp_sub_right
    (fun x : ℝ => x ^ (3 / 2 : ℝ)), sub_self,
    _root_.integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 3 / 2))]
  norm_num
  have powerTop : (t - a) ^ (5 / 2 : ℝ) = (t - a) ^ 2 * Real.sqrt (t - a) := by
    calc
      _ = (t - a) ^ ((2 : ℝ) + 1 / 2) := by norm_num
      _ = (t - a) ^ (2 : ℝ) * (t - a) ^ (1 / 2 : ℝ) :=
        Real.rpow_add_of_nonneg (sub_nonneg.mpr ordered) (by norm_num) (by norm_num)
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t - a) 2]; norm_num
  rw [powerTop]
  ring

/-- A constant kinetic residual and a linear plus quadratic form-dual residual
retain distinct small-time powers. The bounds concern the defined residuals. -/
theorem residualRadius_polynomial_bound (p : Point) (k : Frequency) {a b : ℝ}
    {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)}
    (hh : MemLp h 2 (timeMeasure a b)) (hr : MemLp r 2 (timeMeasure a b))
    {E delta A B : ℝ} (positiveE : 0 ≤ E) (_positiveDelta : 0 ≤ delta)
    (positiveA : 0 ≤ A) (positiveB : 0 ≤ B)
    (boundH : ∀ x ∈ Icc a b, ‖h x‖ ≤ delta)
    (boundR : ∀ x ∈ Icc a b, ‖r x‖ ≤ A * (x - a) + B * (x - a) ^ 2) :
    ∀ t ∈ Icc a b, residualRadius p k E h r a t ≤
      E + delta * (t - a) + ((A + B * (b - a)) / Real.sqrt 6) *
        ((t - a) * Real.sqrt (t - a)) := by
  intro t ht
  let Q := A + B * (b - a)
  have positiveTime : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have positiveQ : 0 ≤ Q := add_nonneg positiveA (mul_nonneg positiveB (sub_nonneg.mpr (ht.1.trans ht.2)))
  have hInterval := intervalIntegrable_of_time
    (hh.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  have rInterval := intervalIntegrable_of_time hr.norm.integrable_sq
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  have hCompare : (∫ x in a..t, ‖h x‖) ≤ delta * (t - a) := by
    have compare := intervalIntegral.integral_mono_on ht.1 hInterval
      (continuous_const.intervalIntegrable a t) (fun x hx => boundH x ⟨hx.1, hx.2.trans ht.2⟩)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using compare
  have rCompare : (∫ x in a..t, ‖r x‖ ^ 2) ≤ Q ^ 2 * (t - a) ^ 3 / 3 := by
    have majorant : Continuous (fun x : ℝ => Q ^ 2 * (x - a) ^ 2) := by fun_prop
    have compare := intervalIntegral.integral_mono_on ht.1 rInterval
      (majorant.intervalIntegrable a t) (fun x hx => by
        have nonnegative : 0 ≤ x - a := sub_nonneg.mpr hx.1
        have duration : x - a ≤ b - a := sub_le_sub_right (hx.2.trans ht.2) a
        have linear : ‖r x‖ ≤ Q * (x - a) :=
          (boundR x ⟨hx.1, hx.2.trans ht.2⟩).trans (by
            dsimp [Q]
            nlinarith [mul_le_mul_of_nonneg_left duration (mul_nonneg positiveB nonnegative)])
        simpa only [mul_pow] using
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg positiveQ nonnegative)).2 linear)
    rw [intervalIntegral.integral_const_mul, integral_shift_pow] at compare
    norm_num only [Nat.cast_ofNat] at compare
    nlinarith [compare]
  let q := Q / Real.sqrt 6 * ((t - a) * Real.sqrt (t - a))
  have positiveq : 0 ≤ q := mul_nonneg (div_nonneg positiveQ (Real.sqrt_nonneg _))
    (mul_nonneg positiveTime (Real.sqrt_nonneg _))
  have qSquare : q ^ 2 = Q ^ 2 * (t - a) ^ 3 / 6 := by
    dsimp [q]
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt positiveTime]
    ring
  have rootBound : Real.sqrt (E ^ 2 + (1 / 2 : ℝ) * ∫ x in a..t, ‖r x‖ ^ 2) ≤ E + q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg positiveE positiveq, ?_⟩
    nlinarith [mul_nonneg positiveE positiveq]
  dsimp [residualRadius]
  dsimp [Q, q] at rootBound
  nlinarith

private theorem integral_polynomial_radius {a t E delta Q : ℝ} (ordered : a ≤ t) :
    (∫ x in a..t, E + delta * (x - a) + Q / Real.sqrt 6 * ((x - a) * Real.sqrt (x - a))) =
      E * (t - a) + delta * (t - a) ^ 2 / 2 +
        (2 / 5 : ℝ) * (Q / Real.sqrt 6) * (t - a) ^ 2 * Real.sqrt (t - a) := by
  have linear : Continuous (fun x : ℝ => delta * (x - a)) := by fun_prop
  have fractional : Continuous (fun x : ℝ => (x - a) * Real.sqrt (x - a)) := by fun_prop
  have first : (∫ x in a..t, x - a) = (t - a) ^ 2 / 2 := by
    have shifted := integral_shift_pow a t 1
    norm_num only [pow_one] at shifted
    exact shifted
  have h1 : IntervalIntegrable (fun _ : ℝ => E) volume a t := continuous_const.intervalIntegrable a t
  have h2 : IntervalIntegrable (fun x : ℝ => delta * (x - a)) volume a t := linear.intervalIntegrable a t
  have h3 : IntervalIntegrable (fun x : ℝ => Q / Real.sqrt 6 * ((x - a) * Real.sqrt (x - a))) volume a t :=
    (continuous_const.mul fractional).intervalIntegrable a t
  rw [intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, first, integral_shift_three_halves ordered]
  simp only [smul_eq_mul]
  ring

/-- Explicit height error on the original absolute interval. A compatible
from-rest candidate has zero initial mismatches, so the H and V-dual residuals
contribute respectively quadratic and five-halves height error. -/
theorem reference_candidate_height_polynomial (p : Point) (k : Frequency) {a b : ℝ} (ordered : a < b)
    {u : ℝ → W p k} {h : ℝ → H p k} {r : ℝ → StrongDual ℝ (V p k)}
    (U : ℝ → X p k) (C dC : ℝ → W p k)
    (hu : MemLp u 2 (timeMeasure a b)) (hh : MemLp h 2 (timeMeasure a b))
    (hr : MemLp r 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u (evolutionRhs p k (mixedLoad p k h r) u))
    (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (derivative : ∀ t, HasDerivAt C (dC t) t) (continuousDC : Continuous dC)
    (kinematic : ∀ t, formPhysicalHeight p k (dC t) = normalVelocityTrace p k (formVelocity p k (C t)))
    {delta A B : ℝ} (positiveDelta : 0 ≤ delta) (positiveA : 0 ≤ A) (positiveB : 0 ≤ B)
    (boundH : ∀ x ∈ Icc a b, ‖kineticResidual p k h dC x‖ ≤ delta)
    (boundR : ∀ x ∈ Icc a b, ‖formResidual p k r C x‖ ≤ A * (x - a) + B * (x - a) ^ 2) :
    ∀ t ∈ Icc a b,
      ‖physicalHeight p k (U t) - formPhysicalHeight p k (C t)‖ ≤
        ‖physicalHeight p k (U a) - formPhysicalHeight p k (C a)‖ +
          Real.sqrt (waveNumber k / p.1.density) *
            (‖U a - stateInclusion p k (C a)‖ * (t - a) + delta * (t - a) ^ 2 / 2 +
              (2 / 5 : ℝ) * ((A + B * (b - a)) / Real.sqrt 6) *
                (t - a) ^ 2 * Real.sqrt (t - a)) := by
  obtain ⟨hhResidual, hrResidual⟩ := residual_memL2 p k C dC hh hr derivative continuousDC
  have atA : a ∈ Icc a b := left_mem_Icc.mpr ordered.le
  intro t ht
  have integrated : (∫ x in a..t, residualRadius p k ‖U a - stateInclusion p k (C a)‖
      (kineticResidual p k h dC) (formResidual p k r C) a x) ≤
        ‖U a - stateInclusion p k (C a)‖ * (t - a) + delta * (t - a) ^ 2 / 2 +
          (2 / 5 : ℝ) * ((A + B * (b - a)) / Real.sqrt 6) * (t - a) ^ 2 * Real.sqrt (t - a) := by
    have radiusContinuous := residualRadius_continuousOn p k
      ‖U a - stateInclusion p k (C a)‖ hhResidual hrResidual atA ht ht.1
    have majorant : Continuous (fun x : ℝ => ‖U a - stateInclusion p k (C a)‖ +
        delta * (x - a) + ((A + B * (b - a)) / Real.sqrt 6) * ((x - a) * Real.sqrt (x - a))) := by
      fun_prop
    have compare := intervalIntegral.integral_mono_on ht.1
      (radiusContinuous.intervalIntegrable_of_Icc (μ := volume) ht.1)
      (majorant.intervalIntegrable (μ := volume) a t)
      (fun x hx => residualRadius_polynomial_bound p k hhResidual hrResidual (norm_nonneg _)
        positiveDelta positiveA positiveB boundH boundR x ⟨hx.1, hx.2.trans ht.2⟩)
    rw [integral_polynomial_radius ht.1] at compare
    exact compare
  exact (reference_candidate_height_bound p k ordered U C dC hu hh hr weak continuousU aeU
    derivative continuousDC kinematic a atA t ht ht.1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left integrated (Real.sqrt_nonneg _)))

end
end Navier.Semantics.FreeSurfaceModeKineticHeight
