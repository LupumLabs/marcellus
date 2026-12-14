import Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter
import Navier.Semantics.FreeSurfaceModeKineticHeight

/-! One further integration of the original kinetic physical-height bound. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeKineticStability FreeSurfaceModeKineticCandidate FreeSurfaceModeKineticHeight FreeSurfaceModeTraction
open FreeSurfaceSurfaceActiveObservationSpatial FreeSurfaceSurfaceActiveObservationShutter
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def envelope (H0 cH E0 delta A B a b t : ℝ) : ℝ :=
  H0 + cH * (E0 * (t - a) + delta / 2 * (t - a) ^ 2 +
    ((2 / 5 : ℝ) * ((A + B * (b - a)) / Real.sqrt 6)) * ((t - a) ^ 2 * Real.sqrt (t - a)))

def average (H0 cH E0 delta A B duration : ℝ) : ℝ :=
  H0 + cH * (E0 * duration / 2 + delta * duration ^ 2 / 6 +
    (4 / 35 : ℝ) * ((A + B * duration) / Real.sqrt 6) * duration ^ 2 * Real.sqrt duration)

theorem envelope_continuous (H0 cH E0 delta A B a b : ℝ) :
    Continuous (envelope H0 cH E0 delta A B a b) := by
  unfold envelope
  fun_prop

private theorem integral_shift_pow (a b : ℝ) (n : ℕ) :
    (∫ t in a..b, (t - a) ^ n) = (b - a) ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ n), sub_self, _root_.integral_pow]
  simp

theorem integral_shift_five_halves {a b : ℝ} (ordered : a ≤ b) :
    (∫ t in a..b, (t - a) ^ 2 * Real.sqrt (t - a)) =
      (2 / 7 : ℝ) * (b - a) ^ 3 * Real.sqrt (b - a) := by
  have power (x : ℝ) (nonnegative : 0 ≤ x) : x ^ 2 * Real.sqrt x = x ^ (5 / 2 : ℝ) := by
    calc
      _ = x ^ (2 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [Real.rpow_two, Real.sqrt_eq_rpow]
      _ = x ^ ((2 : ℝ) + 1 / 2) :=
        (Real.rpow_add_of_nonneg nonnegative (by norm_num) (by norm_num)).symm
      _ = _ := by norm_num
  have same : (∫ t in a..b, (t - a) ^ 2 * Real.sqrt (t - a)) =
      ∫ t in a..b, (t - a) ^ (5 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ordered] at ht
    exact power _ (sub_nonneg.mpr ht.1)
  rw [same, intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (5 / 2 : ℝ)),
    sub_self, _root_.integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 5 / 2))]
  norm_num
  have top : (b - a) ^ (7 / 2 : ℝ) = (b - a) ^ 3 * Real.sqrt (b - a) := by
    calc
      _ = (b - a) ^ ((3 : ℝ) + 1 / 2) := by norm_num
      _ = (b - a) ^ (3 : ℝ) * (b - a) ^ (1 / 2 : ℝ) :=
        Real.rpow_add_of_nonneg (sub_nonneg.mpr ordered) (by norm_num) (by norm_num)
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (b - a) 3]; norm_num
  rw [top]
  ring

theorem envelope_integral {a b : ℝ} (ordered : a ≤ b) (H0 cH E0 delta A B : ℝ) :
    (∫ t in a..b, envelope H0 cH E0 delta A B a b t) =
      (b - a) * average H0 cH E0 delta A B (b - a) := by
  let Q := (2 / 5 : ℝ) * ((A + B * (b - a)) / Real.sqrt 6)
  have h0 : IntervalIntegrable (fun _ : ℝ => H0) volume a b := continuous_const.intervalIntegrable a b
  have h1 : IntervalIntegrable (fun t : ℝ => E0 * (t - a)) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => E0 * (t - a))).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun t : ℝ => delta / 2 * (t - a) ^ 2) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => delta / 2 * (t - a) ^ 2)).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun t : ℝ => Q * ((t - a) ^ 2 * Real.sqrt (t - a))) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => Q * ((t - a) ^ 2 * Real.sqrt (t - a)))).intervalIntegrable a b
  change (∫ t in a..b, H0 + cH * (E0 * (t - a) + delta / 2 * (t - a) ^ 2 +
    Q * ((t - a) ^ 2 * Real.sqrt (t - a)))) = _
  rw [intervalIntegral.integral_add h0 (((h1.add h2).add h3).const_mul cH),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_shift_five_halves ordered,
    integral_shift_pow a b 2]
  have first : (∫ t in a..b, t - a) = (b - a) ^ 2 / 2 := by
    have shifted := integral_shift_pow a b 1
    norm_num only [pow_one] at shifted
    exact shifted
  rw [first, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  unfold average Q
  ring

theorem box_polynomial_error_bound {a b : ℝ} (ordered : a < b)
    (reference candidate : ℝ → Fin 2 → PhaseVector)
    (continuousReference : ∀ i, ContinuousOn (fun t => reference t i) (Icc a b))
    (continuousCandidate : ∀ i, ContinuousOn (fun t => candidate t i) (Icc a b))
    (H0 cH E0 delta A B : Fin 2 → ℝ)
    (error : ∀ i, ∀ t ∈ Icc a b, ‖reference t i - candidate t i‖ ≤
      envelope (H0 i) (cH i) (E0 i) (delta i) (A i) (B i) a b t) :
    |boxExposure a b reference - boxExposure a b candidate| ≤
      gain * (average (H0 0) (cH 0) (E0 0) (delta 0) (A 0) (B 0) (b - a) +
        average (H0 1) (cH 1) (E0 1) (delta 1) (A 1) (B 1) (b - a)) := by
  have compare := box_difference_bound ordered reference candidate continuousReference continuousCandidate
    (fun i => envelope (H0 i) (cH i) (E0 i) (delta i) (A i) (B i) a b)
    (fun i => (envelope_continuous _ _ _ _ _ _ _ _).continuousOn) error
  rw [intervalIntegral.integral_add
    ((envelope_continuous _ _ _ _ _ _ _ _).intervalIntegrable a b)
    ((envelope_continuous _ _ _ _ _ _ _ _).intervalIntegrable a b),
    envelope_integral ordered.le, envelope_integral ordered.le] at compare
  convert compare using 1
  field_simp [(sub_pos.mpr ordered).ne']

/-- The original equation, candidate kinematics and actual residual bounds
provide the pointwise height estimate consumed by the same two-mode shutter. -/
theorem reference_candidate_box_bound (p : Point) {a b : ℝ} (ordered : a < b)
    (u : (i : Fin 2) → ℝ → W p (frequency i))
    (h : (i : Fin 2) → ℝ → H p (frequency i))
    (r : (i : Fin 2) → ℝ → StrongDual ℝ (V p (frequency i)))
    (U : (i : Fin 2) → ℝ → X p (frequency i))
    (C dC : (i : Fin 2) → ℝ → W p (frequency i))
    (hu : ∀ i, MemLp (u i) 2 (timeMeasure a b))
    (hh : ∀ i, MemLp (h i) 2 (timeMeasure a b))
    (hr : ∀ i, MemLp (r i) 2 (timeMeasure a b))
    (weak : ∀ i, HasWeakTimeDerivative p (frequency i) a b (u i)
      (evolutionRhs p (frequency i) (mixedLoad p (frequency i) (h i) (r i)) (u i)))
    (continuousU : ∀ i, ContinuousOn (U i) (Icc a b))
    (aeU : ∀ i, U i =ᵐ[timeMeasure a b] fun t => stateInclusion p (frequency i) (u i t))
    (derivative : ∀ i t, HasDerivAt (C i) (dC i t) t)
    (continuousDC : ∀ i, Continuous (dC i))
    (kinematic : ∀ i t, formPhysicalHeight p (frequency i) (dC i t) =
      normalVelocityTrace p (frequency i) (formVelocity p (frequency i) (C i t)))
    (delta A B : Fin 2 → ℝ)
    (positiveDelta : ∀ i, 0 ≤ delta i) (positiveA : ∀ i, 0 ≤ A i) (positiveB : ∀ i, 0 ≤ B i)
    (boundH : ∀ i x, x ∈ Icc a b → ‖kineticResidual p (frequency i) (h i) (dC i) x‖ ≤ delta i)
    (boundR : ∀ i x, x ∈ Icc a b →
      ‖formResidual p (frequency i) (r i) (C i) x‖ ≤ A i * (x - a) + B i * (x - a) ^ 2) :
    |boxExposure a b (fun t i => physicalHeight p (frequency i) (U i t)) -
      boxExposure a b (fun t i => formPhysicalHeight p (frequency i) (C i t))| ≤
        gain * ∑ i : Fin 2,
          average ‖physicalHeight p (frequency i) (U i a) - formPhysicalHeight p (frequency i) (C i a)‖
            (Real.sqrt (waveNumber (frequency i) / p.1.density))
            ‖U i a - stateInclusion p (frequency i) (C i a)‖ (delta i) (A i) (B i) (b - a) := by
  let H0 := fun i => ‖physicalHeight p (frequency i) (U i a) - formPhysicalHeight p (frequency i) (C i a)‖
  let E0 := fun i => ‖U i a - stateInclusion p (frequency i) (C i a)‖
  let cH := fun i => Real.sqrt (waveNumber (frequency i) / p.1.density)
  have actual (i : Fin 2) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖physicalHeight p (frequency i) (U i t) - formPhysicalHeight p (frequency i) (C i t)‖ ≤
        envelope (H0 i) (cH i) (E0 i) (delta i) (A i) (B i) a b t := by
    have bound := reference_candidate_height_polynomial p (frequency i) ordered (U i) (C i) (dC i)
      (hu i) (hh i) (hr i) (weak i) (continuousU i) (aeU i) (derivative i) (continuousDC i)
      (kinematic i) (positiveDelta i) (positiveA i) (positiveB i) (boundH i) (boundR i) t ht
    convert bound using 1
    dsimp [envelope, H0, E0, cH]
    ring
  have continuousC (i : Fin 2) : Continuous (C i) :=
    continuous_iff_continuousAt.mpr (fun t => (derivative i t).continuousAt)
  have compare := box_polynomial_error_bound ordered
    (fun t i => physicalHeight p (frequency i) (U i t))
    (fun t i => formPhysicalHeight p (frequency i) (C i t))
    (fun i => (physicalHeight p (frequency i)).continuous.comp_continuousOn (continuousU i))
    (fun i => ((formPhysicalHeight p (frequency i)).continuous.comp (continuousC i)).continuousOn)
    H0 cH E0 delta A B actual
  simpa only [Fin.sum_univ_two] using compare

end
end Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope
