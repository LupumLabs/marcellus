import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Moment
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.SourceCartesian
import Navier.FreeSurfaceResponseCurl.GraphMechanical.Bounds

/-! Uniform bounds on the cubic-area wind work error from the original
rational trajectory coefficients. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate (PhaseVector)
open GraphStress (heightGradient slopeSquare)
open GraphMechanical (areaError)
open Set
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

noncomputable section

def phaseCap {n : ℕ} (f : Fin n → Fin 3 → Fin 2 → ℚ) (m : Fin 3) (ph : Fin 2) : ℚ :=
  ∑ j, |f j m ph|

def heightPhaseCap (c : Trajectory) : Fin 3 → Fin 2 → ℚ :=
  phaseCap fun j m ph => c.heightCoefficient m ph j

def heightCap (c : Trajectory) : ℚ := ∑ m, ∑ ph, heightPhaseCap c m ph

def slopeAmplitude (c : Trajectory) (a : Fin 2) : ℚ :=
  ∑ m, |Projection.waveQ c.parametersQ.fundamental m a| * (heightPhaseCap c m 0 + heightPhaseCap c m 1)

def slopeCap (c : Trajectory) : ℚ := 2 * ∑ a, slopeAmplitude c a ^ 2

def depthCap (c : Trajectory) : ℚ := 1 + 2 * heightCap c / c.parametersQ.depth

def tractionCap (c : Trajectory) (a : Fin 3) : ℚ :=
  ∑ m, ∑ ph, phaseCap (fun j n p => c.loadCoefficient n a p j) m ph

/-- Regrouping the terms by depth power gives the report's Horner sum.
The unused time and depth coefficients contribute zero. -/
def velocityCap (c : Trajectory) (a : Fin 3) : ℚ :=
  ∑ j : Fin 3, ∑ m : Fin 3, ∑ ph : Fin 2, ∑ d : Fin (c.depthDegree + 1),
    |(sourceModal c j m a ph).coeff d.val| * depthCap c ^ d.val

def powerCap (c : Trajectory) : ℚ := 2 * ∑ a, tractionCap c a * velocityCap c a

def windError (c : Trajectory) : ℚ := c.duration * (5 * slopeCap c ^ 4 / 128) * powerCap c

private theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 :=
  (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

private theorem phaseCap_nonneg {n : ℕ} (f : Fin n → Fin 3 → Fin 2 → ℚ) (m : Fin 3) (ph : Fin 2) :
    0 ≤ phaseCap f m ph := Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem heightCap_nonneg (c : Trajectory) : 0 ≤ heightCap c :=
  Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun ph _ => phaseCap_nonneg _ m ph

private theorem abs_powerValue_le {n : ℕ} (a : Fin n → ℚ) {θ : ℝ} (h : θ ∈ Icc 0 1) :
    |Trajectory.powerValue θ a| ≤ ∑ j, |(a j : ℝ)| := by
  unfold Trajectory.powerValue
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (pow_nonneg h.1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h.1 h.2)

private theorem physicalHeight_abs (p : Parameters) (f : Fin 3 → PhaseVector) (b : Fin 3 → Fin 2 → ℝ)
    (bounds : ∀ m ph, |f m ph| ≤ b m ph) (x : Horizontal) :
    |physicalHeight p f x| ≤ Real.sqrt 2 * ∑ m, ∑ ph, b m ph := by
  unfold physicalHeight bandHeight
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m _
  simp only [height_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ)), Fin.sum_univ_two]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (bounds m 0))
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (bounds m 1))

theorem heightCap_bound (c : Trajectory) {θ : ℝ} (h : θ ∈ Icc 0 1) (x : Horizontal) :
    |c.graph θ x| ≤ Real.sqrt 2 * (heightCap c : ℝ) := by
  unfold Trajectory.graph
  have bound (m : Fin 3) (ph : Fin 2) :
      |Trajectory.powerValue θ (c.heightCoefficient m ph)| ≤ (heightPhaseCap c m ph : ℝ) := by
    simpa only [heightPhaseCap, phaseCap, Rat.cast_sum, Rat.cast_abs] using
      abs_powerValue_le (c.heightCoefficient m ph) h
  simpa only [heightCap, Rat.cast_sum] using physicalHeight_abs c.parameters _ _ bound x

/-- The rational bed-clearance test guarantees that the graph remains above
the bed throughout the cell. -/
theorem wet_of_heightCap (c : Trajectory) (checked : 2 * heightCap c ^ 2 < c.parametersQ.depth ^ 2)
    {θ : ℝ} (h : θ ∈ Icc 0 1) (x : Horizontal) : -c.parameters.physical.1.depth < c.graph θ x := by
  have squared : (2 : ℝ) * (heightCap c : ℝ) ^ 2 < c.parameters.physical.1.depth ^ 2 := by
    change (2 : ℝ) * (heightCap c : ℝ) ^ 2 < (c.parametersQ.depth : ℝ) ^ 2
    exact_mod_cast checked
  have smaller : Real.sqrt 2 * (heightCap c : ℝ) < c.parameters.physical.1.depth := by
    apply lt_of_not_ge
    intro larger
    have hsq := pow_le_pow_left₀ c.parameters.physical.2.depth.le larger 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact (not_le_of_gt squared) hsq
  exact (abs_lt.mp ((heightCap_bound c h x).trans_lt smaller)).1

theorem depthCap_bound (c : Trajectory) {θ : ℝ} (h : θ ∈ Icc 0 1) (x : Horizontal) :
    |depthCoordinate c.parameters (c.graph θ x)| ≤ (depthCap c : ℝ) := by
  have hc : (0 : ℝ) ≤ heightCap c := by exact_mod_cast heightCap_nonneg c
  have hp := c.parameters.physical.2.depth
  have altitude : |c.graph θ x| ≤ 2 * (heightCap c : ℝ) :=
    (heightCap_bound c h x).trans (mul_le_mul_of_nonneg_right sqrt_two_le_two hc)
  unfold depthCoordinate depthCap
  push_cast
  change |(c.graph θ x + c.parameters.physical.1.depth) / c.parameters.physical.1.depth| ≤
    1 + 2 * (heightCap c : ℝ) / c.parameters.physical.1.depth
  rw [add_div, div_self hp.ne']
  calc
    _ ≤ |c.graph θ x / c.parameters.physical.1.depth| + |(1 : ℝ)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_div, abs_of_pos hp, abs_one, add_comm]; gcongr

private theorem slope_power_cap (c : Trajectory) (a : Fin 2) (m : Fin 3) (ph : Fin 2) {θ : ℝ}
    (h : θ ∈ Icc 0 1) :
    |Trajectory.powerValue θ (fun j => slopePhase c a j m ph)| ≤
      (|Projection.waveQ c.parametersQ.fundamental m a| * heightPhaseCap c m (1 - ph) : ℚ) := by
  apply (abs_powerValue_le _ h).trans
  simp only [heightPhaseCap, phaseCap, Rat.cast_mul, Rat.cast_sum, Rat.cast_abs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  fin_cases ph <;> simp [slopePhase, Stretching.quarterTurn, abs_mul]

theorem slopeCap_bound (c : Trajectory) {θ : ℝ} (h : θ ∈ Icc 0 1) (x : Horizontal) :
    slopeSquare (heightGradient (c.graph θ) x) ≤ (slopeCap c : ℝ) := by
  have b (a : Fin 2) : |heightGradient (c.graph θ) x a| ≤ Real.sqrt 2 * (slopeAmplitude c a : ℝ) := by
    rw [slope_eq_height]
    let cap (m : Fin 3) (ph : Fin 2) : ℝ :=
      (|Projection.waveQ c.parametersQ.fundamental m a| * heightPhaseCap c m (1 - ph) : ℚ)
    refine (physicalHeight_abs c.parameters _ cap (fun m ph => slope_power_cap c a m ph h) x).trans_eq ?_
    congr 1
    unfold cap slopeAmplitude
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Fin.sum_univ_two]
    apply Finset.sum_congr rfl
    intro m _
    simp only [sub_zero, sub_self]
    ring
  have square (a : Fin 2) : (heightGradient (c.graph θ) x a) ^ 2 ≤ 2 * (slopeAmplitude c a : ℝ) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (b a))).2 (b a)
    rwa [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  unfold slopeSquare slopeCap
  push_cast
  rw [Fin.sum_univ_two, mul_add]
  exact add_le_add (square 0) (square 1)

private theorem tractionCap_bound (c : Trajectory) (a : Fin 3) {θ : ℝ} (h : θ ∈ Icc 0 1)
    (x : Horizontal) : |c.applied θ x a| ≤ Real.sqrt 2 * (tractionCap c a : ℝ) := by
  unfold Trajectory.applied tractionCap
  push_cast [phaseCap]
  exact physicalHeight_abs _ _ _ (fun m ph => abs_powerValue_le (c.loadCoefficient m a ph) h) x

private theorem depth_mode_cap (c : Trajectory) (j m a : Fin 3) (ph : Fin 2) (r : ℝ)
    (chart : |r| ≤ (depthCap c : ℝ)) :
    |Projection.evalQ r (sourceModal c j m a ph)| ≤
      ∑ d : Fin (c.depthDegree + 1), |((sourceModal c j m a ph).coeff d.val : ℝ)| * (depthCap c : ℝ) ^ d.val := by
  rw [sourceModal_eval]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) chart _) (abs_nonneg _)

private theorem velocityCap_bound (c : Trajectory) (a : Fin 3) {θ : ℝ} (h : θ ∈ Icc 0 1)
    (x : Horizontal) : |c.velocity θ (c.graph θ x) x a| ≤ Real.sqrt 2 * (velocityCap c a : ℝ) := by
  rw [velocity_time_sum]
  unfold velocityCap
  push_cast
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (pow_nonneg h.1 _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h.1 h.2)).trans ?_
  rw [velocityPower_modal]
  exact physicalHeight_abs c.parameters _ _
    (fun m ph => depth_mode_cap c j m a ph _ (depthCap_bound c h x)) x

theorem powerCap_bound (c : Trajectory) {θ : ℝ} (h : θ ∈ Icc 0 1) (x : Horizontal) :
    |loadPower c true θ x| ≤ (powerCap c : ℝ) := by
  simp only [loadPower, surfaceDepth, if_true, powerCap, Rat.cast_mul, Rat.cast_sum, Rat.cast_ofNat,
    Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul]
  calc
    _ ≤ (Real.sqrt 2 * (tractionCap c a : ℝ)) * (Real.sqrt 2 * (velocityCap c a : ℝ)) :=
      mul_le_mul (tractionCap_bound c a h x) (velocityCap_bound c a h x) (abs_nonneg _)
        ((abs_nonneg _).trans (tractionCap_bound c a h x))
    _ = _ := by
      rw [show Real.sqrt 2 * (tractionCap c a : ℝ) * (Real.sqrt 2 * (velocityCap c a : ℝ)) =
        Real.sqrt 2 ^ 2 * ((tractionCap c a : ℝ) * (velocityCap c a : ℝ)) by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem windMean_error (c : Trajectory) {θ : ℝ} (h : θ ∈ Icc 0 1) :
    |windMean c .exact true θ - windMean c .polynomial true θ| ≤ areaError (slopeCap c : ℝ) * (powerCap c : ℝ) := by
  let f := windDensity c .exact true θ
  let g := windDensity c .polynomial true θ
  have hf : Continuous f :=
    continuous_slice (f := windDensity c .exact true) (windDensity_continuous c .exact true) θ
  have hg : Continuous g :=
    continuous_slice (f := windDensity c .polynomial true) (windDensity_continuous c .polynomial true) θ
  let E := areaError (slopeCap c : ℝ) * (powerCap c : ℝ)
  have point (x : Horizontal) : |f x - g x| ≤ E := by
    let q := slopeSquare (heightGradient (c.graph θ) x)
    change |GraphMechanical.graphArea q * loadPower c true θ x -
      GraphMechanical.areaPolynomial q * loadPower c true θ x| ≤ E
    rw [← sub_mul, abs_mul]
    have a := GraphMechanical.area_error_of_le (GraphStress.slopeSquare_nonneg _) (slopeCap_bound c h x)
    exact mul_le_mul a (powerCap_bound c h x) (abs_nonneg _) ((abs_nonneg _).trans a)
  change |normalizedMean c.parameters f - normalizedMean c.parameters g| ≤ E
  rw [← GraphKinetic.normalizedMean_sub _ hf hg]
  apply abs_le.mpr
  constructor
  · simpa only [GraphMechanical.normalizedMean_const] using
      GraphMechanical.normalizedMean_mono c.parameters continuous_const (hf.sub hg) (fun x => (abs_le.mp (point x)).1)
  · simpa only [GraphMechanical.normalizedMean_const] using
      GraphMechanical.normalizedMean_mono c.parameters (hf.sub hg) continuous_const (fun x => (abs_le.mp (point x)).2)

theorem windWork_error (c : Trajectory) :
    |trueWindWork c - proxyWindWork c| ≤ (windError c : ℝ) := by
  have exactWind := windMean_continuous c .exact true
  have proxyWind := windMean_continuous c .polynomial true
  unfold trueWindWork proxyWindWork windWork
  rw [← mul_sub, ← intervalIntegral.integral_sub (exactWind.intervalIntegrable _ _) (proxyWind.intervalIntegrable _ _),
    abs_mul, abs_of_pos c.duration_pos]
  have normBound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun θ => windMean c .exact true θ - windMean c .polynomial true θ)
    (C := areaError (slopeCap c : ℝ) * (powerCap c : ℝ)) (fun θ ht => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs]
      exact windMean_error c (Ioc_subset_Icc_self ht))
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at normBound
  refine (mul_le_mul_of_nonneg_left normBound c.duration_pos.le).trans_eq ?_
  unfold windError areaError
  push_cast
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
