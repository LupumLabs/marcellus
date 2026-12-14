import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Projection
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Enclosure
import Navier.FreeSurfaceResponseCurl.GraphKinetic.ReportWords

/-! A single exact rational clearance test covers the entire dense cell. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Continuation (inverseRootTwo)
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical)
open GraphKinetic (signedWords signedWords_encloses)
open Set
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

def limbCap (a : HeightPowers) : ℚ := ∑ m, ∑ ph, phaseCap a m ph

private theorem limbCap_nonneg (a : HeightPowers) : 0 ≤ limbCap a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem power_abs_le (a : Fin 3 → ℚ) {θ : ℝ} (h : θ ∈ Icc 0 1) :
    |Trajectory.powerValue θ a| ≤ ∑ j, |(a j : ℝ)| := by
  unfold Trajectory.powerValue
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (pow_nonneg h.1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h.1 h.2)

private theorem limbField_bound (p : Parameters) (a : HeightPowers) {θ : ℝ} (h : θ ∈ Icc 0 1)
    (x : Horizontal) : |limbField p θ a x| ≤ Real.sqrt 2 * (limbCap a : ℝ) := by
  simp only [limbField, physicalHeight, bandHeight, limbCap, phaseCap, Rat.cast_sum,
    Rat.cast_abs, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m _
  simp only [height_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ))]
  simp only [← Finset.mul_sum, Fin.sum_univ_two]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (power_abs_le _ h))
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (power_abs_le _ h))

def Path.rationalCap (path : Path) : ℚ := limbCap path.rationalHeight

def Path.inverseRootTwoCap (path : Path) : ℚ := limbCap path.inverseRootTwoHeight

/-- The inverse-root-two height limb cancels the Fourier phase prefactor. -/
theorem Path.height_bound (path : Path) {θ : ℝ} (h : θ ∈ Icc 0 1) (x : Horizontal) :
    |path.graph θ x| ≤ Real.sqrt 2 * (path.rationalCap : ℝ) + (path.inverseRootTwoCap : ℝ) := by
  rw [path.graph_eq_phaseField, phaseField_eq_limbFields]
  have nonnegative : 0 ≤ inverseRootTwo := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  have rad (z : ℝ) : inverseRootTwo * (Real.sqrt 2 * z) = z := by
    rw [inverseRootTwo, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne', one_mul]
  calc
    _ ≤ |limbField path.trajectory.parameters θ path.rationalHeight x| +
        inverseRootTwo * |limbField path.trajectory.parameters θ path.inverseRootTwoHeight x| := by
      simpa only [abs_mul, abs_of_nonneg nonnegative] using abs_add_le
        (limbField path.trajectory.parameters θ path.rationalHeight x)
        (inverseRootTwo * limbField path.trajectory.parameters θ path.inverseRootTwoHeight x)
    _ ≤ Real.sqrt 2 * (path.rationalCap : ℝ) + inverseRootTwo * (Real.sqrt 2 * (path.inverseRootTwoCap : ℝ)) :=
      add_le_add (limbField_bound _ _ h x) (mul_le_mul_of_nonneg_left (limbField_bound _ _ h x) nonnegative)
    _ = _ := by rw [rad]

def clearanceChecked (depth a b : ℚ) : Prop := b < depth ∧ 2 * a ^ 2 < (depth - b) ^ 2

def Path.ClearanceChecked (path : Path) : Prop :=
  clearanceChecked path.trajectory.parametersQ.depth path.rationalCap path.inverseRootTwoCap

def Path.depthLowerBound (path : Path) : Radical :=
  ⟨path.trajectory.parametersQ.depth - path.inverseRootTwoCap, -path.rationalCap⟩

theorem Path.depthLowerBound_denotes (path : Path) : realRadical path.depthLowerBound =
    path.trajectory.parameters.physical.1.depth - (path.inverseRootTwoCap : ℝ) -
      Real.sqrt 2 * (path.rationalCap : ℝ) := by
  simp only [Path.depthLowerBound, GraphFlux.ExactSpectrum.realRadical_apply, Rat.cast_sub, Rat.cast_neg]
  change (path.trajectory.parametersQ.depth : ℝ) - _ + -_ * _ = (path.trajectory.parametersQ.depth : ℝ) - _ - _
  ring

theorem Path.clearance_pos_iff (path : Path) : 0 < realRadical path.depthLowerBound ↔ path.ClearanceChecked := by
  let a : ℝ := path.rationalCap
  let b : ℝ := path.inverseRootTwoCap
  let depth : ℝ := path.trajectory.parametersQ.depth
  have ha : 0 ≤ a := by
    change (0 : ℝ) ≤ (limbCap path.rationalHeight : ℝ)
    exact_mod_cast limbCap_nonneg path.rationalHeight
  have ha' : 0 ≤ Real.sqrt 2 * a := mul_nonneg (Real.sqrt_nonneg _) ha
  have square : (Real.sqrt 2 * a)^2 = 2 * a^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [path.depthLowerBound_denotes]
  change 0 < depth - b - Real.sqrt 2 * a ↔
    path.inverseRootTwoCap < path.trajectory.parametersQ.depth ∧
      2 * path.rationalCap ^ 2 < (path.trajectory.parametersQ.depth - path.inverseRootTwoCap) ^ 2
  constructor
  · intro h
    have h' : Real.sqrt 2 * a < depth - b := by linarith
    have hb : b < depth := by linarith
    have hsq : 2 * a^2 < (depth - b)^2 := by
      rw [← square]
      exact pow_lt_pow_left₀ h' ha' (by decide)
    dsimp only [a, b, depth] at hb hsq
    exact ⟨by exact_mod_cast hb, by exact_mod_cast hsq⟩
  · rintro ⟨hb, hsq⟩
    have hb' : b < depth := by
      dsimp only [b, depth]
      exact_mod_cast hb
    have hsq' : 2 * a^2 < (depth - b)^2 := by
      dsimp only [a, b, depth]
      exact_mod_cast hsq
    have h' : Real.sqrt 2 * a < depth - b := (sq_lt_sq₀ ha' (by linarith)).1 (square.trans_lt hsq')
    linarith

theorem Path.depthLowerBound_le (path : Path) {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) (x : Horizontal) :
    realRadical path.depthLowerBound ≤ path.trajectory.parameters.physical.1.depth + path.graph θ x := by
  rw [path.depthLowerBound_denotes]
  linarith only [(abs_le.mp (path.height_bound h x)).1]

def Path.Wet (path : Path) : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x, 0 < path.trajectory.parameters.physical.1.depth + path.graph θ x

theorem Path.wet_of_clearanceChecked (path : Path) (checked : path.ClearanceChecked) : path.Wet :=
  fun _ h x => (path.clearance_pos_iff.mpr checked).trans_le (path.depthLowerBound_le h x)

theorem Path.wet_physicalSeconds (path : Path) (wet : path.Wet) {t : ℝ}
    (h : t ∈ Icc (startSeconds path.trajectory)
      (startSeconds path.trajectory + wordValue path.trajectory.receipt.duration.bits.val)) (x : Horizontal) :
    0 < path.trajectory.parameters.physical.1.depth +
      path.graph ((t - startSeconds path.trajectory) / path.trajectory.duration) x := by
  apply wet _ _ x
  refine ⟨div_nonneg (sub_nonneg.mpr h.1) path.trajectory.duration_pos.le,
    (div_le_one path.trajectory.duration_pos).2 ?_⟩
  rw [path.trajectory.duration_word]
  linarith only [h.2]

theorem Path.lowerWord_le_depth (path : Path) {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) 1) (x : Horizontal) :
    (((signedWords path.depthLowerBound).lower : ℤ) : ℝ) / 2 ^ 96 ≤
      path.trajectory.parameters.physical.1.depth + path.graph θ x :=
  (signedWords_encloses path.depthLowerBound).1.trans (path.depthLowerBound_le h x)

/-- The original first-cell check is exactly the zero second-limb case. -/
theorem receipt_clearanceChecked_iff (c : Trajectory) : clearanceChecked c.parametersQ.depth (heightCap c) 0 ↔
    2 * heightCap c ^ 2 < c.parametersQ.depth ^ 2 := by
  have realPositive : (0 : ℝ) < (c.parametersQ.depth : ℝ) := c.parameters.physical.2.depth
  have positive : 0 < c.parametersQ.depth := by exact_mod_cast realPositive
  simp [clearanceChecked, positive]

theorem Path.stored_clearanceChecked_iff (c : Trajectory) : (Path.stored c).ClearanceChecked ↔
    2 * heightCap c ^ 2 < c.parametersQ.depth ^ 2 := by
  have rational : (Path.stored c).rationalCap = heightCap c := by
    simp only [Path.rationalCap, limbCap, heightCap, heightPhaseCap, phaseCap, Path.rationalHeight,
      Path.stored_heightCoefficient]
  have radical : (Path.stored c).inverseRootTwoCap = 0 := by
    simp [Path.inverseRootTwoCap, limbCap, phaseCap, Path.inverseRootTwoHeight,
      Path.stored_inverseRootTwoHeightCoefficient]
  rw [Path.ClearanceChecked, rational, radical]
  exact receipt_clearanceChecked_iff c

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
