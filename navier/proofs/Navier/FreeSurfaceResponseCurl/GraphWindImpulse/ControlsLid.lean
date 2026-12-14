import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Dynamics
import Navier.FreeSurfaceResponseCurl.GraphMechanical.Geometry

/-! A retained transverse test with zero flat-lid trace detects graph impulse. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction
open Navier.FreeSurfaceResponseDetail (Sector)
open Projection Transport GraphStress
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def lidBlindIndex : BasisIndex := ((.transverse : Sector).index, 2, 0, 1)

def lidBlindHeight (p : Parameters) (a : ℝ) : Horizontal → ℝ :=
  physicalHeight p (fun m => WithLp.toLp 2 ![if m = 1 then a else 0, 0])

def lidBlindWind (p : Parameters) (b : ℝ) (x : Horizontal) (i : Fin 3) : ℝ :=
  if i = 1 then xCosine p b x else 0

def lidBlindGraphLoad (p : Parameters) (a b : ℝ) : ℝ :=
  normalizedMean p (fun x => GraphMechanical.areaPolynomial
    (slopeSquare (heightGradient (lidBlindHeight p a) x)) *
      ∑ i, lidBlindWind p b x i * indexedBasis p lidBlindIndex (lidBlindHeight p a x) x i)

def lidBlindLidLoad (p : Parameters) (b : ℝ) : ℝ :=
  normalizedMean p (fun x => ∑ i, lidBlindWind p b x i * indexedBasis p lidBlindIndex 0 x i)

private theorem height_eq (p : Parameters) (hk : p.fundamental = 1) (a : ℝ) (x : Horizontal) :
    lidBlindHeight p a x = a * Real.sqrt 2 * Real.cos (2 * x 1) := by
  simp [lidBlindHeight, physicalHeight, bandHeight, height_apply, hk, catalogue_words, angle]
  ring

private theorem slope_eq (p : Parameters) (hk : p.fundamental = 1) (a : ℝ) (x : Horizontal) :
    slopeSquare (heightGradient (lidBlindHeight p a) x) = 8 * a ^ 2 * Real.sin (2 * x 1) ^ 2 := by
  have horiz (j : Fin 2) : heightGradient (lidBlindHeight p a) x j =
      ![0, -2 * a * Real.sqrt 2 * Real.sin (2 * x 1)] j := by
    rw [heightGradient, lidBlindHeight, physicalHeight_horizontalPartial]
    fin_cases j <;> simp [physicalHeight, bandHeight, height_apply, hk, wave,
      catalogue_words, angle, phaseTurn_apply]
    ring
  simp only [slopeSquare, horiz, Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0),
    zero_add, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem xCosine_eq (p : Parameters) (hk : p.fundamental = 1) (b : ℝ) (x : Horizontal) :
    xCosine p b x = b * Real.sqrt 2 * Real.cos (x 0) := by
  simp [xCosine, physicalHeight, bandHeight, height_apply, hk, catalogue_words, angle]
  ring

private theorem indexedBasis_y (p : Parameters) (hh : p.physical.1.depth = 1)
    (hk : p.fundamental = 1) (z : ℝ) (x : Horizontal) :
    indexedBasis p lidBlindIndex z x 1 = (z + z ^ 2) * Real.sqrt 2 * Real.cos (x 0 + 2 * x 1) := by
  have hd : (↑(1 : ℚ) : ℝ) = p.physical.1.depth := by norm_num [hh]
  have hfund : (↑(1 : ℚ) : ℝ) = p.fundamental := by norm_num [hk]
  let w := basisProfile .transverse .poloidal 2 0 1
  let b := basisProfile .transverse .transverse 2 0 1
  change physicalVelocity p (realProfiles w) (realProfiles b) z x 1 = _
  rw [physicalVelocity_polynomials p 1 1 hd hfund w b]
  have coeff (n : Fin 3) (ph : Fin 2) :
      velocityPolynomials 1 1 w b n 1 ph =
        if n = 2 ∧ ph = 0 then (X : Polynomial ℚ) ^ 2 - X else 0 := by
    change Stretching.scaledVelocityEntry _ _ _ _ _ ((1 : Fin 2).castSucc) ph = _
    have sectorNe : Sector.poloidal ≠ Sector.transverse := by decide
    have eq0 : (0 : Fin 3) ≠ 2 := by decide
    have eq1 : (1 : Fin 3) ≠ 2 := by decide
    have onlyY : ∀ (v : Polynomial ℚ) (u : Fin 2 → Polynomial ℚ),
        Fin.lastCases v u (1 : Fin 3) = u 1 := by intros; rfl
    fin_cases n <;> fin_cases ph <;>
      norm_num [Stretching.scaledVelocityEntry, onlyY, Stretching.quarterTurn, w, b, basisProfile,
        Projection.Controls.shape_transverse_one, waveQ, integerWave, Matrix.cons_val_two,
        sectorNe, eq0, eq1, Fin.reduceFinMk]
  simp only [evaluateModal, coeff, Projection.evalQ, Stretching.CellPolynomial.timeValueRingHom]
  simp [physicalHeight, bandHeight, height_apply, hk, depthCoordinate, hh, eval₂_sub,
    catalogue_words, angle, Fin.sum_univ_three, Matrix.cons_val_two]
  ring

private def meanOne (f : ℝ → ℝ) : ℝ := period⁻¹ * ∫ x in (0 : ℝ)..period, f x

private def meanTwo (f : ℝ → ℝ) : ℝ := meanOne (fun x => f (2 * x))

private theorem patchMean_sep (f g : ℝ → ℝ) :
    patchMean (fun x => f (x 0) * g (2 * x 1)) = meanOne f * meanTwo g := by
  unfold patchMean meanTwo meanOne
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, intervalIntegral.integral_const_mul]
  simp_rw [mul_left_comm period⁻¹, intervalIntegral.integral_mul_const]
  ring

private theorem meanOne_cos_sq : meanOne (fun t => Real.cos t ^ 2) = 1 / 2 := by
  simp [meanOne, period, Real.sin_two_pi]
  field_simp [Real.pi_ne_zero]

private theorem meanOne_cos_sin : meanOne (fun t => Real.cos t * Real.sin t) = 0 := by
  simp [meanOne, period, mul_comm (Real.cos _) (Real.sin _), Real.sin_two_pi]

private theorem meanTwo_change (f : ℝ → ℝ) :
    meanTwo f = (period * 2)⁻¹ * ∫ t in (0 : ℝ)..period * 2, f t := by
  rw [meanTwo, meanOne, intervalIntegral.integral_comp_mul_left f (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [mul_zero, smul_eq_mul, mul_inv_rev]
  ac_rfl

private theorem meanTwo_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    meanTwo (f + g) = meanTwo f + meanTwo g := by
  simp only [meanTwo_change, Pi.add_apply]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_add]

private theorem meanTwo_scale (b : ℝ) (f : ℝ → ℝ) :
    meanTwo (b • f) = b * meanTwo f := by
  simp only [meanTwo_change, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

private def continuousMeanTwo : C(ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun f := meanTwo f
  map_add' f g := meanTwo_add f g f.continuous g.continuous
  map_smul' b f := meanTwo_scale b f

private theorem meanTwo_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    meanTwo (f - g) = meanTwo f - meanTwo g := by
  simp only [meanTwo_change, Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_sub]

private theorem sin_double_period : Real.sin (period * 2) = 0 := by
  rw [show period * 2 = 2 * (2 * Real.pi) by unfold period; ring, Real.sin_two_mul, Real.sin_two_pi]
  simp

private theorem meanTwo_sin_recurrence (n : ℕ) :
    meanTwo (fun t => Real.sin t ^ (n + 2)) =
      ((n : ℝ) + 1) / (n + 2) * meanTwo (fun t => Real.sin t ^ n) := by
  simp only [meanTwo_change]
  rw [integral_sin_pow]
  simp [sin_double_period]
  ring

private theorem meanTwo_sin_zero : meanTwo (fun t => Real.sin t ^ (0 : ℕ)) = 1 := by
  simp only [meanTwo_change, pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (mul_pos period_pos (by norm_num)).ne'

private theorem meanTwo_sin_sq_moments :
    meanTwo (fun t => Real.sin t ^ (2 : ℕ)) = 1 / 2 ∧
    meanTwo (fun t => Real.sin t ^ (4 : ℕ)) = 3 / 8 ∧
    meanTwo (fun t => Real.sin t ^ (6 : ℕ)) = 5 / 16 ∧
    meanTwo (fun t => Real.sin t ^ (8 : ℕ)) = 35 / 128 := by
  have h2 := meanTwo_sin_recurrence 0
  have h4 := meanTwo_sin_recurrence 2
  have h6 := meanTwo_sin_recurrence 4
  have h8 := meanTwo_sin_recurrence 6
  norm_num at h2 h4 h6 h8
  have h2' : meanTwo (fun t => Real.sin t ^ (2 : ℕ)) = 1 / 2 := by
    exact h2.trans (by simpa only [pow_zero, mul_one] using congrArg ((1 / 2 : ℝ) * ·) meanTwo_sin_zero)
  refine ⟨h2', ?_, ?_, ?_⟩
  all_goals linarith

private theorem meanTwo_cos_sq (n : ℕ) :
    meanTwo (fun t => Real.sin t ^ n * Real.cos t ^ 2) =
      meanTwo (fun t => Real.sin t ^ n) - meanTwo (fun t => Real.sin t ^ (n + 2)) := by
  have split : (fun t => Real.sin t ^ n * Real.cos t ^ 2) =
      (fun t => Real.sin t ^ n) - (fun t => Real.sin t ^ (n + 2)) := by
    funext t
    simp [Real.cos_sq', pow_add, mul_sub]
  rw [split, meanTwo_sub _ _ (by fun_prop) (by fun_prop)]

private theorem meanTwo_cos_cube (n : ℕ) :
    meanTwo (fun t => Real.sin t ^ n * Real.cos t ^ 3) = 0 := by
  rw [meanTwo_change, show (3 : ℕ) = 2 * 1 + 1 by decide, integral_sin_pow_mul_cos_pow_odd]
  simp [sin_double_period]

private def weightedShape (a : ℝ) (s : ℝ) : ℝ :=
  GraphMechanical.areaPolynomial (8 * a ^ 2 * Real.sin s ^ 2) *
    (a * Real.sqrt 2 * Real.cos s + (a * Real.sqrt 2 * Real.cos s) ^ 2)

private theorem meanTwo_geometry (a : ℝ) :
    meanTwo (fun t => weightedShape a t * Real.cos t) =
      a * Real.sqrt 2 / 2 * (1 + a ^ 2 - a ^ 4 + 5 * a ^ 6 / 2) := by
  let f (n : ℕ) : C(ℝ, ℝ) := ⟨fun t => Real.sin t ^ n * Real.cos t ^ 2, by fun_prop⟩
  let g (n : ℕ) : C(ℝ, ℝ) := ⟨fun t => Real.sin t ^ n * Real.cos t ^ 3, by fun_prop⟩
  let parts : C(ℝ, ℝ) :=
      (a * Real.sqrt 2 * 1) • f 0 + (a * Real.sqrt 2 * (4 * a ^ 2)) • f 2 +
        (a * Real.sqrt 2 * (-8 * a ^ 4)) • f 4 + (a * Real.sqrt 2 * (32 * a ^ 6)) • f 6 +
        ((a * Real.sqrt 2) ^ 2 * 1) • g 0 + ((a * Real.sqrt 2) ^ 2 * (4 * a ^ 2)) • g 2 +
        ((a * Real.sqrt 2) ^ 2 * (-8 * a ^ 4)) • g 4 + ((a * Real.sqrt 2) ^ 2 * (32 * a ^ 6)) • g 6
  have pointwise : (fun t => weightedShape a t * Real.cos t) = (parts : ℝ → ℝ) := by
    funext t
    simp [weightedShape, GraphMechanical.areaPolynomial, smul_eq_mul, parts, f, g]
    ring
  rw [pointwise]
  change continuousMeanTwo parts = _
  simp only [parts, map_add, LinearMap.map_smul, smul_eq_mul]
  simp only [continuousMeanTwo, LinearMap.coe_mk, AddHom.coe_mk, f, g,
    ContinuousMap.coe_mk, meanTwo_cos_sq, meanTwo_cos_cube, mul_zero, add_zero]
  obtain ⟨h2, h4, h6, h8⟩ := meanTwo_sin_sq_moments
  rw [meanTwo_sin_zero, h2, h4, h6, h8]
  ring

private theorem graphLoad_eq_separate (p : Parameters) (hh : p.physical.1.depth = 1)
    (hk : p.fundamental = 1) (a b : ℝ) :
    lidBlindGraphLoad p a b = b * meanTwo (fun t => weightedShape a t * Real.cos t) := by
  let f : Horizontal → ℝ := fun x => Real.cos (x 0) ^ 2 *
    (weightedShape a (2 * x 1) * Real.cos (2 * x 1))
  let g : Horizontal → ℝ := fun x => Real.cos (x 0) * Real.sin (x 0) *
    (weightedShape a (2 * x 1) * Real.sin (2 * x 1))
  have fc : Continuous f := by unfold f weightedShape GraphMechanical.areaPolynomial; fun_prop
  have gc : Continuous g := by unfold g weightedShape GraphMechanical.areaPolynomial; fun_prop
  have spatial : (fun x => GraphMechanical.areaPolynomial
    (slopeSquare (heightGradient (lidBlindHeight p a) x)) *
      ∑ i, lidBlindWind p b x i * indexedBasis p lidBlindIndex (lidBlindHeight p a x) x i) =
        (2 * b) • f + (-2 * b) • g := by
    funext x
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs]
    have h4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs]; norm_num
    simp [slope_eq p hk, lidBlindWind, indexedBasis_y p hh hk,
      height_eq p hk, xCosine_eq p hk, Real.cos_add, f, g, weightedShape]
    ring_nf
    simp only [hs, h3, h4]
    ring
  rw [lidBlindGraphLoad, spatial]
  simp only [normalizedMean, hk, inv_one, one_smul]
  change patchMean ((2 * b) • f + (-2 * b) • g) = _
  rw [patchMean_add (show Continuous ((2 * b) • f) from fc.const_mul (2 * b))
    (show Continuous ((-2 * b) • g) from gc.const_mul (-2 * b)), patchMean_smul, patchMean_smul]
  have fm : patchMean f =
      meanOne (fun t => Real.cos t ^ 2) * meanTwo (fun t => weightedShape a t * Real.cos t) :=
    patchMean_sep (fun t => Real.cos t ^ 2) (fun t => weightedShape a t * Real.cos t)
  have gm : patchMean g =
      meanOne (fun t => Real.cos t * Real.sin t) * meanTwo (fun t => weightedShape a t * Real.sin t) :=
    patchMean_sep (fun t => Real.cos t * Real.sin t) (fun t => weightedShape a t * Real.sin t)
  rw [fm, gm, meanOne_cos_sq, meanOne_cos_sin]
  ring

/-- Unit-duration graph load on the second transverse shape. Its flat trace
vanishes, whereas the triplet of waves generates a finite constant part. -/
theorem lid_invisible_transverse_test (p : Parameters) (hh : p.physical.1.depth = 1)
    (hk : p.fundamental = 1) (a b : ℝ) :
    activeIndex (fun _ => 2) lidBlindIndex ∧ lidBlindLidLoad p b = 0 ∧
      lidBlindGraphLoad p a b =
        a * b / Real.sqrt 2 * (1 + a ^ 2 - a ^ 4 + 5 * a ^ 6 / 2) := by
  refine ⟨by change 1 < 2; decide, ?_, ?_⟩
  · simp [lidBlindLidLoad, lidBlindWind,
      indexedBasis_y p hh hk, normalizedMean, patchMean_const]
  · rw [graphLoad_eq_separate p hh hk, meanTwo_geometry]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      rw [← one_div, div_eq_div_iff (by norm_num) (Real.sqrt_pos.2 (by norm_num)).ne', ← pow_two, hs]
      norm_num
    rw [div_eq_mul_inv (a * b) (Real.sqrt 2), ← h]
    ring

theorem wet_lid_invisible_transverse_counterexample (p : Parameters) (hh : p.physical.1.depth = 1)
    (hk : p.fundamental = 1) :
    (∀ x, -p.physical.1.depth < lidBlindHeight p (1 / 8) x) ∧
      lidBlindLidLoad p 1 = 0 ∧ 0 < lidBlindGraphLoad p (1 / 8) 1 := by
  have exactLoad := lid_invisible_transverse_test p hh hk (1 / 8) 1
  refine ⟨?_, exactLoad.2.1, ?_⟩
  · intro x
    have root : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    rw [hh, height_eq p hk]
    have lo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * x 1))
      (show 0 ≤ (1 / 8 : ℝ) * Real.sqrt 2 by positivity)
    linarith
  · rw [exactLoad.2.2]
    norm_num

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls
