import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.ControlsStationary
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Rows

/-! A stationary wet graph with zero wind power can have a nonzero area
error against an active velocity basis function. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceModeTraction (phaseTurn_apply)
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseDetail (Sector)
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Continuation
open GraphWindImpulse.Controls (unitParameters)
open Projection (BasisIndex indexedBasis)
open GraphStress (heightGradient slopeSquare)
open GraphMechanical (SurfaceModel graphArea areaPolynomial)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

abbrev p : Parameters := unitParameters.parameters

def stationaryGraph (a : ℚ) : Horizontal → ℝ :=
  physicalHeight p (fun m => realPhase ((stationaryState a).height m))

def stationaryApplied (a : ℚ) (x : Horizontal) (i : Fin 3) : ℝ :=
  physicalHeight p (fun m =>
    (Fin.lastCases (stationaryTraction a m).realLoad.normal (stationaryTraction a m).realLoad.shear i)) x

def stationaryIndex : BasisIndex := ((.poloidal : Sector).index, 0, 0, 0)

def stationaryRowError (method : Method) (a : ℚ) : ℝ :=
  ∫ _ in (0 : ℝ)..((stationaryCell method a).duration : ℝ),
    normalizedMean p
      (graphRowDensity p .exact (stationaryGraph a) (stationaryApplied a) stationaryIndex -
        graphRowDensity p .polynomial (stationaryGraph a) (stationaryApplied a) stationaryIndex)

private def cosine (u : ℝ) : ℝ := Real.sqrt 2 * Real.cos u

theorem stationaryGraph_eq (a : ℚ) (x : Horizontal) :
    stationaryGraph a x = (a : ℝ) * (Real.sqrt 2 * Real.cos (x 0)) := by
  simp [stationaryGraph, stationaryState, realPhase, physicalHeight, bandHeight, height_apply,
    p, unitParameters, RationalParameters.parameters, catalogue_words, angle, Fin.sum_univ_three]
  ring

private theorem slope_eq (a : ℚ) (x : Horizontal) :
    slopeSquare (heightGradient (stationaryGraph a) x) =
      2 * (a : ℝ) ^ 2 * Real.sin (x 0) ^ 2 := by
  have gradient (j : Fin 2) : heightGradient (stationaryGraph a) x j =
      ![-(a : ℝ) * Real.sqrt 2 * Real.sin (x 0), 0] j := by
    rw [heightGradient, stationaryGraph, physicalHeight_horizontalPartial]
    fin_cases j <;> simp [stationaryState, realPhase, physicalHeight, bandHeight, height_apply,
      unitParameters, RationalParameters.parameters, wave, catalogue_words, angle, phaseTurn_apply,
      Fin.sum_univ_three]
    ring
  simp only [slopeSquare, gradient, Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0),
    add_zero, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem stationaryApplied_eq (a : ℚ) (x : Horizontal) (i : Fin 3) :
    stationaryApplied a x i = if i = 2 then 2 * stationaryGraph a x else 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [if_pos (show Fin.last 2 = (2 : Fin 3) from rfl), stationaryGraph_eq]
    unfold stationaryApplied
    simp_rw [Fin.lastCases_last]
    norm_num [stationaryTraction, stationaryState, TractionQ.realLoad, realPhase,
      physicalHeight, bandHeight, height_apply, unitParameters, RationalParameters.parameters,
      RationalParameters.restoring, RationalParameters.lambda, catalogue_words, angle, Fin.sum_univ_three,
      show (2 : Fin 3) ≠ 0 by decide]
    ring
  · have different : j.castSucc ≠ (2 : Fin 3) := by
      intro eq
      have h := congrArg Fin.val eq
      exact (Nat.not_lt_of_ge (show 2 ≤ j.val from h.symm.le)) j.isLt
    simp [different, stationaryApplied, stationaryTraction, TractionQ.realLoad, realPhase,
      physicalHeight, bandHeight, height_apply]

private theorem basis_vertical (z : ℝ) (x : Horizontal) :
    indexedBasis p stationaryIndex z x 2 = (1 + z) ^ 2 * cosine (x 0) := by
  let w := Projection.basisProfile .poloidal .poloidal 0 0 0
  let b := Projection.basisProfile .poloidal .transverse 0 0 0
  change physicalVelocity p (Projection.realProfiles w) (Projection.realProfiles b) z x (Fin.last 2) = _
  rw [Projection.physicalVelocity_polynomials p (1 : ℚ) (1 : ℚ) (by norm_num [unitParameters,
    RationalParameters.parameters]) (by norm_num [unitParameters, RationalParameters.parameters]) w b]
  have polynomial (m : Fin 3) (ph : Fin 2) :
      Projection.velocityPolynomials 1 1 w b m (Fin.last 2) ph =
        if m = 0 ∧ ph = 0 then (X : Polynomial ℚ) ^ 2 else 0 := by
    simp only [Projection.velocityPolynomials, Stretching.scaledVelocityEntry, Fin.lastCases_last]
    simp [w, Projection.basisProfile,
      Projection.Controls.shape_poloidal_zero]
  simp only [Projection.evaluateModal, polynomial]
  simp [physicalHeight, bandHeight, height_apply, unitParameters, RationalParameters.parameters,
    catalogue_words, angle, depthCoordinate, Projection.evalQ, Stretching.CellPolynomial.timeValueRingHom,
    cosine, Fin.sum_univ_three]
  ring

private theorem area_strict {q : ℝ} (hq : 0 < q) : graphArea q < areaPolynomial q := by
  have hs := GraphMechanical.graphArea_sq hq.le
  have hw : 0 < graphArea q - 1 := by
    apply sub_pos.mpr
    have lower := GraphMechanical.one_le_graphArea hq.le
    exact lt_of_le_of_ne lower (by intro eq; rw [← eq, one_pow] at hs; linarith)
  let w := graphArea q - 1
  have J : graphArea q = 1 + w := by dsimp only [w]; ring
  have qeq : q = w * (w + 2) := by rw [J] at hs; nlinarith
  have factor : areaPolynomial q - graphArea q = w ^ 4 * (w ^ 2 + 6 * w + 10) / 16 := by
    rw [areaPolynomial, J, qeq]
    ring
  have wp : 0 < w := hw
  exact sub_pos.mp (factor ▸ (by positivity : 0 < w ^ 4 * (w ^ 2 + 6 * w + 10) / 16))

private def gap (a : ℚ) (u : ℝ) : ℝ :=
  let q := 2 * (a : ℝ) ^ 2 * Real.sin u ^ 2
  let r := 1 + (a : ℝ) * cosine u
  (areaPolynomial q - graphArea q) * (2 * (a : ℝ) * r ^ 2 * (cosine u) ^ 2)

private theorem gap_continuous (a : ℚ) : Continuous (gap a) := by
  unfold gap graphArea areaPolynomial cosine
  fun_prop

private theorem gap_nonneg (a : ℚ) (ha : 0 ≤ a) (u : ℝ) : 0 ≤ gap a u := by
  have h : (0 : ℝ) ≤ a := by exact_mod_cast ha
  unfold gap
  apply mul_nonneg (GraphMechanical.areaPolynomial_error (by positivity)).1
  positivity

private theorem stationaryDensity_difference (a : ℚ) :
    graphRowDensity p .exact (stationaryGraph a) (stationaryApplied a) stationaryIndex -
      graphRowDensity p .polynomial (stationaryGraph a) (stationaryApplied a) stationaryIndex =
        fun x => -gap a (x 0) := by
  funext x
  simp [graphRowDensity, SurfaceModel.area, slope_eq, stationaryApplied_eq,
    basis_vertical, stationaryGraph_eq, gap, cosine]
  ring

/-- The nonflat control is wet independently of the horizontal position. -/
theorem stationary_wet (x : Horizontal) : -p.physical.1.depth < stationaryGraph (1 / 8) x := by
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h := Real.abs_cos_le_one (x 0)
  have hg : |stationaryGraph (1 / 8) x| ≤ (1 / 4 : ℝ) := by
    calc
      _ = (1 / 8 : ℝ) * (Real.sqrt 2 * |Real.cos (x 0)|) := by
        rw [stationaryGraph_eq, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        norm_num
      _ ≤ (1 / 8 : ℝ) * (2 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hs h (abs_nonneg _) (by norm_num)) (by norm_num)
      _ = _ := by norm_num
  simpa [unitParameters, RationalParameters.parameters] using
    (show (-1 : ℝ) < stationaryGraph (1 / 8) x from (by linarith [(abs_le.mp hg).1]))

private theorem gap_at_pi_div_four : 0 < gap (1 / 8) (Real.pi / 4) := by
  unfold gap cosine
  have root : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact mul_pos (sub_pos.mpr (area_strict (by positivity))) (by positivity)

private theorem mean_gap_neg : normalizedMean p (fun x => -gap (1 / 8) (x 0)) < 0 := by
  have positive : 0 < ∫ u in (0 : ℝ)..period, gap (1 / 8) u := by
    refine intervalIntegral.integral_pos period_pos (gap_continuous _).continuousOn
      (fun u _ => gap_nonneg _ (by norm_num) u) ⟨Real.pi / 4, ⟨by positivity, ?_⟩, gap_at_pi_div_four⟩
    unfold period
    linarith [Real.pi_pos]
  have hk : p.fundamental = 1 := by norm_num [unitParameters, RationalParameters.parameters]
  rw [normalizedMean, hk]
  simp only [inv_one, one_smul, patchMean, Matrix.cons_val_zero, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ period_pos.ne', one_mul,
    intervalIntegral.integral_neg, mul_neg]
  exact neg_neg_of_pos (mul_pos (inv_pos.mpr period_pos) positive)

/-- The first active poloidal cosine detects a strictly negative true-minus-cubic
impulse under the normal traction that balances the static reference graph. -/
theorem stationary_rowError_neg (method : Method) : stationaryRowError method (1 / 8) < 0 := by
  have dt : (0 : ℝ) < (stationaryCell method (1 / 8)).duration := by
    cases method <;> norm_num [stationaryCell, GraphWindImpulse.Controls.flatCell]
  rw [stationaryRowError, intervalIntegral.integral_const, stationaryDensity_difference, sub_zero, smul_eq_mul]
  exact mul_neg_of_pos_of_neg dt mean_gap_neg

/-- Every original row agrees when the source height polynomial is flat,
even under nonzero traction and velocity. -/
theorem flat_rowError_zero (c : Trajectory)
    (flat : ∀ θ ∈ Set.Icc (0 : ℝ) 1, c.graph θ = 0) (k : BasisIndex) : rowError c k = 0 := by
  rw [rowError_eq_integral]
  have zeroIntegral : (∫ θ in (0 : ℝ)..1, normalizedMean c.parameters
      (graphRowDensity c.parameters .exact (c.graph θ) (c.applied θ) k -
        graphRowDensity c.parameters .polynomial (c.graph θ) (c.applied θ) k)) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro θ h
    rw [Set.uIcc_of_le zero_le_one] at h
    dsimp only
    rw [flat θ h]
    have equal : graphRowDensity c.parameters .exact 0 (c.applied θ) k =
        graphRowDensity c.parameters .polynomial 0 (c.applied θ) k := by
      funext x
      simp [graphRowDensity, heightGradient, horizontalPartial, slopeSquare, SurfaceModel.area,
        graphArea, areaPolynomial]
    rw [equal, sub_self]
    exact GraphMechanical.normalizedMean_const c.parameters 0
  simp [zeroIntegral]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.Controls
