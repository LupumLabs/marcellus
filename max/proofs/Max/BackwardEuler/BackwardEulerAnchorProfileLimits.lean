import Max.BackwardEuler.BackwardEulerAnchorSoundness
import Max.BackwardEuler.BackwardEulerMomentRadius
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The support limit of the native Euler anchor profile -/

namespace Max.BackwardEulerAnchorProfileLimits

open Aeneas Aeneas.Std Result Set
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerAnchorCapture
open Max.BackwardEulerAnchorChecks
open Max.BackwardEulerAnchorSoundness
open Max.BackwardEulerMomentAnchors (powerMatrix)
open Max.BackwardEulerWindowArithmetic
open Max.LossRelative (taylorLower eulerPowerMoment eulerPowerMomentHull eulerPowerMomentVector)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)

set_option autoImplicit false
noncomputable section

private theorem taylorLower_order_mono {s : ℝ} (hs : 0 ≤ s) {k n : ℕ} (hk : k ≤ n) :
    taylorLower k s ≤ taylorLower n s := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
  intro i _ _
  positivity

private theorem one_le_taylorLower {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    1 ≤ taylorLower n s := by
  have h := taylorLower_order_mono hs (Nat.zero_le n)
  simpa [taylorLower] using h

/-- An invertible true anchor matrix needs at least as many physical nodes as columns. -/
theorem full_support_width {gamma span : Fraction} {cert : anchors.AnchorCertificate}
    (law : AnchorLaw gamma span cert) : width cert ≤ nodeCount cert := by
  let P := powerMatrix law.support.table (degree cert)
  let B := (decoded cert).mix
  have unit : IsUnit (P * B) :=
    (Matrix.isUnit_iff_isUnit_det (P * B)).mpr (isUnit_iff_ne_zero.mpr law.exactLaw.nonsingular)
  have rank : (P * B).rank = width cert := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit _ unit
  exact rank ▸ (Matrix.rank_mul_le_left P B).trans (Matrix.rank_le_width P)

/-- At the submitted normalized spacing, the capped Taylor cutoff must be
strictly loose in each tested moment. This applies to mixed and pure anchors. -/
theorem capped_taylor_necessary {gamma span : Fraction} {cert : anchors.AnchorCertificate}
    (gammaValid : fractionValid gamma) (spanValid : fractionValid span)
    (shapeRun : anchors.check_anchor_shape cert = ok (.Ok ()))
    (run : anchors.check_anchors gamma span cert = ok (.Ok ())) (i : Fin (degreeCount cert)) :
    1 + (fractionValue gamma : ℝ) * degree cert i <
      taylorLower MAX_TAYLOR_ORDER.val (fractionValue span) ^ degree cert i := by
  classical
  have law := check_anchors_spec gammaValid spanValid shapeRun run
  have support := (anchor_stages_of_check run).support
  let L := taylorLower MAX_TAYLOR_ORDER.val (fractionValue span)
  let d := degree cert i
  let x (j : Fin (nodeCount cert)) : ℝ := law.support.table.node j
  let w (j : Fin (nodeCount cert)) : ℝ := (decoded cert).mass law.support.table (degree cert)
    (target gamma cert) j
  have spanNonneg : 0 ≤ (fractionValue span : ℝ) := by exact_mod_cast fractionValue_nonneg span
  have Lpos : 0 < L := zero_lt_one.trans_le (one_le_taylorLower spanNonneg _)
  have dPos : 0 < d := by
    simpa only [d, degree, degreeAt, List.getElem?_eq_getElem i.isLt, Option.getD_some] using
      law.shape.positive_degrees i
  have xPos (j) : 0 < x j := by dsimp [x, AnchorSupport.table]; exact_mod_cast law.support.positive j
  have wPos (j) : 0 < w j := by dsimp [w]; exact_mod_cast law.exactLaw.mass_pos j
  have nodeCutoff (j) : 1 ≤ x j * L :=
    (check_support_taylor spanValid support j).trans
      (mul_le_mul_of_nonneg_left
        (taylorLower_order_mono spanNonneg ((UScalar.le_equiv _ _).mp law.shape.taylor_bound)) (xPos j).le)
  have nodes : 2 ≤ nodeCount cert := by
    have rank := full_support_width law
    change cert.degrees.val.length + 1 ≤ nodeCount cert at rank
    have positive := law.shape.moments_pos
    omega
  let j₀ : Fin (nodeCount cert) := ⟨0, by omega⟩
  let j₁ : Fin (nodeCount cert) := ⟨1, by omega⟩
  have later : x j₀ < x j₁ := by
    dsimp [x, AnchorSupport.table]
    exact_mod_cast law.support.ordered (show j₀ < j₁ by change (0 : ℕ) < 1; decide)
  have strictCutoff : 1 < x j₁ * L := (nodeCutoff j₀).trans_lt (mul_lt_mul_of_pos_right later Lpos)
  have row (j) : w j ≤ w j * (x j * L) ^ d := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left
      (one_le_pow₀ (nodeCutoff j) : 1 ≤ (x j * L) ^ d) (wPos j).le)
  have strictRow : w j₁ < w j₁ * (x j₁ * L) ^ d := by
    simpa only [one_pow, mul_one] using mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ strictCutoff zero_le_one dPos.ne') (wPos j₁)
  have sum := Finset.sum_lt_sum (fun j _ => row j) ⟨j₁, Finset.mem_univ _, strictRow⟩
  have mass : ∑ j, w j = 1 := by
    dsimp [w]
    exact_mod_cast law.exactLaw.normalized
  have moment : (∑ j, w j * (x j) ^ d) = (target gamma cert i : ℝ) := by
    dsimp [w, x, d]
    exact_mod_cast law.exactLaw.moments i
  simp only [mul_pow, ← mul_assoc, ← Finset.sum_mul, mass, moment] at sum
  have rhs : (target gamma cert i : ℝ) = 1 / (1 + (fractionValue gamma : ℝ) * d) := by
    simp [target, d, one_div]
  rw [rhs, div_mul_eq_mul_div, one_mul] at sum
  have positive : 0 < 1 + (fractionValue gamma : ℝ) * d := by
    have nonneg : 0 ≤ (fractionValue gamma : ℝ) := by exact_mod_cast fractionValue_nonneg gamma
    positivity
  simpa only [one_mul] using (lt_div_iff₀ positive).mp sum

private def hardGamma : Fraction := ⟨8885000#u128, 1#u128⟩
private def hardSpan : Fraction := ⟨16#u128, 1#u128⟩

/-- The squared route's quarter-square tolerance must fit a positive u128
fraction, so its fitted radius is strictly greater than 2⁻⁶³. -/
theorem radius_floor_of_squared_acceptance {gamma : Fraction} {cert : anchors.AnchorCertificate}
    (radiusPos : 0 < ratioValue cert.radius) (checked : SquaredAnchorChecks gamma cert) :
    (1 / 2 ^ 63 : ℝ) < (ratioValue cert.radius : ℝ) := by
  obtain ⟨squared, squaredValid, squaredValue, _, displaced⟩ := checked
  unfold anchors.check_displacements at displaced
  obtain ⟨four, fourRun, displaced⟩ := bind_ok_iff.mp displaced
  obtain ⟨_ | tol, quarterRun, displaced⟩ := bind_ok_iff.mp displaced
  · cases displaced
  obtain ⟨fourValid, fourValue⟩ := whole_spec fourRun
  obtain ⟨tolValid, tolValue⟩ := div_spec squaredValid fourValid quarterRun
  have quarter : fractionValue tol = ratioValue cert.radius ^ 2 / 4 := by
    rw [tolValue, squaredValue, fourValue]
    rfl
  have tolPos : 0 < fractionValue tol := by rw [quarter]; positivity
  have numerator : (1 : ℝ) ≤ tol.numerator.val := by
    have pos : 0 < tol.numerator.val := by
      by_contra! h
      simp [fractionValue, Nat.eq_zero_of_le_zero h] at tolPos
    exact_mod_cast pos
  have denominator : (tol.denominator.val : ℝ) < 2 ^ 128 := by
    exact_mod_cast (show tol.denominator.val < 2 ^ 128 from by scalar_tac)
  have tolReal : (fractionValue tol : ℝ) = (ratioValue cert.radius : ℝ) ^ 2 / 4 := by exact_mod_cast quarter
  have asQuotient : (fractionValue tol : ℝ) = tol.numerator.val / tol.denominator.val := by
    simp [fractionValue]
  have lower : (1 / 2 ^ 128 : ℝ) < (fractionValue tol : ℝ) := by
    rw [asQuotient]
    refine (one_div_lt_one_div_of_lt ?_ denominator).trans_le ?_
    · exact_mod_cast tolValid
    · gcongr
  have rNonneg : 0 ≤ (ratioValue cert.radius : ℝ) := by exact_mod_cast radiusPos.le
  apply (sq_lt_sq₀ (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 63) rNonneg).mp
  rw [tolReal] at lower
  norm_num at lower ⊢
  linarith only [lower]

set_option maxRecDepth 2048 in
private theorem hardTaylor :
    taylorLower 32 (16 : ℝ) < 8885001 ∧ 8885400 < taylorLower 33 (16 : ℝ) := by
  constructor <;> norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]

/-- The fixed normalized degree-one profile can fail even when the exact
support promise holds at a strictly better rational cutoff. -/
theorem taylor_cap_strict_slack_control :
    Real.exp (-(16 : ℝ)) < 1 / 8885400 ∧
      eulerPowerMomentVector 8885000 (fun _ : Fin 1 => 1) ∈
        eulerPowerMomentHull (1 / 8885400) (fun _ : Fin 1 => 1) := by
  have expBound : (8885400 : ℝ) < Real.exp 16 :=
    hardTaylor.2.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 34)
  constructor
  · rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) expBound
  · apply subset_convexHull ℝ
    refine ⟨(1 / 8885001 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i
    norm_num [eulerPowerMomentVector, eulerPowerMoment]

/-- At the control scales, the allowed support forces the degree-one moment
above its target for every normalized law. -/
theorem no_anchor_of_taylor_cap_control {cert : anchors.AnchorCertificate}
    (covered : ∃ i : Fin (degreeCount cert), degree cert i = 1)
    (shape : anchors.check_anchor_shape cert = ok (.Ok ())) :
    anchors.check_anchors hardGamma hardSpan cert ≠ ok (.Ok ()) := by
  intro accepted
  obtain ⟨i, degreeOne⟩ := covered
  have needed := capped_taylor_necessary (gamma := hardGamma) (span := hardSpan)
    (by simp [fractionValid, hardGamma]) (by simp [fractionValid, hardSpan]) shape accepted i
  rw [degreeOne, pow_one] at needed
  norm_num [hardGamma, hardSpan, fractionValue, MAX_TAYLOR_ORDER] at needed
  exact (not_lt_of_gt hardTaylor.1) needed

/-- At the fixed scales, a frame containing degree one cannot admit any
covering anchor certificate. -/
theorem verify_anchors_no_law_at_taylor_cap_control
    {admitted : MaxBackwardEulerWindowSource.euler_word.Admitted} {index : Usize}
    {deadline : Ratio} {frame : SpectralFrame} {cert : anchors.AnchorCertificate} {out : AnchorReplay}
    (fixed : check_window ⟨admitted, index, deadline, frame.spacing⟩ frame =
      ok (.Ok ⟨hardGamma, hardSpan⟩))
    (frameDegree : ∃ i : Fin frame.degrees.val.length,
      Max.BackwardEulerWindowSpectrum.degreeAt frame.degrees i.val = 1) :
    verify_anchors admitted index deadline frame cert ≠ ok (.Ok out) := by
  intro accepted
  obtain ⟨request, _, shape, scales, windowRun, coverRun, run⟩ :=
    Max.BackwardEulerWindowCapture.anchors_of_verify accepted
  rw [show out.window = _ from Result.ok.inj request, fixed] at windowRun
  cases windowRun
  obtain ⟨i, one⟩ := frameDegree
  have hc := Max.BackwardEulerWindowSpectrum.grouped_degrees_of_cover coverRun i
  rw [one] at hc
  rcases hc with impossible | ⟨j, hit⟩
  · exact Nat.one_ne_zero impossible
  · have same : degree cert j = Max.BackwardEulerWindowSpectrum.degreeAt cert.degrees j.val := by
      unfold degree degreeAt Max.BackwardEulerWindowSpectrum.degreeAt
      cases cert.degrees.val[j.val]? <;> rfl
    exact no_anchor_of_taylor_cap_control ⟨j, same.trans hit⟩ shape run

/-- info: 'Max.BackwardEulerAnchorProfileLimits.verify_anchors_no_law_at_taylor_cap_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_anchors_no_law_at_taylor_cap_control

end
end Max.BackwardEulerAnchorProfileLimits
