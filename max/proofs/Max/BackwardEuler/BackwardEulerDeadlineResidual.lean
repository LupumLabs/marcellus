import Max.BackwardEuler.BackwardEulerTwoRateWindowAdmission
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Normalized residual replay at the actual backward Euler deadline -/

namespace Max.LossRelative

open Set
open scoped NNReal

set_option autoImplicit false
noncomputable section

/-- The positive exponential increment divided by its argument, with value one at zero. -/
def deadlinePosExpIncrement (t : ℝ) : ℝ :=
  if t = 0 then 1 else (Real.exp t - 1) / t

/-- The negative exponential decrement divided by its argument, with value one at zero. -/
def deadlineNegExpIncrement (t : ℝ) : ℝ :=
  if t = 0 then 1 else (1 - Real.exp (-t)) / t

/-- For dimensionless rates `z < v`, the normalized residual at time `T` in step units. -/
def deadlineResidual (T z v : ℝ) : ℝ :=
  deadlinePosExpIncrement (T * z) - (1 + v) * deadlineNegExpIncrement (T * (v - z))

/-- The actual deadline cutoff in the coordinate of the smaller rate. -/
def actualDeadlineCutoff (T z : ℝ) : ℝ := Real.exp (-(T * z))

/-- The constant coefficient of the cutoff expression. -/
def deadlineCutoffRatio (z v : ℝ) : ℝ := (v - z) / (v * (1 + z))

/-- The signed secant test in the coordinate of the smaller rate. -/
def deadlineCutoffExpression (z v c : ℝ) : ℝ :=
  deadlineCutoffRatio z v + (1 - deadlineCutoffRatio z v) * c ^ (v / z) - c

/-- At a positive deadline, the cutoff expression is a positive multiple of the residual. -/
theorem deadlineCutoffExpression_at_actualDeadlineCutoff {T z v : ℝ}
    (hT : 0 < T) (hz : 0 < z) (hzv : z < v) :
    deadlineCutoffExpression z v (actualDeadlineCutoff T z) =
      (actualDeadlineCutoff T z * deadlineCutoffRatio z v * (T * z)) * deadlineResidual T z v := by
  let a := T * z
  let d := T * (v - z)
  let R := deadlineCutoffRatio z v
  have ha : 0 < a := mul_pos hT hz
  have hd : 0 < d := mul_pos hT (sub_pos.mpr hzv)
  have exponent : (-a) * (v / z) = -a + -d := by
    dsimp [a, d]
    field_simp [hz.ne']
    ring
  have coeff : R * a * (1 + v) / d = 1 - R := by
    have hv := hz.trans hzv
    have hgap := (sub_pos.mpr hzv).ne'
    have hbase : 0 < 1 + z := by positivity
    dsimp [R, a, d, deadlineCutoffRatio]
    field_simp [hT.ne', hv.ne', hgap, hbase.ne']
    ring
  have hexp : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  change R + (1 - R) * Real.exp (-a) ^ (v / z) - Real.exp (-a) =
    (Real.exp (-a) * R * a) * (deadlinePosExpIncrement a - (1 + v) * deadlineNegExpIncrement d)
  rw [← Real.exp_mul, exponent, Real.exp_add,
    deadlinePosExpIncrement, if_neg ha.ne', deadlineNegExpIncrement, if_neg hd.ne']
  calc
    _ = Real.exp (-a) * (R * (Real.exp a - 1) - (1 - R) * (1 - Real.exp (-d))) := by
      linear_combination -R * hexp
    _ = Real.exp (-a) * (R * (a * ((Real.exp a - 1) / a)) -
          (R * a * (1 + v) / d) * (1 - Real.exp (-d))) := by
      rw [mul_div_cancel₀ _ ha.ne', coeff]
    _ = _ := by ring

/-- The factor is positive even if the two rates are arbitrarily close. -/
theorem deadlineResidual_factor_pos {T z v : ℝ} (hT : 0 < T) (hz : 0 < z) (hzv : z < v) :
    0 < actualDeadlineCutoff T z * deadlineCutoffRatio z v * (T * z) := by
  have hv := hz.trans hzv
  have hgap := sub_pos.mpr hzv
  unfold actualDeadlineCutoff deadlineCutoffRatio
  positivity

/-- Combine directed divided-increment bounds with the reversed endpoints
of the subtracted term. -/
theorem deadlineResidual_bounds {T z v aLo aHi bLo bHi : ℝ} (hv : 0 ≤ v)
    (haLo : aLo ≤ deadlinePosExpIncrement (T * z)) (haHi : deadlinePosExpIncrement (T * z) ≤ aHi)
    (hbLo : bLo ≤ deadlineNegExpIncrement (T * (v - z)))
    (hbHi : deadlineNegExpIncrement (T * (v - z)) ≤ bHi) :
    aLo - (1 + v) * bHi ≤ deadlineResidual T z v ∧ deadlineResidual T z v ≤ aHi - (1 + v) * bLo := by
  have hcoeff : 0 ≤ 1 + v := by positivity
  exact ⟨sub_le_sub haLo (mul_le_mul_of_nonneg_left hbHi hcoeff),
    sub_le_sub haHi (mul_le_mul_of_nonneg_left hbLo hcoeff)⟩

/-- One source of rational replay bounds is the positive Taylor enclosure,
using reciprocals for the exponential with negative argument. -/
theorem deadlineResidual_taylor_bounds {T z v : ℝ} {N M : ℕ}
    (hT : 0 < T) (hz : 0 < z) (hzv : z < v)
    (haN : T * z < (N : ℝ) + 2) (hdM : T * (v - z) < (M : ℝ) + 2) :
    let a := T * z
    let d := T * (v - z)
    (taylorLower N a - 1) / a - (1 + v) * ((1 - (taylorUpper M d)⁻¹) / d) ≤ deadlineResidual T z v ∧
      deadlineResidual T z v ≤ (taylorUpper N a - 1) / a - (1 + v) * ((1 - (taylorLower M d)⁻¹) / d) := by
  intro a d
  have ha : 0 < a := mul_pos hT hz
  have hd : 0 < d := mul_pos hT (sub_pos.mpr hzv)
  have lowerA : taylorLower N a ≤ Real.exp a := Real.sum_le_exp_of_nonneg ha.le _
  have upperA := exp_le_taylorUpper N ha.le haN
  have lowerD : taylorLower M d ≤ Real.exp d := Real.sum_le_exp_of_nonneg hd.le _
  have upperD := exp_le_taylorUpper M hd.le hdM
  have lowerD_pos : 0 < taylorLower M d := by
    unfold taylorLower
    rw [Finset.sum_range_succ']
    positivity
  apply deadlineResidual_bounds (hz.trans hzv).le
  · rw [deadlinePosExpIncrement, if_neg ha.ne']
    exact div_le_div_of_nonneg_right (sub_le_sub_right lowerA _) ha.le
  · rw [deadlinePosExpIncrement, if_neg ha.ne']
    exact div_le_div_of_nonneg_right (sub_le_sub_right upperA _) ha.le
  · rw [deadlineNegExpIncrement, if_neg hd.ne', Real.exp_neg]
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      ((inv_le_inv₀ (Real.exp_pos _) lowerD_pos).mpr lowerD) _) hd.le
  · rw [deadlineNegExpIncrement, if_neg hd.ne', Real.exp_neg]
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      ((inv_le_inv₀ ((Real.exp_pos _).trans_le upperD) (Real.exp_pos _)).mpr upperD) _) hd.le

/-- The integral representation includes the removable value at zero. -/
theorem deadlinePosExpIncrement_eq_integral (t : ℝ) :
    deadlinePosExpIncrement t = ∫ u in (0 : ℝ)..1, Real.exp (t * u) := by
  by_cases ht : t = 0
  · simp [ht, deadlinePosExpIncrement]
  · rw [deadlinePosExpIncrement, if_neg ht, div_eq_iff ht, mul_comm,
      intervalIntegral.mul_integral_comp_mul_left]
    simp

/-- The negative divided increment uses the same integral with a negative argument. -/
theorem deadlineNegExpIncrement_eq_integral (t : ℝ) :
    deadlineNegExpIncrement t = ∫ u in (0 : ℝ)..1, Real.exp ((-t) * u) := by
  rw [← deadlinePosExpIncrement_eq_integral]
  by_cases ht : t = 0
  · simp [ht, deadlineNegExpIncrement, deadlinePosExpIncrement]
  · rw [deadlineNegExpIncrement, if_neg ht, deadlinePosExpIncrement, if_neg (neg_ne_zero.mpr ht),
      div_neg, ← neg_div, neg_sub]

private theorem exp_mul_intervalIntegrable (t : ℝ) :
    IntervalIntegrable (fun u : ℝ => Real.exp (t * u)) MeasureTheory.volume 0 1 :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1

private theorem deadlinePosExpIncrement_slope_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) / 2 ≤ deadlinePosExpIncrement b - deadlinePosExpIncrement a := by
  have int_linear : IntervalIntegrable (fun u : ℝ => (b - a) * u) MeasureTheory.volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have pointwise (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (b - a) * u ≤ Real.exp (b * u) - Real.exp (a * u) := by
    have gap : 0 ≤ (b - a) * u := mul_nonneg (sub_nonneg.mpr hab) hu.1
    have base : 1 ≤ Real.exp (a * u) := Real.one_le_exp_iff.mpr (mul_nonneg ha hu.1)
    have increment : (b - a) * u ≤ Real.exp ((b - a) * u) - 1 :=
      (le_sub_iff_add_le).mpr (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (a * u) * (Real.exp ((b - a) * u) - 1) :=
        increment.trans (le_mul_of_one_le_left (gap.trans increment) base)
      _ = _ := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2
        ring
  calc
    _ = ∫ u in (0 : ℝ)..1, (b - a) * u := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num [div_eq_mul_inv]
    _ ≤ ∫ u in (0 : ℝ)..1, Real.exp (b * u) - Real.exp (a * u) := by
      exact intervalIntegral.integral_mono_on zero_le_one int_linear
        ((exp_mul_intervalIntegrable b).sub (exp_mul_intervalIntegrable a)) pointwise
    _ = _ := by
      rw [intervalIntegral.integral_sub (exp_mul_intervalIntegrable b) (exp_mul_intervalIntegrable a),
        ← deadlinePosExpIncrement_eq_integral, ← deadlinePosExpIncrement_eq_integral]

private theorem deadlineNegExpIncrement_antitone : Antitone deadlineNegExpIncrement := by
  intro a b hab
  rw [deadlineNegExpIncrement_eq_integral, deadlineNegExpIncrement_eq_integral]
  refine intervalIntegral.integral_mono_on zero_le_one
    (exp_mul_intervalIntegrable (-b)) (exp_mul_intervalIntegrable (-a)) ?_
  exact fun u hu => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hu.1)

/-- The residual increases by at least `z / 2` times the change in deadline
on the nonnegative time axis. -/
theorem deadlineResidual_slope_lower {T₀ T₁ z v : ℝ} (hz : 0 < z) (hzv : z < v)
    (hT₀ : 0 ≤ T₀) (hT : T₀ ≤ T₁) :
    (z / 2) * (T₁ - T₀) ≤ deadlineResidual T₁ z v - deadlineResidual T₀ z v := by
  have hgap := sub_pos.mpr hzv
  have hcoeff : 0 ≤ 1 + v := by have hv := hz.trans hzv; positivity
  have pos_slope := deadlinePosExpIncrement_slope_lower (mul_nonneg hT₀ hz.le)
    (mul_le_mul_of_nonneg_right hT hz.le)
  have neg_slope := mul_le_mul_of_nonneg_left
    (deadlineNegExpIncrement_antitone (mul_le_mul_of_nonneg_right hT hgap.le)) hcoeff
  unfold deadlineResidual
  nlinarith only [pos_slope, neg_slope]

/-- An absolute error bound for the residual gives an inverse error bound
for the deadline relative to a zero. -/
theorem deadlineResidual_inverse_bound {T Tstar z v ε : ℝ} (hz : 0 < z) (hzv : z < v)
    (hT : 0 ≤ T) (hTstar : 0 ≤ Tstar) (hzero : deadlineResidual Tstar z v = 0)
    (herror : |deadlineResidual T z v| ≤ ε) : |T - Tstar| ≤ 2 * ε / z := by
  apply (le_div_iff₀ hz).mpr
  rcases le_total Tstar T with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have slope := deadlineResidual_slope_lower hz hzv hTstar h
    rw [hzero, sub_zero] at slope
    nlinarith only [slope, (le_abs_self (deadlineResidual T z v)).trans herror]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have slope := deadlineResidual_slope_lower hz hzv hT h
    rw [hzero, zero_sub] at slope
    nlinarith only [slope, (neg_le_abs (deadlineResidual T z v)).trans herror]

private theorem normalized_rates_ratio {γ : ℝ} {k n : ℕ} (hγ : 0 < γ) :
    (γ * (n : ℝ)) / (γ * (k : ℝ)) = (n : ℝ) / k := by
  rw [mul_div_mul_left _ _ hγ.ne']

private theorem eulerPowerMoment_bounds {γ : ℝ} {k : ℕ} (hγ : 0 < γ) (hk : 0 < k) :
    0 < eulerPowerMoment γ k ∧ eulerPowerMoment γ k < 1 := by
  have hz := mul_pos hγ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)
  unfold eulerPowerMoment
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hz)⟩

private theorem deadlineCutoffRatio_eq_moments {γ : ℝ} {k n : ℕ} (hγ : 0 < γ) (hn : 0 < n) :
    deadlineCutoffRatio (γ * (k : ℝ)) (γ * (n : ℝ)) =
      (eulerPowerMoment γ k - eulerPowerMoment γ n) / (1 - eulerPowerMoment γ n) := by
  let z := γ * (k : ℝ)
  let v := γ * (n : ℝ)
  have hv : 0 < v := mul_pos hγ (Nat.cast_pos.mpr hn)
  have hz : 0 ≤ z := mul_nonneg hγ.le (Nat.cast_nonneg k)
  have hz1 : 0 < 1 + z := by positivity
  have hv1 : 0 < 1 + v := by positivity
  have hden : 1 - (1 + v)⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀
    (lt_add_of_pos_right 1 hv))).ne'
  change (v - z) / (v * (1 + z)) = ((1 + z)⁻¹ - (1 + v)⁻¹) / (1 - (1 + v)⁻¹)
  rw [eq_div_iff hden]
  field_simp [hv.ne', hz1.ne', hv1.ne']
  ring

/-- The signed secant formula is valid throughout the interval of possible cutoffs. -/
theorem transformedChord_sub_moment_eq_deadlineCutoffExpression {γ c : ℝ} {k n : ℕ}
    (hγ : 0 < γ) (hn : 0 < n) (hc1 : c < 1) :
    (1 - c) * (transformedChord γ k n c - eulerPowerMoment γ n) =
      (1 - eulerPowerMoment γ n) * deadlineCutoffExpression (γ * (k : ℝ)) (γ * (n : ℝ)) c := by
  have hV := (sub_pos.mpr (eulerPowerMoment_bounds hγ hn).2).ne'
  rw [deadlineCutoffExpression, normalized_rates_ratio hγ, deadlineCutoffRatio_eq_moments hγ hn,
    transformedChord, mul_sub, mul_div_cancel₀ _ (sub_pos.mpr hc1).ne']
  field_simp [hV]
  ring

private theorem transformedChord_lt_moment_of_mean_le {γ c : ℝ} {k n : ℕ}
    (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n) (hUc : eulerPowerMoment γ k ≤ c) (hc1 : c < 1) :
    transformedChord γ k n c < eulerPowerMoment γ n := by
  let U := eulerPowerMoment γ k
  let p : ℝ := (n : ℝ) / k
  let a := (1 - c) / (1 - U)
  let b := (c - U) / (1 - U)
  obtain ⟨hUpos, hU1⟩ := eulerPowerMoment_bounds hγ hk
  have hden := sub_pos.mpr hU1
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hc1.le) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hUc) hden.le
  have ha_eq : (1 - U) * a = 1 - c := mul_div_cancel₀ _ hden.ne'
  have hb_eq : (1 - U) * b = c - U := mul_div_cancel₀ _ hden.ne'
  have weights : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, show 1 - c + (c - U) = 1 - U by ring, div_self hden.ne']
  have mean : a * U + b = c := by
    linear_combination -ha_eq + weights
  have hp : 1 ≤ p := (one_le_div (Nat.cast_pos.mpr hk)).2 (by exact_mod_cast hkn.le)
  have convex := (convexOn_rpow hp).2 (show U ∈ Ici 0 from hUpos.le)
    (mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1)) ha hb weights
  have pow_le : c ^ p ≤ a * U ^ p + b := by
    simpa only [smul_eq_mul, mul_one, mean, Real.one_rpow] using convex
  have scaled := mul_le_mul_of_nonneg_left pow_le hden.le
  have chord_le : transformedChord γ k n c ≤ U ^ p := by
    change ((1 - U) * c ^ p + (U - c)) / (1 - c) ≤ U ^ p
    rw [div_le_iff₀ (sub_pos.mpr hc1)]
    linear_combination scaled + U ^ p * ha_eq + hb_eq
  exact chord_le.trans_lt (eulerPowerMoment_rpow_lt hγ hk hkn)

/-- A passing cutoff expression supplies both transformed guards, with equality admitted. -/
theorem deadlineCutoffExpression_nonneg_iff_transformed_guards {γ c : ℝ} {k n : ℕ}
    (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n) (hc : 0 < c) (hc1 : c < 1) :
    0 ≤ deadlineCutoffExpression (γ * (k : ℝ)) (γ * (n : ℝ)) c ↔
      c < eulerPowerMoment γ k ∧ TransformedCutoffTest γ k n c := by
  have hn := hk.trans hkn
  have hV := sub_pos.mpr (eulerPowerMoment_bounds hγ hn).2
  have chord : 0 ≤ deadlineCutoffExpression (γ * (k : ℝ)) (γ * (n : ℝ)) c ↔
      eulerPowerMoment γ n ≤ transformedChord γ k n c := by
    rw [← mul_nonneg_iff_of_pos_left hV, ← transformedChord_sub_moment_eq_deadlineCutoffExpression hγ hn hc1,
      mul_nonneg_iff_of_pos_left (sub_pos.mpr hc1), sub_nonneg]
  constructor
  · intro h
    have hChord := chord.mp h
    have hcu : c < eulerPowerMoment γ k := by
      by_contra! hUc
      exact (transformedChord_lt_moment_of_mean_le hγ hk hkn hUc hc1).not_ge hChord
    exact ⟨hcu, (chord_iff_transformedCutoffTest hγ hk hkn hc hcu).mp hChord⟩
  · rintro ⟨hcu, htest⟩
    exact chord.mpr ((chord_iff_transformedCutoffTest hγ hk hkn hc hcu).mpr htest)

/-- An exact equality at an auxiliary positive cutoff produces the fixed law
with zero mass on the middle atom. -/
theorem transformedCutoffLaw_of_deadlineCutoffExpression_eq_zero {γ c : ℝ} {k n : ℕ}
    (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n) (hc : 0 < c) (hc1 : c < 1)
    (hzero : deadlineCutoffExpression (γ * (k : ℝ)) (γ * (n : ℝ)) c = 0) :
    TransformedCutoffLaw γ k n c (transformedCutoffNodes γ k c) (transformedCutoffWeights γ k n c) ∧
      transformedCutoffWeights γ k n c 1 = 0 := by
  obtain ⟨hcu, htest⟩ :=
    (deadlineCutoffExpression_nonneg_iff_transformed_guards hγ hk hkn hc hc1).mp hzero.ge
  refine ⟨transformedCutoffLaw_of_test hγ hk hkn hc hcu htest,
    (transformedCutoffWeights_middle_eq_zero_iff hγ hk hkn hc hcu htest).mpr ?_⟩
  have scaled := transformedChord_sub_moment_eq_deadlineCutoffExpression (k := k) hγ (hk.trans hkn) hc1
  rw [hzero, mul_zero] at scaled
  exact (sub_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_left (sub_pos.mpr hc1).ne')).symm

private theorem actualDeadlineCutoff_lt_one {T z : ℝ} (hT : 0 < T) (hz : 0 < z) :
    actualDeadlineCutoff T z < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hT hz))

/-- A lower bound proving a nonnegative residual supplies both transformed guards
at the actual deadline. -/
theorem deadlineResidual_nonneg_iff_transformed_guards {T γ : ℝ} {k n : ℕ}
    (hT : 0 < T) (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n) :
    let z := γ * (k : ℝ)
    let v := γ * (n : ℝ)
    let c := actualDeadlineCutoff T z
    0 ≤ deadlineResidual T z v ↔ c < eulerPowerMoment γ k ∧ TransformedCutoffTest γ k n c := by
  intro z v c
  have hz : 0 < z := mul_pos hγ (Nat.cast_pos.mpr hk)
  have hzv : z < v := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hkn) hγ
  have hc : 0 < c := Real.exp_pos _
  calc
    _ ↔ 0 ≤ deadlineCutoffExpression z v c := by
      change _ ↔ 0 ≤ deadlineCutoffExpression z v (actualDeadlineCutoff T z)
      rw [deadlineCutoffExpression_at_actualDeadlineCutoff hT hz hzv,
        mul_nonneg_iff_of_pos_left (deadlineResidual_factor_pos hT hz hzv)]
    _ ↔ _ := deadlineCutoffExpression_nonneg_iff_transformed_guards hγ hk hkn hc
      (actualDeadlineCutoff_lt_one hT hz)

/-- A negative actual-deadline residual gives a strict secant obstruction
throughout the full range `0 < c < 1`, including cutoffs at or above the first mean. -/
theorem transformedChord_lt_moment_of_deadlineResidual_neg {T γ : ℝ} {k n : ℕ}
    (hT : 0 < T) (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n)
    (hneg : deadlineResidual T (γ * (k : ℝ)) (γ * (n : ℝ)) < 0) :
    transformedChord γ k n (actualDeadlineCutoff T (γ * (k : ℝ))) < eulerPowerMoment γ n := by
  have hz := mul_pos hγ (Nat.cast_pos.mpr hk : 0 < (k : ℝ))
  have hzv := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hkn : (k : ℝ) < n) hγ
  have hc1 := actualDeadlineCutoff_lt_one hT hz
  have hn := hk.trans hkn
  have hV := sub_pos.mpr (eulerPowerMoment_bounds hγ hn).2
  have scaled := transformedChord_sub_moment_eq_deadlineCutoffExpression (k := k) hγ hn hc1
  rw [deadlineCutoffExpression_at_actualDeadlineCutoff hT hz hzv] at scaled
  have neg := mul_neg_of_pos_of_neg hV
    (mul_neg_of_pos_of_neg (deadlineResidual_factor_pos hT hz hzv) hneg)
  rw [← scaled] at neg
  exact sub_neg.mp (neg_of_mul_neg_right neg (sub_nonneg.mpr hc1.le))

/-- The normalized residual decides exact existence of a finite law at the actual cutoff. -/
theorem exists_transformedCutoffLaw_actualDeadline_iff {T γ : ℝ} {k n : ℕ}
    (hT : 0 < T) (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n) :
    (∃ (J : Type) (_ : Fintype J) (node weight : J → ℝ),
      TransformedCutoffLaw γ k n (actualDeadlineCutoff T (γ * (k : ℝ))) node weight) ↔
      0 ≤ deadlineResidual T (γ * (k : ℝ)) (γ * (n : ℝ)) := by
  let c := actualDeadlineCutoff T (γ * (k : ℝ))
  have hc : 0 < c := Real.exp_pos _
  have guards := deadlineResidual_nonneg_iff_transformed_guards hT hγ hk hkn
  constructor
  · rintro ⟨J, inst, node, weight, law⟩
    have hcu := law.cutoff_lt_mean hγ hk hkn
    exact guards.mpr ⟨hcu, law.test hγ hk hkn hc hcu⟩
  · intro hres
    obtain ⟨hcu, htest⟩ := guards.mp hres
    exact (exists_transformedCutoffLaw_iff hγ hk hkn hc hcu).mpr htest

private theorem actualDeadlineCutoff_div_step {h H : ℝ≥0} {rate : ℝ} (hh : 0 < h) (k : ℕ) :
    actualDeadlineCutoff ((H : ℝ) / (h : ℝ)) ((h : ℝ) * rate * (k : ℝ)) =
      Real.exp (-((H : ℝ) * ((k : ℝ) * rate))) := by
  have hh' : 0 < (h : ℝ) := hh
  unfold actualDeadlineCutoff
  congr 1
  rw [show (H : ℝ) / (h : ℝ) * ((h : ℝ) * rate * (k : ℝ)) =
      ((H : ℝ) / (h : ℝ) * (h : ℝ)) * ((k : ℝ) * rate) by ring, div_mul_cancel₀ _ hh'.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}

/-- A certified lower bound proving a nonnegative residual admits the operator
window when the two degrees cover the nonzero spectrum. -/
theorem implicitEuler_mem_convexHull_exactFlow_of_deadlineResidual_nonneg (hL : L.PosSemidef)
    {h H : ℝ≥0} (hh : 0 < h) (hH : 0 < H) {rate : ℝ} (hrate : 0 < rate)
    {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (cover : ∀ i, hL.isHermitian.eigenvalues i = 0 ∨
      ∃ d ∈ ({k, n} : Finset ℕ), hL.isHermitian.eigenvalues i = (d : ℝ) * rate)
    (hres : 0 ≤ deadlineResidual ((H : ℝ) / (h : ℝ))
      ((h : ℝ) * rate * (k : ℝ)) ((h : ℝ) * rate * (n : ℝ))) :
    implicitEuler L h ∈ convexHull ℝ (exactFlow L '' Iic H) := by
  have hT : 0 < (H : ℝ) / (h : ℝ) := div_pos hH hh
  obtain ⟨hcu, htest⟩ := (deadlineResidual_nonneg_iff_transformed_guards hT (mul_pos hh hrate) hk hkn).mp hres
  exact implicitEuler_mem_convexHull_exactFlow_of_transformed_cutoff hL hh hrate hk hkn
    (Real.exp_pos _) hcu cover (actualDeadlineCutoff_div_step hh k).ge htest

/-- A certified upper bound proving a negative residual excludes the operator
window when both tested degrees are present in the spectrum. -/
theorem implicitEuler_not_mem_convexHull_exactFlow_of_deadlineResidual_neg (hL : L.PosSemidef)
    {h H : ℝ≥0} (hh : 0 < h) (hH : 0 < H) {rate : ℝ} (hrate : 0 < rate)
    {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (present : ∀ d ∈ ({k, n} : Finset ℕ),
      ∃ i, hL.isHermitian.eigenvalues i = (d : ℝ) * rate)
    (hres : deadlineResidual ((H : ℝ) / (h : ℝ))
      ((h : ℝ) * rate * (k : ℝ)) ((h : ℝ) * rate * (n : ℝ)) < 0) :
    implicitEuler L h ∉ convexHull ℝ (exactFlow L '' Iic H) := by
  let γ := (h : ℝ) * rate
  let T := (H : ℝ) / (h : ℝ)
  let c := actualDeadlineCutoff T (γ * (k : ℝ))
  have hT : 0 < T := div_pos hH hh
  have hγ : 0 < γ := mul_pos hh hrate
  intro feasible
  obtain ⟨J, inst, node, weight, support, nonneg, mass, moments⟩ :=
    exists_power_moments_of_implicitEuler_mem_convexHull hL hrate present feasible
  have cutoff_pow : c = Real.exp (-((H : ℝ) * rate)) ^ k := by
    rw [show c = _ from actualDeadlineCutoff_div_step hh k, ← Real.exp_nat_mul]
    congr 1
    ring
  have target (d : ℕ) : (h : ℝ) * ((d : ℝ) * rate) = γ * (d : ℝ) := by
    dsimp [γ]
    ring
  have law : TransformedCutoffLaw γ k n c node weight := by
    refine ⟨nonneg, mass, ?_, ?_, ?_⟩
    · intro j
      have hlo : Real.exp (-((H : ℝ) * rate)) ≤ node j := (support j).1
      exact ⟨⟨(Real.exp_pos _).trans_le hlo, (support j).2⟩,
        cutoff_pow.trans_le (pow_le_pow_left₀ (Real.exp_pos _).le hlo k)⟩
    · simpa only [target, eulerPowerMoment] using moments k (by simp)
    · simpa only [target, eulerPowerMoment] using moments n (by simp)
  exact hres.not_ge ((exists_transformedCutoffLaw_actualDeadline_iff hT hγ hk hkn).mp
    ⟨J, inst, node, weight, law⟩)

/-- info: 'Max.LossRelative.deadlineCutoffExpression_at_actualDeadlineCutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deadlineCutoffExpression_at_actualDeadlineCutoff

/-- info: 'Max.LossRelative.deadlineResidual_taylor_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deadlineResidual_taylor_bounds

/-- info: 'Max.LossRelative.deadlineResidual_slope_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deadlineResidual_slope_lower

/-- info: 'Max.LossRelative.deadlineResidual_inverse_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deadlineResidual_inverse_bound

/-- info: 'Max.LossRelative.deadlineCutoffExpression_nonneg_iff_transformed_guards' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deadlineCutoffExpression_nonneg_iff_transformed_guards

/-- info: 'Max.LossRelative.transformedCutoffLaw_of_deadlineCutoffExpression_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transformedCutoffLaw_of_deadlineCutoffExpression_eq_zero

/-- info: 'Max.LossRelative.transformedChord_lt_moment_of_deadlineResidual_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transformedChord_lt_moment_of_deadlineResidual_neg

/-- info: 'Max.LossRelative.exists_transformedCutoffLaw_actualDeadline_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_transformedCutoffLaw_actualDeadline_iff

/-- info: 'Max.LossRelative.implicitEuler_mem_convexHull_exactFlow_of_deadlineResidual_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_mem_convexHull_exactFlow_of_deadlineResidual_nonneg

/-- info: 'Max.LossRelative.implicitEuler_not_mem_convexHull_exactFlow_of_deadlineResidual_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_not_mem_convexHull_exactFlow_of_deadlineResidual_neg

end

end Max.LossRelative
