import Max.BackwardEuler.BackwardEulerWindowTaylor
import Max.BackwardEuler.BackwardEulerDeadlineResidual

/-! # Sound verdicts for the captured two-rate deadline residual -/

namespace Max.BackwardEulerWindowDeadline

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerWindowTaylor
open Max.LossRelative (deadlinePosExpIncrement deadlineNegExpIncrement deadlineResidual)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)

set_option autoImplicit false
noncomputable section

local notation "value " x:arg => (fractionValue x : ℝ)

private theorem increment_spec {e x out : Fraction} (he : fractionValid e) (hx : fractionValid x)
    (run : exp_increment e x = ok (some out)) :
    fractionValid out ∧ value out = (value e - 1) / value x := by
  unfold exp_increment at run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨inc, incRun, run⟩ := passed_some run rfl
  obtain ⟨h1, oneValue⟩ := whole_spec oneRun
  obtain ⟨hi, incValue⟩ := sub_spec he h1 incRun
  obtain ⟨ho, outValue⟩ := div_spec hi hx run
  refine ⟨ho, ?_⟩
  rw [outValue, incValue, oneValue, show (1#u128 : U128).val = 1 by rfl]
  push_cast
  rfl

private theorem decrement_spec {e x out : Fraction} (he : fractionValid e) (hx : fractionValid x)
    (run : exp_decrement e x = ok (some out)) :
    fractionValid out ∧ value out = (1 - (value e)⁻¹) / value x := by
  unfold exp_decrement at run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨reciprocal, reciprocalRun, run⟩ := passed_some run rfl
  obtain ⟨dec, decRun, run⟩ := passed_some run rfl
  obtain ⟨h1, oneValue⟩ := whole_spec oneRun
  obtain ⟨hr, reciprocalValue⟩ := div_spec h1 he reciprocalRun
  obtain ⟨hd, decValue⟩ := sub_spec h1 hr decRun
  obtain ⟨ho, outValue⟩ := div_spec hd hx run
  refine ⟨ho, ?_⟩
  rw [outValue, decValue, reciprocalValue, oneValue, show (1#u128 : U128).val = 1 by rfl]
  push_cast
  rw [one_div]

private theorem positive_increment_spec {x lower : Fraction} {upper : Option Fraction} {order : U32}
    (hx : fractionValid x) (pos : 0 < value x)
    (run : positive_increment x order = ok (some (lower, upper))) :
    fractionValid lower ∧ value lower ≤ deadlinePosExpIncrement (value x) ∧
      ∀ u, upper = some u → fractionValid u ∧ deadlinePosExpIncrement (value x) ≤ value u := by
  simp only [positive_increment, lift, bind_tc_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨branch, _, run⟩ := bind_ok_iff.mp run
  have model : deadlinePosExpIncrement (value x) = (Real.exp (value x) - 1) / value x := by
    rw [deadlinePosExpIncrement, if_neg pos.ne']
  cases branch with
  | false =>
    simp only [Bool.false_eq_true, if_false] at run
    obtain ⟨e, eRun, run⟩ := passed_some run rfl
    obtain ⟨a, aRun, run⟩ := passed_some run rfl
    cases run
    obtain ⟨he, _, eBound⟩ := taylor_lower_spec hx eRun
    obtain ⟨ha, haValue⟩ := increment_spec he hx aRun
    exact ⟨ha, by rw [haValue, model]; gcongr, by simp⟩
  | true =>
    simp only [if_true] at run
    obtain ⟨⟨lo, hi⟩, encRun, run⟩ := passed_some run rfl
    obtain ⟨a, aRun, run⟩ := passed_some run rfl
    obtain ⟨b, bRun, run⟩ := passed_some run rfl
    cases run
    obtain ⟨hlo, hhi, _, loBound, hiBound⟩ := taylor_bounds_spec hx encRun
    obtain ⟨ha, aValue⟩ := increment_spec hlo hx aRun
    refine ⟨ha, ?_, ?_⟩
    · rw [aValue, model]
      gcongr
    · intro u eq
      obtain rfl := (Option.some.inj eq).symm
      obtain ⟨hb, bValue⟩ := increment_spec hhi hx bRun
      refine ⟨hb, ?_⟩
      rw [bValue, model]
      gcongr

private theorem negative_fallback {x : ℝ} (hx : 0 < x) :
    1 / (1 + x) ≤ deadlineNegExpIncrement x ∧ deadlineNegExpIncrement x ≤ 1 / x := by
  have above : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  have baseline : 0 < 1 + x := by positivity
  have below : (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos x) baseline).mpr above
  have identity : (1 - (1 + x)⁻¹) / x = 1 / (1 + x) := by
    field_simp [hx.ne', baseline.ne']
    ring
  rw [deadlineNegExpIncrement, if_neg hx.ne', Real.exp_neg]
  refine ⟨?_, div_le_div_of_nonneg_right ?_ hx.le⟩
  · rw [← identity]
    exact div_le_div_of_nonneg_right (sub_le_sub_left below 1) hx.le
  · exact sub_le_self _ (inv_nonneg.mpr (Real.exp_pos x).le)

private theorem negative_increment_spec {x lower upper : Fraction} {order : U32}
    (hx : fractionValid x) (pos : 0 < value x)
    (run : negative_increment x order = ok (some (lower, upper))) :
    fractionValid lower ∧ fractionValid upper ∧
      value lower ≤ deadlineNegExpIncrement (value x) ∧
      deadlineNegExpIncrement (value x) ≤ value upper := by
  simp only [negative_increment, lift, bind_tc_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  obtain ⟨branch, _, run⟩ := bind_ok_iff.mp run
  cases branch with
  | false =>
    simp only [Bool.false_eq_true, if_false] at run
    obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨next, nextRun, run⟩ := passed_some run rfl
    obtain ⟨a, aRun, run⟩ := passed_some run rfl
    obtain ⟨b, bRun, run⟩ := passed_some run rfl
    cases run
    obtain ⟨h1, oneValue⟩ := whole_spec oneRun
    obtain ⟨hn, nextValue⟩ := add_spec h1 hx nextRun
    obtain ⟨ha, aValue⟩ := div_spec h1 hn aRun
    obtain ⟨hb, bValue⟩ := div_spec h1 hx bRun
    have aReal : value lower = 1 / (1 + value x) := by
      rw [aValue, nextValue, oneValue, show (1#u128 : U128).val = 1 by rfl]
      push_cast
      rfl
    have bReal : value upper = 1 / value x := by
      rw [bValue, oneValue, show (1#u128 : U128).val = 1 by rfl]
      push_cast
      rfl
    rw [aReal, bReal]
    exact ⟨ha, hb, negative_fallback pos⟩
  | true =>
    simp only [if_true] at run
    obtain ⟨⟨lo, hi⟩, encRun, run⟩ := passed_some run rfl
    obtain ⟨a, aRun, run⟩ := passed_some run rfl
    obtain ⟨b, bRun, run⟩ := passed_some run rfl
    cases run
    obtain ⟨hlo, hhi, loPos, loBound, hiBound⟩ := taylor_bounds_spec hx encRun
    obtain ⟨ha, aValue⟩ := decrement_spec hlo hx aRun
    obtain ⟨hb, bValue⟩ := decrement_spec hhi hx bRun
    have expPos := Real.exp_pos (value x)
    have hiPos := expPos.trans_le hiBound
    rw [aValue, bValue, deadlineNegExpIncrement, if_neg pos.ne', Real.exp_neg]
    exact ⟨ha, hb,
      div_le_div_of_nonneg_right (sub_le_sub_left ((inv_le_inv₀ expPos loPos).mpr loBound) 1) pos.le,
      div_le_div_of_nonneg_right (sub_le_sub_left ((inv_le_inv₀ hiPos expPos).mpr hiBound) 1) pos.le⟩

/-- Only directed evidence assigns a sign to the true residual. Exclusion
additionally requires both rates to occur. -/
inductive ResidualEvidence (both : Bool) (residual : ℝ) : DeadlineVerdict → Prop
  | admitted : 0 ≤ residual → ResidualEvidence both residual .Admitted
  | excluded : both = true → residual < 0 → ResidualEvidence both residual .Excluded
  | unresolvedSpectrum : both = false → residual < 0 →
      ResidualEvidence both residual .UnresolvedSpectrum
  | unresolvedSign : ResidualEvidence both residual .UnresolvedSign

/-- A successful residual run has the directed sign required by its verdict. -/
theorem check_residual_spec {scales : Scales} {cert : TwoRateCertificate} {both : Bool}
    {verdict : DeadlineVerdict} {time : ℝ} (hγ : fractionValid scales.gamma)
    (hspan : fractionValid scales.span)
    (spanPos : 0 < value scales.span) (timeScale : value scales.span = time * value scales.gamma)
    (low : 0 < cert.lower_degree.val) (ordered : cert.lower_degree.val < cert.upper_degree.val)
    (run : check_residual scales cert both = ok (some verdict)) :
    ResidualEvidence both (deadlineResidual time (value scales.gamma * cert.lower_degree.val)
      (value scales.gamma * cert.upper_degree.val)) verdict := by
  simp only [check_residual, lift, bind_tc_ok] at run
  obtain ⟨k, kRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨a, aRun, run⟩ := passed_some run rfl
  obtain ⟨gap, gapRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨g, gRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨d, dRun, run⟩ := passed_some run rfl
  obtain ⟨n, nRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨v, vRun, run⟩ := passed_some run rfl
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨factor, factorRun, run⟩ := passed_some run rfl
  obtain ⟨⟨al, au⟩, posRun, run⟩ := passed_some run rfl
  obtain ⟨⟨bl, bu⟩, negRun, run⟩ := passed_some run rfl
  obtain ⟨subUpper, subUpperRun, run⟩ := passed_some run rfl
  obtain ⟨yes, yesRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨hk, kValue⟩ := whole_spec kRun
  obtain ⟨ha, aValue⟩ := mul_spec hspan hk aRun
  obtain ⟨hg, gValue⟩ := whole_spec gRun
  obtain ⟨hd, dValue⟩ := mul_spec hspan hg dRun
  obtain ⟨hn, nValue⟩ := whole_spec nRun
  obtain ⟨hv, vValue⟩ := mul_spec hγ hn vRun
  obtain ⟨h1, oneValue⟩ := whole_spec oneRun
  obtain ⟨hf, factorValue⟩ := add_spec h1 hv factorRun
  have gapVal := UScalar.sub_equiv cert.upper_degree cert.lower_degree
  rw [gapRun] at gapVal
  have gapReal : (gap.val : ℝ) = (cert.upper_degree.val : ℝ) - cert.lower_degree.val := by
    have sum : (cert.upper_degree.val : ℝ) = (gap.val : ℝ) + cert.lower_degree.val := by
      exact_mod_cast gapVal.2.1
    linarith
  have aReal : value a = value scales.span * (cert.lower_degree.val : ℝ) := by
    simp only [aValue, kValue, U64.cast_U128_val_eq, Rat.cast_mul, Rat.cast_natCast]
  have dReal : value d = value scales.span * ((cert.upper_degree.val : ℝ) - cert.lower_degree.val) := by
    simp only [dValue, gValue, U64.cast_U128_val_eq, Rat.cast_mul, Rat.cast_natCast, gapReal]
  have factorReal : value factor = 1 + value scales.gamma * (cert.upper_degree.val : ℝ) := by
    rw [factorValue, oneValue, vValue, nValue, U64.cast_U128_val_eq,
      show (1#u128 : U128).val = 1 by rfl]
    push_cast
    rfl
  have aPos : 0 < value a := by rw [aReal]; exact mul_pos spanPos (Nat.cast_pos.mpr low)
  have dPos : 0 < value d := by
    rw [dReal]
    exact mul_pos spanPos (sub_pos.mpr (Nat.cast_lt.mpr ordered))
  obtain ⟨hal, alBound, auBound⟩ := positive_increment_spec ha aPos posRun
  obtain ⟨hbl, hbu, blBound, buBound⟩ := negative_increment_spec hd dPos negRun
  have aArg : value a = time * (value scales.gamma * cert.lower_degree.val) := by
    rw [aReal, timeScale]
    ring
  have dArg : value d = time *
      (value scales.gamma * cert.upper_degree.val - value scales.gamma * cert.lower_degree.val) := by
    rw [dReal, timeScale]
    ring
  have residualValue :
      deadlineResidual time (value scales.gamma * cert.lower_degree.val)
        (value scales.gamma * cert.upper_degree.val) =
      deadlinePosExpIncrement (value a) - value factor * deadlineNegExpIncrement (value d) := by
    rw [deadlineResidual, aArg, dArg, factorReal]
  rw [residualValue]
  have factorNonneg : 0 ≤ value factor := by exact_mod_cast fractionValue_nonneg factor
  cases yes with
  | true =>
    cases run
    obtain ⟨hu, uValue⟩ := mul_spec hf hbu subUpperRun
    have cmp : value subUpper ≤ value al := by exact_mod_cast (le_spec hu hal yesRun).mp rfl
    rw [uValue] at cmp
    push_cast at cmp
    exact .admitted (sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left buBound factorNonneg).trans (cmp.trans alBound)))
  | false =>
    simp only [Bool.false_eq_true, if_false] at run
    cases au with
    | none =>
      cases run
      exact .unresolvedSign
    | some upper =>
      obtain ⟨subLower, subLowerRun, run⟩ := passed_some run rfl
      obtain ⟨no, noRun, run⟩ := bind_ok_iff.mp run
      cases no with
      | false =>
        cases run
        exact .unresolvedSign
      | true =>
        obtain ⟨hh, upperBound⟩ := auBound upper rfl
        obtain ⟨hs, sValue⟩ := mul_spec hf hbl subLowerRun
        have cmp : value upper < value subLower := by exact_mod_cast (lt_spec hh hs noRun).mp rfl
        rw [sValue] at cmp
        push_cast at cmp
        have neg := sub_neg.mpr
          ((upperBound.trans_lt cmp).trans_le (mul_le_mul_of_nonneg_left blBound factorNonneg))
        cases both <;> cases run
        · exact .unresolvedSpectrum rfl neg
        · exact .excluded rfl neg

end

end Max.BackwardEulerWindowDeadline
