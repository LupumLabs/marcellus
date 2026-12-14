import Navier.XPatchPressureRatioCapture.Divide
import Navier.XPatchPressureScanCapture.RealIntervals
import Navier.Stokes3DyadicProductCapture.RoundLow

open Aeneas Aeneas.Std Result WP
open NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate
open NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate.dyadic
open NavierStokes3DyadicShiftCapture (NormalizedWord value)
open NavierStokes3DyadicProductCapture (NormalizedEndpoints Contains upward wordMeaning
  round_low_returns_nonzero_sticky)
open Navier.Stokes3DyadicAddMath

namespace Navier.XPatchPressureRatioCapture

set_option maxHeartbeats 2200000

private theorem word_zero (n : U128) : n = 0#u128 ↔ n.val = 0 :=
  ⟨fun h => by subst n; rfl, fun h => UScalar.eq_of_val_eq (show n.val = (0#u128 : U128).val from h)⟩

private theorem round_input (n d : U128) (fit : n.val < 2 ^ 127) (positive : 0 < d.val) :
    ∃ (q : U128) (e : I64) (sticky : Bool) (f : ℚ),
      divide n d = ok (q, e, sticky) ∧ q.val < 2 ^ 127 ∧ (sticky = true → q.val ≠ 0) ∧
      -248 ≤ e.val ∧ e.val ≤ 0 ∧ Fractions sticky f ∧
      ((q.val : ℚ) + f) * (2 : ℚ) ^ e.val = (n.val : ℚ) / d.val := by
  by_cases empty : n = 0#u128
  · subst n
    exact ⟨0#u128, 0#i64, false, 0, divide_zero d, by decide,
      by simp, by decide, by decide, by norm_num [Fractions], by simp⟩
  obtain ⟨q, e, k, r, actual, kBound, exp, top, equation, remainder, short⟩ :=
    divide_words n d (by have hz := mt (word_zero n).2 empty; omega) positive
  have width : q.val < 2 ^ 127 := by
    by_cases k0 : k = 0
    · have qLe := Nat.mul_le_mul_left q.val (by omega : 1 ≤ d.val)
      rw [Nat.mul_one] at qLe
      rw [k0, pow_zero, Nat.mul_one] at equation
      omega
    · have := short (by omega)
      omega
  have dPos : (0 : ℚ) < d.val := by exact_mod_cast positive
  have rSmall : (r.val : ℚ) < d.val := by exact_mod_cast remainder
  let f : ℚ := (r.val : ℚ) / d.val
  have fBounds : Fractions (r != 0#u128) f := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) dPos.le, (div_lt_one dPos).2 rSmall, ?_⟩
    change (r != 0#u128) = true ↔ 0 < (r.val : ℚ) / d.val
    rw [div_pos_iff_of_pos_right dPos]
    constructor
    · intro h
      have nonzero := mt (word_zero r).2 (bne_iff_ne.mp h)
      exact_mod_cast Nat.pos_of_ne_zero nonzero
    · intro h
      have positiveR : 0 < r.val := by exact_mod_cast h
      exact bne_iff_ne.mpr (mt (word_zero r).1 (Nat.ne_of_gt positiveR))
  have castEq : (q.val : ℚ) * d.val + r.val = n.val * (2 : ℚ) ^ k := by exact_mod_cast equation
  have scaled : (q.val : ℚ) + f = (n.val : ℚ) / d.val * (2 : ℚ) ^ k := by
    dsimp only [f]
    field_simp [ne_of_gt dPos]
    exact castEq
  have qNonzero (_ : (r != 0#u128) = true) : q.val ≠ 0 := by omega
  refine ⟨q, e, (r != 0#u128), f, actual, width, qNonzero, by omega, by omega, fBounds, ?_⟩
  rw [scaled, exp, zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- One actual successful directed round encloses the original unsigned fraction
with the retained signed direction. -/
theorem from_narrow_parts_outward (negative : Bool) (n d : U128) (direction : Direction)
    (out : dyadic.Dyadic) (fit : n.val < 2 ^ 127) (positive : 0 < d.val)
    (actual : Dyadic.from_narrow_parts negative n d direction = ok (.Ok out)) :
    NormalizedWord out.mantissa out.exponent ∧
      directed (upward direction) (signed negative ((n.val : ℚ) / d.val)) (value out) := by
  obtain ⟨q, e, sticky, f, divided, qFit, stickyNZ, eLo, eHi, fractions, exactFraction⟩ :=
    round_input n d fit positive
  have eFitLo : -(2 ^ 31) ≤ e.val := by omega
  have eFitHi : e.val < 2 ^ 31 := by omega
  obtain ⟨result, roundCall, roundWordsActual⟩ :=
    round_low_returns_nonzero_sticky negative sticky q e direction qFit stickyNZ eFitLo eFitHi
  unfold Dyadic.from_narrow_parts at actual
  rw [divided, bind_tc_ok] at actual
  change NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.Dyadic.round
    negative (0#u128, q) e sticky direction = ok (.Ok out) at actual
  rw [actual] at roundCall
  cases roundCall
  have bounds := round_words_spec_nonzero_sticky e.val q.val negative (upward direction) sticky f
    eFitLo eFitHi qFit stickyNZ fractions
  cases w : roundWords e.val q.val negative (upward direction) sticky with
  | none =>
    simp only [w, wordMeaning] at roundWordsActual
    cases roundWordsActual
  | some pair =>
    rcases pair with ⟨m, exponent⟩
    rw [w] at bounds roundWordsActual
    obtain ⟨dy, same, mantissa, exponentEq⟩ := roundWordsActual
    cases same
    rcases bounds with ⟨normal, _, _, bound⟩
    have signedFraction : signed negative ((q.val : ℚ) + f) * (2 : ℚ) ^ e.val =
        signed negative ((n.val : ℚ) / d.val) := by
      have signedEq := congrArg (signed negative) exactFraction
      cases negative <;> simpa only [signed, Bool.false_eq_true, if_false, if_true, neg_mul]
        using signedEq
    rw [signedFraction] at bound
    change NormalizedWord out.mantissa out.exponent ∧
      directed (upward direction) (signed negative ((n.val : ℚ) / d.val))
        (dyadicValue out.mantissa.val out.exponent.val)
    constructor
    · simpa only [NormalizedWord, NormalMantissa, mantissa, exponentEq] using normal
    · simpa only [mantissa, exponentEq] using bound

/-- A common positive divisor preserves each native rounding result, including
refusals and representation, at every I128/U128 input width. -/
theorem from_narrow_parts_common_factor (negative : Bool) (n d n' d' : U128)
    (direction : Direction) (factor : ℕ) (positive : 0 < factor) (denPositive : 0 < d'.val)
    (numerator : n.val = factor * n'.val) (denominator : d.val = factor * d'.val) :
    Dyadic.from_narrow_parts negative n d direction = Dyadic.from_narrow_parts negative n' d' direction := by
  unfold Dyadic.from_narrow_parts
  rw [divide_common_factor n d n' d' factor positive denPositive numerator denominator]

theorem bind_ok {T U : Type} (call : Result T) (next : T → Result U) (out : U)
    (actual : (do let returned ← call; next returned) = ok out) :
    ∃ returned, call = ok returned ∧ next returned = ok out := by
  cases call with
  | fail error => cases actual
  | div => cases actual
  | ok returned => exact ⟨returned, rfl, actual⟩

private theorem branch_ok {T E : Type} (item : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok item : core.result.Result T E) =
      ok (.Continue item) := rfl

private theorem signed_fraction (n : I128) (m d : U128) (mVal : m.val = n.val.natAbs) :
    signed (decide (n < 0#i128)) ((m.val : ℚ) / d.val) = (n.val : ℚ) / d.val := by
  have absR : (m.val : ℚ) = |(n.val : ℚ)| := by
    rw [mVal]
    have casted := congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs n.val)
    simpa only [Int.cast_natCast, Int.cast_abs] using casted
  have sign : n < 0#i128 ↔ n.val < 0 := IScalar.lt_equiv _ _
  by_cases ht : n.val < 0
  · have negQ : (n.val : ℚ) < 0 := by exact_mod_cast ht
    simp [signed, sign, ht, absR, abs_of_neg negQ, neg_div]
  · have notNegQ : (0 : ℚ) ≤ n.val := by exact_mod_cast le_of_not_gt ht
    simp [signed, sign, ht, absR, abs_of_nonneg notNegQ]

/-- The typed zero denominator guard is before either directed round. -/
theorem ratio_zero_denominator (n : I128) :
    Enclosure.from_narrow_ratio n 0#u128 = ok (.Err CertificateRefusal.ZeroDenominator) := by
  unfold Enclosure.from_narrow_ratio
  rw [if_pos rfl]

/-- Both directions of the actual narrow ratio supplier enclose its precise
pre-normalization input fraction. -/
theorem ratio_outward (n : I128) (d : U128) (out : Enclosure) (fit : n.val.natAbs < 2 ^ 127)
    (actual : Enclosure.from_narrow_ratio n d = ok (.Ok out)) :
    0 < d.val ∧ NormalizedEndpoints out ∧ Contains out ((n.val : ℚ) / d.val) := by
  have nonzero : d ≠ 0#u128 := by
    intro h
    rw [h, ratio_zero_denominator] at actual
    cases actual
  have positive : 0 < d.val := Nat.pos_of_ne_zero (mt (word_zero d).2 nonzero)
  let magnitude : U128 := ⟨BitVec.ofNat 128 n.val.natAbs⟩
  have unsigned : NavierXPatchPressureRatioCapture.core.num.I128.unsigned_abs n = ok magnitude := rfl
  have mVal : magnitude.val = n.val.natAbs := by
    change (BitVec.ofNat 128 n.val.natAbs).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Enclosure.from_narrow_ratio at actual
  rw [if_neg nonzero, unsigned, bind_tc_ok] at actual
  obtain ⟨status, loCall, tail⟩ := bind_ok (Dyadic.from_narrow_parts (n < 0#i128) magnitude d .Down) _ _ actual
  cases status
  case Err refusal => cases tail
  case' Ok lo => simp only [branch_ok, bind_tc_ok] at tail
  obtain ⟨status, hiCall, tail⟩ := bind_ok (Dyadic.from_narrow_parts (n < 0#i128) magnitude d .Up) _ _ tail
  cases status
  case Err refusal => cases tail
  case' Ok hi => simp only [branch_ok, bind_tc_ok] at tail
  have same : ({lo := lo, hi := hi} : Enclosure) = out := core.result.Result.Ok.inj (Result.ok.inj tail)
  subst out
  obtain ⟨ln, lower⟩ := from_narrow_parts_outward _ _ _ .Down lo (by rw [mVal]; exact fit) positive loCall
  obtain ⟨hn, upper⟩ := from_narrow_parts_outward _ _ _ .Up hi (by rw [mVal]; exact fit) positive hiCall
  rw [signed_fraction n magnitude d mVal] at lower upper
  exact ⟨positive, ⟨ln, hn⟩, ⟨lower, upper⟩⟩

theorem ratio_represents_real (n : I128) (d : U128) (out : Enclosure)
    (fit : n.val.natAbs < 2 ^ 127) (actual : Enclosure.from_narrow_ratio n d = ok (.Ok out)) :
    0 < d.val ∧ Navier.XPatchPressureScanCapture.RepresentsReal out ((n.val : ℝ) / d.val) := by
  obtain ⟨positive, normed, contains⟩ := ratio_outward n d out fit actual
  refine ⟨positive, normed, ?_⟩
  have bound := Navier.XPatchPressureScanCapture.contains_cast contains
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using bound

end Navier.XPatchPressureRatioCapture

/-- info: 'Navier.XPatchPressureRatioCapture.from_narrow_parts_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureRatioCapture.from_narrow_parts_outward

/-- info: 'Navier.XPatchPressureRatioCapture.from_narrow_parts_common_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureRatioCapture.from_narrow_parts_common_factor

/-- info: 'Navier.XPatchPressureRatioCapture.ratio_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureRatioCapture.ratio_outward
