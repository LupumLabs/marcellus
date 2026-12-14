import Max.Generated.CollectiveFractureSource
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Exact real interpretation of the bounded fracture interval checks. -/

namespace Max.CollectiveFractureNativeInterval

open Aeneas Aeneas.Std Result
open MaxCollectiveFractureSource.collective_fracture
open MaxCollectiveFractureSource.collective_fracture.interval

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

private def evaluate (a b c x : ℝ) : ℝ := a * x ^ 2 + b * x + c

private def delta (a b c : ℝ) : ℝ := b ^ 2 - 4 * a * c

private noncomputable def signedSqrt (d : ℝ) (upper : Bool) : ℝ :=
  if upper then √d else -√d

private noncomputable def rootValue (a b c : ℝ) (upper : Bool) : ℝ :=
  (-b + signedSqrt (delta a b c) upper) / (2 * a)

/-- Exactly the supported finite endpoint forms. -/
def EndpointValid : Breakpoint → Prop
  | .Rational value => 0 < value.denominator.val
  | .Quadratic a b c _ => 0 < (a.val : ℝ) ∧ 0 < delta a.val b.val c.val

/-- Decode the exact rational or the specified real root. -/
noncomputable def endpointValue : Breakpoint → ℝ
  | .Rational value => (value.numerator.val : ℝ) / value.denominator.val
  | .Quadratic a b c upper => rootValue a.val b.val c.val upper

/-- Decode a common-denominator polynomial at the given real coordinate. -/
noncomputable def polynomialValue (p : Polynomial) (x : ℝ) : ℝ :=
  evaluate p.quadratic.val p.linear.val p.«constant».val x / p.denominator.val

/-- Absent endpoints denote the unbounded side of the interval. -/
def Within (lower upper : Option Breakpoint) (x : ℝ) : Prop :=
  (match lower with | none => True | some left => endpointValue left ≤ x) ∧
  (match upper with | none => True | some right => x ≤ endpointValue right)

private def integerValue (p : IntegerPolynomial) (x : ℝ) : ℝ :=
  evaluate p.quadratic.val p.linear.val p.«constant».val x

private def SignHolds (s : Sign) (x : ℝ) : Prop :=
  match s with
  | .Negative => x < 0
  | .Zero => x = 0
  | .Positive => 0 < x

theorem bind_success {α β : Type} {input : Result α} {next : α → Result β} {out : β}
    (run : (input >>= next) = ok out) : ∃ a, input = ok a ∧ next a = ok out := by
  cases input with
  | ok value => exact ⟨value, rfl, run⟩
  | fail error => simp at run
  | div => simp at run

theorem mul_value {a b c : I128} (run : I128.checked_mul a b = some c) :
    (c.val : ℝ) = a.val * (b.val : ℝ) := by
  have spec := I128.checked_mul_bv_spec a b
  change core.num.checked_mul_IScalar a b = some c at run
  rw [run] at spec
  exact_mod_cast spec.2.2.1

theorem add_value {a b c : I128} (run : I128.checked_add a b = some c) :
    (c.val : ℝ) = a.val + (b.val : ℝ) := by
  have spec := I128.checked_add_bv_spec a b
  change core.num.checked_add_IScalar a b = some c at run
  rw [run] at spec
  exact_mod_cast spec.2.2.1

theorem sub_value {a b c : I128} (run : I128.checked_sub a b = some c) :
    (c.val : ℝ) = a.val - (b.val : ℝ) := by
  have spec := I128.checked_sub_bv_spec a b
  change core.num.checked_sub_IScalar a b = some c at run
  rw [run] at spec
  exact_mod_cast spec.2.2.1

theorem signed_widen (word : I64) :
    ((IScalar.cast .I128 word).val : ℝ) = word.val := by
  exact_mod_cast IScalar.val_mod_pow_greater_numBits .I128 word (by decide)

theorem unsigned_widen (word : U64) :
    ((UScalar.hcast .I128 word).val : ℝ) = word.val := by
  have small : word.val < 2 ^ 64 := word.bv.isLt
  have bound : (word.val : ℤ) ≤ IScalar.max .I128 := by
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  have exactCast : (UScalar.hcast .I128 word).val = (word.val : ℤ) := by
    simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 word bound
  exact_mod_cast exactCast

private theorem products_difference_sound {a b c d out : I128}
    (run : products_difference a b c d = ok (some out)) :
    (out.val : ℝ) = a.val * (b.val : ℝ) - c.val * (d.val : ℝ) := by
  unfold products_difference at run
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i first hm
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i second hn
  have hd : I128.checked_sub first second = some out := Result.ok.inj run
  rw [sub_value hd, mul_value hm, mul_value hn]

private theorem discriminant_sound {a b c out : I128}
    (run : discriminant a b c = ok (some out)) : (out.val : ℝ) = delta a.val b.val c.val := by
  unfold discriminant at run
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i four hf
  rw [products_difference_sound run, mul_value hf]
  norm_num [delta]
  ring

/-- A successful endpoint check supplies the positivity needed to decode the root. -/
theorem valid_sound {endpoint : Breakpoint} (run : valid endpoint = ok (some true)) :
    EndpointValid endpoint := by
  cases endpoint with
  | Rational word =>
    simp [valid, EndpointValid, UScalar.eq_equiv] at run ⊢
    omega
  | Quadratic a b c upper =>
    by_cases ha : a ≤ 0#i64
    · simp [valid, ha] at run
    simp only [valid, ha, if_false, lift, bind_tc_ok] at run
    obtain ⟨candidate, ho, run⟩ := bind_success run
    cases candidate
    · cases run
    rename_i out
    have hpos : 0 < (out.val : ℝ) := by
      have hv : (0#i128) < out := by simpa using run
      exact_mod_cast (show 0 < out.val by simpa [IScalar.lt_equiv] using hv)
    rw [discriminant_sound ho, signed_widen, signed_widen, signed_widen] at hpos
    refine ⟨?_, hpos⟩
    exact_mod_cast (show 0 < a.val by simpa [IScalar.le_equiv] using ha)

private theorem sign_sound {word : I128} {s : Sign} (run : sign word = ok s) :
    SignHolds s word.val := by
  unfold sign at run
  split at run
  next h =>
    cases run
    change (word.val : ℝ) < 0
    exact_mod_cast (show word.val < 0 by simpa [IScalar.lt_equiv] using h)
  next h =>
    split at run
    next he => cases run; simp [SignHolds, he]
    next he =>
      cases run
      have nonneg : 0 ≤ word.val := by simpa [IScalar.lt_equiv] using h
      have nonzero : word.val ≠ 0 := by simpa [IScalar.eq_equiv] using he
      change 0 < (word.val : ℝ)
      exact_mod_cast (show 0 < word.val by omega)

private theorem sign_scaled {s : Sign} {scale x : ℝ} (hp : 0 < scale) :
    SignHolds s (scale * x) ↔ SignHolds s x := by
  cases s <;> simp [SignHolds, mul_neg_iff, mul_pos_iff_of_pos_left hp, hp,
    not_lt_of_ge hp.le, hp.ne']

private theorem signedSqrt_square {d : ℝ} (hd : 0 ≤ d) (upper : Bool) :
    signedSqrt d upper ^ 2 = d := by
  cases upper <;> simp [signedSqrt, Real.sq_sqrt hd]

private theorem root_shift {a b c : ℝ} (ha : 0 < a) (upper : Bool) :
    2 * a * rootValue a b c upper + b = signedSqrt (delta a b c) upper := by
  unfold rootValue
  field_simp [ha.ne']
  ring

private theorem complete_square (a b c x : ℝ) :
    4 * a * evaluate a b c x = (2 * a * x + b) ^ 2 - delta a b c := by
  unfold evaluate delta
  ring

private theorem root_evaluates_to_zero {a b c : ℝ} (ha : 0 < a) (hd : 0 ≤ delta a b c)
    (upper : Bool) : evaluate a b c (rootValue a b c upper) = 0 := by
  have equality := complete_square a b c (rootValue a b c upper)
  rw [root_shift ha upper, signedSqrt_square hd upper, sub_self] at equality
  exact (mul_eq_zero.mp equality).resolve_left (by positivity)

private theorem positive_word (x : I128) : (0#i128 < x) ↔ 0 < (x.val : ℝ) := by
  simp [IScalar.lt_equiv]

private theorem negative_word (x : I128) : (x < 0#i128) ↔ (x.val : ℝ) < 0 := by
  simp [IScalar.lt_equiv]

private theorem zero_word (x : I128) : (x = 0#i128) ↔ (x.val : ℝ) = 0 := by
  simp [IScalar.eq_equiv]

private theorem radical_positive_spec (l d : I128) (upper : Bool) (hd : 0 < (d.val : ℝ)) :
    radical_positive l upper = ok (decide (0 < l.val * signedSqrt d.val upper)) := by
  have hs := Real.sqrt_pos.2 hd
  cases upper <;> simp [radical_positive, signedSqrt,
    mul_pos_iff_of_pos_right hs, mul_neg_iff, hs, not_lt_of_ge hs.le]

private theorem same_sign_sum {s : Sign} {x y : ℝ} (hx : SignHolds s x) (hy : SignHolds s y) :
    SignHolds s (x + y) := by
  cases s <;> simp only [SignHolds] at * <;> linarith

private theorem opposed_sum_zero {x y : ℝ}
    (opposed : (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)) (hsq : x ^ 2 = y ^ 2) : x + y = 0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with same | negate
  · rcases opposed with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith
  · linarith

private theorem opposed_sum_larger {s : Sign} {x y : ℝ}
    (opposed : (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)) (hx : SignHolds s x)
    (hsq : y ^ 2 < x ^ 2) : SignHolds s (x + y) := by
  have order := sq_lt_sq.mp hsq
  rcases opposed with ⟨neg, pos⟩ | ⟨pos, neg⟩
  · rw [abs_of_pos pos, abs_of_neg neg] at order
    cases s <;> simp only [SignHolds] at * <;> linarith
  · rw [abs_of_neg neg, abs_of_pos pos] at order
    cases s <;> simp only [SignHolds] at * <;> linarith

private theorem surd_sign_sound {z l d : I128} {upper : Bool} {s : Sign}
    (hd : 0 < (d.val : ℝ)) (run : surd_sign z l d upper = ok (some s)) :
    SignHolds s ((z.val : ℝ) + l.val * signedSqrt d.val upper) := by
  by_cases hl : l = 0#i128
  · simp only [surd_sign, hl, if_true] at run
    obtain ⟨out, hout, hfinal⟩ := bind_success run
    cases hfinal
    simpa [hl] using sign_sound hout
  let r : ℝ := l.val * signedSqrt d.val upper
  have hroot : signedSqrt d.val upper ≠ 0 := by
    cases upper <;> simp [signedSqrt, (Real.sqrt_pos.2 hd).ne']
  have hr : r ≠ 0 := mul_ne_zero (mt (zero_word l).mpr hl) hroot
  let sRadical : Sign := if 0 < r then .Positive else .Negative
  have signedRadical : SignHolds sRadical r := by
    by_cases positive : 0 < r
    · simp [sRadical, positive, SignHolds]
    · simpa [sRadical, positive, SignHolds] using
        (lt_of_le_of_ne (le_of_not_gt positive) hr)
  have prepare : (if decide (0 < r) then ok Sign.Positive else ok Sign.Negative) =
      ok sRadical := by
    by_cases positive : 0 < r <;> simp [positive, sRadical]
  simp only [surd_sign, hl, if_false] at run
  have hrad := radical_positive_spec l d upper hd
  change radical_positive l upper = ok (decide (0 < r)) at hrad
  rw [hrad, bind_tc_ok, prepare, bind_tc_ok] at run
  change SignHolds s ((z.val : ℝ) + r)
  by_cases hz : z = 0#i128
  · simp [hz] at run
    subst s
    simpa [hz] using signedRadical
  simp only [hz, if_false, positive_word] at run
  have hz' : (z.val : ℝ) ≠ 0 := mt (zero_word z).mpr hz
  by_cases same : (0 < (z.val : ℝ)) ↔ 0 < r
  · simp [same] at run
    subst s
    apply same_sign_sum _ signedRadical
    by_cases positive : 0 < r
    · simpa [sRadical, positive, SignHolds] using same.mpr positive
    · simpa [sRadical, positive, SignHolds] using
        (lt_of_le_of_ne (le_of_not_gt (mt same.mp positive)) hz')
  split at run
  · rename_i sameDecision
    exact (same (by simpa using sameDecision)).elim
  have opposed : ((z.val : ℝ) < 0 ∧ 0 < r) ∨ (0 < (z.val : ℝ) ∧ r < 0) := by
    rcases lt_or_gt_of_ne hz' with hzNeg | hzPos <;>
      rcases lt_or_gt_of_ne hr with hrNeg | hrPos
    · exact (same ⟨fun h => (not_lt_of_gt hzNeg h).elim,
        fun h => (not_lt_of_gt hrNeg h).elim⟩).elim
    · exact Or.inl ⟨hzNeg, hrPos⟩
    · exact Or.inr ⟨hzPos, hrNeg⟩
    · exact (same ⟨fun _ => hrPos, fun _ => hzPos⟩).elim
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i zSquared hzs
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i lSquared hls
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i rSquared hrs
  have eqZ : (zSquared.val : ℝ) = (z.val : ℝ) ^ 2 := by rw [mul_value hzs, pow_two]
  have eqR : (rSquared.val : ℝ) = r ^ 2 := by
    rw [mul_value hrs, mul_value hls]
    simp only [r, mul_pow, signedSqrt_square hd.le]
    ring
  split at run
  next equal =>
    cases run
    exact opposed_sum_zero opposed (by rw [← eqZ, ← eqR, equal])
  next different =>
    split at run
    next larger =>
      obtain ⟨out, hout, hfinal⟩ := bind_success run
      cases hfinal
      refine opposed_sum_larger opposed (sign_sound hout) ?_
      rw [← eqZ, ← eqR]
      exact_mod_cast (show rSquared.val < zSquared.val from larger)
    next notLarger =>
      have hs : s = sRadical := (Option.some.inj (Result.ok.inj run)).symm
      rw [hs, add_comm]
      refine opposed_sum_larger (opposed.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm))
        signedRadical ?_
      rw [← eqZ, ← eqR]
      exact_mod_cast (show zSquared.val < rSquared.val from
        lt_of_le_of_ne (le_of_not_gt notLarger) (mt (IScalar.eq_of_val_eq) different))

private theorem rational_sign_sound {p : IntegerPolynomial} {value : Rational} {s : Sign}
    (hvalue : EndpointValid (.Rational value)) (run : rational_sign p value = ok (some s)) :
    SignHolds s (integerValue p (endpointValue (.Rational value))) := by
  have hd : 0 < (value.denominator.val : ℝ) := by
    exact_mod_cast (show 0 < value.denominator.val from hvalue)
  simp only [rational_sign, lift, bind_tc_ok] at run
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i linear hl
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i constant hc
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i squareTerm hs
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i coefficient hcoef
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i term ht
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i constantTerm hct
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i result hresult
  obtain ⟨out, hout, hfinal⟩ := bind_success run
  cases hfinal
  have equality : (result.val : ℝ) = (value.denominator.val : ℝ) ^ 2 *
      integerValue p (endpointValue (.Rational value)) := by
    simp only [add_value hresult, mul_value ht, mul_value hct, add_value hcoef, mul_value hc,
      mul_value hs, mul_value hl, signed_widen, unsigned_widen]
    simp only [endpointValue, integerValue, evaluate]
    field_simp [hd.ne']
  apply (sign_scaled (sq_pos_of_pos hd)).mp
  rw [← equality]
  exact sign_sound hout

private theorem quadratic_sign_sound {p : IntegerPolynomial} {a b c : I128} {upper : Bool}
    {s : Sign} (ha : 0 < (a.val : ℝ)) (hd : 0 < delta a.val b.val c.val)
    (run : quadratic_sign p a b c upper = ok (some s)) :
    SignHolds s (integerValue p (rootValue a.val b.val c.val upper)) := by
  unfold quadratic_sign at run
  obtain ⟨candidate, hdiscriminant, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i d
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i twiceA htwiceA
  obtain ⟨candidate, hl, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i l
  obtain ⟨candidate, hm, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i m
  obtain ⟨candidate, hz, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i z
  have hd' : 0 < (d.val : ℝ) := discriminant_sound hdiscriminant ▸ hd
  have signed := surd_sign_sound hd' run
  let x := rootValue a.val b.val c.val upper
  have hzero := root_evaluates_to_zero ha hd.le upper
  change evaluate a.val b.val c.val x = 0 at hzero
  have reduce : (a.val : ℝ) * integerValue p x = (l.val : ℝ) * x + m.val := by
    rw [products_difference_sound hl, products_difference_sound hm]
    simp only [integerValue, evaluate] at ⊢ hzero
    linear_combination (p.quadratic.val : ℝ) * hzero
  have shift := root_shift (b := (b.val : ℝ)) (c := (c.val : ℝ)) ha upper
  change 2 * (a.val : ℝ) * x + b.val = signedSqrt (delta a.val b.val c.val) upper at shift
  have equality : 2 * (a.val : ℝ) * a.val * integerValue p x =
      (z.val : ℝ) + l.val * signedSqrt d.val upper := by
    calc
      _ = 2 * (a.val : ℝ) * ((a.val : ℝ) * integerValue p x) := by ring
      _ = _ := by
        rw [reduce, products_difference_sound hz, mul_value htwiceA,
          discriminant_sound hdiscriminant]
        norm_num
        linear_combination (l.val : ℝ) * shift
  apply (sign_scaled (show 0 < 2 * (a.val : ℝ) * a.val by positivity)).mp
  rw [equality]
  exact signed

private theorem quadratic_branch_sound {p : IntegerPolynomial} {a b c : I64} {upper : Bool}
    {s : Sign} (hv : EndpointValid (.Quadratic a b c upper))
    (run : quadratic_sign p (IScalar.cast .I128 a) (IScalar.cast .I128 b)
      (IScalar.cast .I128 c) upper = ok (some s)) :
    SignHolds s (integerValue p (endpointValue (.Quadratic a b c upper))) := by
  have ha : 0 < ((IScalar.cast .I128 a).val : ℝ) := by simpa only [signed_widen] using hv.1
  have hd : 0 < delta (IScalar.cast .I128 a).val (IScalar.cast .I128 b).val
      (IScalar.cast .I128 c).val := by simpa only [signed_widen] using hv.2
  simpa only [endpointValue, signed_widen] using quadratic_sign_sound ha hd run

private theorem sign_at_sound {p : IntegerPolynomial} {endpoint : Breakpoint} {s : Sign}
    (hv : EndpointValid endpoint) (run : sign_at p endpoint = ok (some s)) :
    SignHolds s (integerValue p (endpointValue endpoint)) := by
  by_cases hq : p.quadratic = 0#i128
  · by_cases hl : p.linear = 0#i128
    · simp only [sign_at, hq, hl, if_true] at run
      obtain ⟨out, hout, hfinal⟩ := bind_success run
      cases hfinal
      simpa [integerValue, evaluate, hq, hl] using sign_sound hout
    · simp only [sign_at, hq, hl, if_true, if_false] at run
      cases endpoint with
      | Rational value => exact rational_sign_sound hv run
      | Quadratic a b c upper => exact quadratic_branch_sound hv run
  · simp only [sign_at, hq, if_false] at run
    cases endpoint with
    | Rational value => exact rational_sign_sound hv run
    | Quadratic a b c upper => exact quadratic_branch_sound hv run

private theorem nonnegative_at_sound {p : IntegerPolynomial} {endpoint : Breakpoint}
    (hv : EndpointValid endpoint) (run : nonnegative_at p endpoint = ok (some true)) :
    0 ≤ integerValue p (endpointValue endpoint) := by
  unfold nonnegative_at at run
  obtain ⟨candidate, hs, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i s
  have h := sign_at_sound hv hs
  cases s with
  | Negative => simp at run
  | Zero => exact le_of_eq h.symm
  | Positive => exact h.le

private theorem root_before_slope {a b c y : ℝ} (ha : 0 < a) (upper : Bool) :
    rootValue a b c upper < y ↔ signedSqrt (delta a b c) upper < 2 * a * y + b := by
  rw [← root_shift ha upper, add_lt_add_iff_right,
    mul_lt_mul_iff_of_pos_left (show 0 < 2 * a by positivity)]

private theorem upper_root_before {a b c y : ℝ} (ha : 0 < a) (hd : 0 < delta a b c) :
    rootValue a b c true < y ↔ 0 < 2 * a * y + b ∧ 0 < evaluate a b c y := by
  rw [root_before_slope ha true]
  change √(delta a b c) < 2 * a * y + b ↔ _
  have rootPos := Real.sqrt_pos.2 hd
  have square : (√(delta a b c)) ^ 2 < (2 * a * y + b) ^ 2 ↔ 0 < evaluate a b c y := by
    rw [Real.sq_sqrt hd.le, ← sub_pos, ← complete_square,
      mul_pos_iff_of_pos_left (show 0 < 4 * a by positivity)]
  rw [← square]
  constructor
  · intro h
    have hs := rootPos.trans h
    exact ⟨hs, (sq_lt_sq₀ rootPos.le hs.le).mpr h⟩
  · rintro ⟨hs, hsq⟩
    exact (sq_lt_sq₀ rootPos.le hs.le).mp hsq

private theorem lower_root_before {a b c y : ℝ} (ha : 0 < a) (hd : 0 < delta a b c) :
    rootValue a b c false < y ↔ 0 ≤ 2 * a * y + b ∨ evaluate a b c y < 0 := by
  rw [root_before_slope ha false]
  change -(√(delta a b c)) < 2 * a * y + b ↔ _
  have rootPos := Real.sqrt_pos.2 hd
  by_cases hs : 0 ≤ 2 * a * y + b
  · simp only [hs, true_or, iff_true]
    linarith only [rootPos, hs]
  · have nonneg : 0 ≤ -(2 * a * y + b) := neg_nonneg.mpr (le_of_not_ge hs)
    simp only [hs, false_or]
    rw [neg_lt, ← sq_lt_sq₀ nonneg rootPos.le, neg_sq, Real.sq_sqrt hd.le,
      ← sub_neg, ← complete_square, mul_neg_iff]
    have scale : 0 < 4 * a := by positivity
    simp [scale, not_lt_of_ge scale.le]

private theorem sign_positive_iff {s : Sign} {x : ℝ} (h : SignHolds s x) :
    s = .Positive ↔ 0 < x := by
  cases s <;> simp [SignHolds] at h ⊢ <;> linarith only [h]

private theorem sign_negative_iff {s : Sign} {x : ℝ} (h : SignHolds s x) :
    s = .Negative ↔ x < 0 := by
  cases s <;> simp [SignHolds] at h ⊢ <;> linarith only [h]

private theorem neg_widen (word : I64) : ∃ negated : I128,
    (-. (IScalar.cast .I128 word)) = ok negated ∧ (negated.val : ℝ) = -(word.val : ℝ) := by
  have safe : (IScalar.cast .I128 word).val ≠ IScalar.min .I128 := by
    rw [IScalar.val_mod_pow_greater_numBits .I128 word (by decide),
      IScalar.min_IScalarTy_I128_eq, I128.min_eq]
    have bound : -(2 : ℤ) ^ 63 ≤ word.val := word.hmin
    omega
  obtain ⟨out, executed, value⟩ := WP.spec_imp_exists
    (HNeg.hNeg.step (IScalar.cast .I128 word) safe)
  refine ⟨out, executed, ?_⟩
  have exactValue : out.val = -word.val := by
    simpa only [IScalar.val_mod_pow_greater_numBits .I128 word (by decide)] using value
  exact_mod_cast exactValue

private theorem plain_mul {a b c : I128} (run : a * b = ok c) :
    (c.val : ℝ) = a.val * (b.val : ℝ) := by
  have spec := IScalar.mul_equiv a b
  change IScalar.mul a b = ok c at run
  rw [run] at spec
  exact_mod_cast spec.2.2.1

/-- A successful finite comparison decides strict real ordering. -/
theorem strictly_before_exact {left right : Breakpoint} {before : Bool} (hl : EndpointValid left)
    (hr : EndpointValid right) (run : strictly_before left right = ok (some before)) :
    before = true ↔ endpointValue left < endpointValue right := by
  cases left with
  | Rational value =>
    have hp : 0 < (value.denominator.val : ℝ) := by
      exact_mod_cast (show 0 < value.denominator.val from hl)
    cases right with
    | Rational other =>
      have hq : 0 < (other.denominator.val : ℝ) := by
        exact_mod_cast (show 0 < other.denominator.val from hr)
      simp only [strictly_before, lift, bind_tc_ok] at run
      obtain ⟨lhs, leftProduct, run⟩ := bind_success run
      obtain ⟨rhs, rightProduct, run⟩ := bind_success run
      have flag : decide (lhs < rhs) = before := Option.some.inj (Result.ok.inj run)
      have compared : before = true ↔ (lhs.val : ℝ) < (rhs.val : ℝ) := by
        simp only [← flag, decide_eq_true_eq, IScalar.lt_equiv, Int.cast_lt]
      rw [compared]
      simp only [endpointValue, plain_mul leftProduct, plain_mul rightProduct,
        signed_widen, unsigned_widen]
      exact (div_lt_div_iff₀ hp hq).symm
    | Quadratic a b c upper =>
      obtain ⟨negated, hn, hnValue⟩ := neg_widen value.numerator
      simp only [strictly_before, lift, bind_tc_ok, hn] at run
      obtain ⟨candidate, ho, run⟩ := bind_success run
      cases candidate
      · cases run
      rename_i order
      let x := endpointValue (.Quadratic a b c upper)
      have signed : SignHolds order ((value.denominator.val : ℝ) * x - value.numerator.val) := by
        have zero : ((0#i128).val : ℝ) = 0 := by norm_num
        simpa only [integerValue, evaluate, zero, zero_mul, zero_add, unsigned_widen,
          hnValue, sub_eq_add_neg] using sign_at_sound hr ho
      change before = true ↔ (value.numerator.val : ℝ) / value.denominator.val < x
      rw [div_lt_iff₀ hp, mul_comm x, ← sub_pos, ← sign_positive_iff signed]
      cases order <;> cases run <;> simp
  | Quadratic a b c upper =>
    simp only [strictly_before, lift, bind_tc_ok] at run
    try simp only [lift, bind_tc_ok] at run
    split at run
    · cases run
    rename_i twiceA ht
    obtain ⟨candidate, hs, run⟩ := bind_success run
    cases candidate
    · cases run
    rename_i side
    have slope : SignHolds side (2 * (a.val : ℝ) * endpointValue right + b.val) := by
      have signed := sign_at_sound hr hs
      simpa [integerValue, evaluate, mul_value ht, signed_widen, mul_comm] using signed
    have ha := hl.1
    have hd := hl.2
    cases upper with
    | false =>
      change before = true ↔ rootValue a.val b.val c.val false < endpointValue right
      rw [lower_root_before ha hd]
      cases side <;> simp only [SignHolds] at slope
      · simp [bind_tc_ok] at run
        obtain ⟨candidate, ho, run⟩ := bind_success run
        cases candidate
        · cases run
        rename_i order
        have signed : SignHolds order (evaluate a.val b.val c.val (endpointValue right)) := by
          simpa only [integerValue, signed_widen] using sign_at_sound hr ho
        rw [or_iff_right (not_le_of_gt slope), ← sign_negative_iff signed]
        cases order <;> cases run <;> simp
      · cases run
        simp [slope]
      · cases run
        simp [slope.le]
    | true =>
      change before = true ↔ rootValue a.val b.val c.val true < endpointValue right
      rw [upper_root_before ha hd]
      cases side <;> simp only [SignHolds] at slope
      · cases run
        simp [not_lt_of_ge slope.le]
      · cases run
        simp [slope]
      · simp [bind_tc_ok] at run
        obtain ⟨candidate, ho, run⟩ := bind_success run
        cases candidate
        · cases run
        rename_i order
        have signed : SignHolds order (evaluate a.val b.val c.val (endpointValue right)) := by
          simpa only [integerValue, signed_widen] using sign_at_sound hr ho
        rw [and_iff_right slope, ← sign_positive_iff signed]
        cases order <;> cases run <;> simp

theorem strictly_before_sound {left right : Breakpoint} (hl : EndpointValid left)
    (hr : EndpointValid right) (run : strictly_before left right = ok (some true)) :
    endpointValue left < endpointValue right :=
  (strictly_before_exact hl hr run).mp rfl

private theorem difference_sound {active challenger : Polynomial} {p : IntegerPolynomial}
    (ha : 0 < active.denominator.val) (hc : 0 < challenger.denominator.val)
    (run : difference active challenger = ok (some p)) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ x, integerValue p x =
      scale * (polynomialValue challenger x - polynomialValue active x) := by
  unfold difference at run
  obtain ⟨⟨challengerScale, activeScale⟩, hscales, run⟩ := bind_success run
  simp only [lift, bind_tc_ok] at run
  obtain ⟨candidate, hq, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i quadratic
  obtain ⟨candidate, hl, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i linear
  obtain ⟨candidate, hz, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i constant
  cases run
  have ha' : 0 < (active.denominator.val : ℝ) := by exact_mod_cast ha
  have hc' : 0 < (challenger.denominator.val : ℝ) := by exact_mod_cast hc
  let f (x : ℝ) := evaluate challenger.quadratic.val challenger.linear.val challenger.«constant».val x
  let g (x : ℝ) := evaluate active.quadratic.val active.linear.val active.«constant».val x
  have equality (x : ℝ) : integerValue ⟨quadratic, linear, constant⟩ x =
      (challengerScale.val : ℝ) * f x - (activeScale.val : ℝ) * g x := by
    simp only [integerValue, f, g, evaluate, products_difference_sound hq,
      products_difference_sound hl, products_difference_sound hz, signed_widen]
    ring
  by_cases same : active.denominator = challenger.denominator
  · simp [same] at hscales
    rcases hscales with ⟨left, right⟩
    subst challengerScale
    subst activeScale
    refine ⟨active.denominator.val, ha', fun x => ?_⟩
    have one : ((1#i128).val : ℝ) = 1 := by norm_num
    rw [equality, one]
    change (1 : ℝ) * f x - (1 : ℝ) * g x =
      (active.denominator.val : ℝ) *
        (f x / challenger.denominator.val - g x / active.denominator.val)
    rw [← same]
    field_simp [ha'.ne']
  · simp [same, lift, bind_tc_ok] at hscales
    rcases hscales with ⟨left, right⟩
    subst challengerScale
    subst activeScale
    refine ⟨(active.denominator.val : ℝ) * challenger.denominator.val, mul_pos ha' hc',
      fun x => ?_⟩
    rw [equality, unsigned_widen, unsigned_widen]
    change (active.denominator.val : ℝ) * f x - (challenger.denominator.val : ℝ) * g x =
      (active.denominator.val : ℝ) * challenger.denominator.val *
        (f x / challenger.denominator.val - g x / active.denominator.val)
    field_simp [ha'.ne', hc'.ne']

private def slopeValue (p : IntegerPolynomial) (x : ℝ) : ℝ :=
  2 * (p.quadratic.val : ℝ) * x + p.linear.val

private theorem convex_left {p : IntegerPolynomial} {l x : ℝ}
    (hq : 0 ≤ (p.quadratic.val : ℝ)) (hx : l ≤ x) (hs : 0 ≤ slopeValue p l)
    (hl : 0 ≤ integerValue p l) : 0 ≤ integerValue p x := by
  have identity : integerValue p x - integerValue p l =
      (x - l) * ((p.quadratic.val : ℝ) * (x - l) + slopeValue p l) := by
    simp only [integerValue, evaluate, slopeValue]
    ring
  have gap := sub_nonneg.mpr hx
  linarith only [identity, hl, mul_nonneg gap (add_nonneg (mul_nonneg hq gap) hs)]

private theorem convex_right {p : IntegerPolynomial} {r x : ℝ}
    (hq : 0 ≤ (p.quadratic.val : ℝ)) (hx : x ≤ r) (hs : slopeValue p r ≤ 0)
    (hr : 0 ≤ integerValue p r) : 0 ≤ integerValue p x := by
  have identity : integerValue p x - integerValue p r =
      (r - x) * ((p.quadratic.val : ℝ) * (r - x) - slopeValue p r) := by
    simp only [integerValue, evaluate, slopeValue]
    ring
  have gap := sub_nonneg.mpr hx
  have inner := add_nonneg (mul_nonneg hq gap) (neg_nonneg.mpr hs)
  linarith only [identity, hr, mul_nonneg gap inner]

private theorem concave_between {p : IntegerPolynomial} {l r x : ℝ}
    (hq : (p.quadratic.val : ℝ) ≤ 0) (hxl : l ≤ x) (hxr : x ≤ r)
    (hl : 0 ≤ integerValue p l) (hr : 0 ≤ integerValue p r) : 0 ≤ integerValue p x := by
  by_cases equal : l = r
  · have hx : x = l := le_antisymm (hxr.trans_eq equal.symm) hxl
    exact hx.symm ▸ hl
  have gap : 0 < r - l := sub_pos.mpr (lt_of_le_of_ne (hxl.trans hxr) equal)
  have identity : (r - l) * integerValue p x =
      (r - x) * integerValue p l + (x - l) * integerValue p r +
        (-(p.quadratic.val : ℝ)) * (r - l) * (x - l) * (r - x) := by
    simp only [integerValue, evaluate]
    ring
  apply (mul_nonneg_iff_of_pos_left gap).mp
  rw [identity]
  have dl := sub_nonneg.mpr hxl
  have dr := sub_nonneg.mpr hxr
  exact add_nonneg (add_nonneg (mul_nonneg dr hl) (mul_nonneg dl hr))
    (mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hq) gap.le) dl) dr)

private theorem convex_vertex {p : IntegerPolynomial} {x : ℝ}
    (hq : 0 < (p.quadratic.val : ℝ))
    (hd : delta p.quadratic.val p.linear.val p.«constant».val ≤ 0) : 0 ≤ integerValue p x := by
  change 0 ≤ evaluate p.quadratic.val p.linear.val p.«constant».val x
  apply (mul_nonneg_iff_of_pos_left (show 0 < 4 * (p.quadratic.val : ℝ) by positivity)).mp
  rw [complete_square]
  exact sub_nonneg.mpr (hd.trans (sq_nonneg _))

private abbrev vertexCheck (p : IntegerPolynomial) : Result (Option Bool) := do
  let o ← discriminant p.quadratic p.linear p.«constant»
  match o with
  | none => ok none
  | some d => ok (some (d ≤ 0#i128))

private abbrev convexRightCheck (p derivative : IntegerPolynomial) (upper : Option Breakpoint) :
    Result (Option Bool) :=
  match upper with
  | none => vertexCheck p
  | some right => do
    let o ← sign_at derivative right
    match o with
    | none => ok none
    | some slope => do
      let b ← match slope with
        | .Negative => ok false
        | .Zero => ok false
        | .Positive => ok true
      if b then vertexCheck p else nonnegative_at p right

private def WithinUpper (upper : Option Breakpoint) (x : ℝ) : Prop :=
  match upper with | none => True | some r => x ≤ endpointValue r

private theorem vertex_check_sound {p : IntegerPolynomial} {x : ℝ}
    (hq : 0 < (p.quadratic.val : ℝ)) (run : vertexCheck p = ok (some true)) :
    0 ≤ integerValue p x := by
  unfold vertexCheck at run
  obtain ⟨candidate, hd, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i d
  have bound : d ≤ 0#i128 := by simpa using run
  apply convex_vertex hq
  rw [← discriminant_sound hd]
  exact_mod_cast (show d.val ≤ 0 by simpa [IScalar.le_equiv] using bound)

private theorem convex_right_check_sound {p derivative : IntegerPolynomial}
    {upper : Option Breakpoint} {x : ℝ} (hq : 0 < (p.quadratic.val : ℝ))
    (isSlope : ∀ y, integerValue derivative y = slopeValue p y)
    (validUpper : ∀ e, upper = some e → EndpointValid e)
    (withinUpper : WithinUpper upper x)
    (run : convexRightCheck p derivative upper = ok (some true)) : 0 ≤ integerValue p x := by
  cases upper with
  | none => exact vertex_check_sound hq run
  | some right =>
    change (do
      let o ← sign_at derivative right
      match o with
      | none => ok none
      | some slope => do
        let b ← match slope with
          | .Negative => ok false
          | .Zero => ok false
          | .Positive => ok true
        if b then vertexCheck p else nonnegative_at p right) = ok (some true) at run
    obtain ⟨candidate, hs, run⟩ := bind_success run
    cases candidate
    · cases run
    rename_i slope
    have hr := validUpper right rfl
    have h := sign_at_sound hr hs
    rw [isSlope] at h
    cases slope with
    | Positive => exact vertex_check_sound hq run
    | Negative => exact convex_right hq.le withinUpper h.le (nonnegative_at_sound hr run)
    | Zero => exact convex_right hq.le withinUpper h.le (nonnegative_at_sound hr run)

private theorem nonnegative_sound {p : IntegerPolynomial} {lower upper : Option Breakpoint}
    (hl : ∀ e, lower = some e → EndpointValid e) (hr : ∀ e, upper = some e → EndpointValid e)
    (run : nonnegative p lower upper = ok (some true)) {x : ℝ} (hx : Within lower upper x) :
    0 ≤ integerValue p x := by
  by_cases hq : p.quadratic = 0#i128
  · by_cases hb : p.linear = 0#i128
    · simp [nonnegative, hq, hb] at run
      simpa [integerValue, evaluate, hq, hb] using run
    by_cases hp : 0#i128 < p.linear
    · simp only [nonnegative, hq, hb, hp, if_true, if_false, bind_tc_ok] at run
      cases lower with
      | none => cases run
      | some left =>
        have hs : 0 ≤ slopeValue p (endpointValue left) := by
          simpa [slopeValue, hq] using ((positive_word p.linear).mp hp).le
        exact convex_left (by simp [hq]) hx.1 hs (nonnegative_at_sound (hl left rfl) run)
    · simp only [nonnegative, hq, hb, hp, if_true, if_false, bind_tc_ok] at run
      cases upper with
      | none => cases run
      | some right =>
        have hs : slopeValue p (endpointValue right) ≤ 0 := by
          simpa [slopeValue, hq] using (le_of_not_gt (mt (positive_word p.linear).mpr hp))
        exact convex_right (by simp [hq]) hx.2 hs (nonnegative_at_sound (hr right rfl) run)
  by_cases hneg : p.quadratic < 0#i128
  · have concave : (p.quadratic.val : ℝ) ≤ 0 := ((negative_word p.quadratic).mp hneg).le
    simp only [nonnegative, hq, hneg, if_true, if_false] at run
    cases lower with
    | none => cases run
    | some left =>
      cases upper with
      | none => cases run
      | some right =>
        obtain ⟨candidate, hg, run⟩ := bind_success run
        cases candidate
        · cases run
        rename_i good
        cases good with
        | false => cases run
        | true =>
          exact concave_between concave hx.1 hx.2 (nonnegative_at_sound (hl left rfl) hg)
            (nonnegative_at_sound (hr right rfl) run)
  have positive : 0 < (p.quadratic.val : ℝ) := lt_of_le_of_ne
    (le_of_not_gt (mt (negative_word p.quadratic).mpr hneg))
    (Ne.symm (mt (zero_word p.quadratic).mpr hq))
  simp only [nonnegative, hq, hneg, if_false] at run
  try simp only [lift, bind_tc_ok] at run
  split at run
  · cases run
  rename_i twiceA ht
  let derivative : IntegerPolynomial := ⟨0#i128, twiceA, p.linear⟩
  have isSlope (y : ℝ) : integerValue derivative y = slopeValue p y := by
    have zero : ((0#i128).val : ℝ) = 0 := by norm_num
    have two : ((2#i128).val : ℝ) = 2 := by norm_num
    simp only [integerValue, derivative, evaluate, slopeValue, mul_value ht, zero, two,
      zero_mul, zero_add]
    ring
  cases lower with
  | none => exact convex_right_check_sound positive isSlope hr hx.2 run
  | some left =>
    obtain ⟨candidate, hs, run⟩ := bind_success run
    cases candidate
    · cases run
    rename_i slope
    have he := hl left rfl
    have h := sign_at_sound he hs
    change SignHolds slope (integerValue derivative (endpointValue left)) at h
    rw [isSlope] at h
    cases slope with
    | Negative => exact convex_right_check_sound positive isSlope hr hx.2 run
    | Zero => exact convex_left positive.le hx.1 h.ge (nonnegative_at_sound he run)
    | Positive => exact convex_left positive.le hx.1 h.le (nonnegative_at_sound he run)

/-- Every point of an admitted interval is dominated by the selected branch. -/
theorem dominates_sound {active challenger : Polynomial} {lower upper : Option Breakpoint}
    (ha : 0 < active.denominator.val) (hc : 0 < challenger.denominator.val)
    (hl : ∀ e, lower = some e → EndpointValid e) (hr : ∀ e, upper = some e → EndpointValid e)
    (run : dominates active challenger lower upper = ok (some true))
    {x : ℝ} (inside : Within lower upper x) : polynomialValue active x ≤ polynomialValue challenger x := by
  unfold dominates at run
  obtain ⟨candidate, hp, run⟩ := bind_success run
  cases candidate
  · cases run
  rename_i polynomial
  obtain ⟨scale, positive, equality⟩ := difference_sound ha hc hp
  have nonneg := nonnegative_sound hl hr run inside
  rw [equality] at nonneg
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left positive).mp nonneg)

end Max.CollectiveFractureNativeInterval
