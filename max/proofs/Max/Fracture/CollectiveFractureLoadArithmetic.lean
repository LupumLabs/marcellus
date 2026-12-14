import Max.Fracture.CollectiveFractureNativeArithmetic

/-! Rational semantics of the checked arithmetic used by the affine load verifier. -/

namespace Max.CollectiveFracture.LoadArithmetic

open Aeneas Aeneas.Std Result
open MaxCollectiveFractureSource.collective_fracture
open MaxCollectiveFractureSource.fracture_load_interval
open MaxCollectiveFractureSource.fracture_load_interval.arithmetic
open Max.CollectiveFractureNativeInterval
open Max.CollectiveFracture.NativeArithmetic

set_option autoImplicit false

local macro "readChecked " v:ident ", " eq:ident " ← " op:term : tactic =>
  `(tactic| (generalize $eq : $op = checked at *
             rcases checked with _ | $v
             · simp_all only [Result.ok.injEq, reduceCtorEq]
             dsimp only at *))

local macro "readSome " v:ident ", " eq:ident " at " h:ident : tactic =>
  `(tactic| (obtain ⟨opt, $eq, $h⟩ := bind_success $h
             rcases opt with _ | $v
             · simp_all only [Result.ok.injEq, reduceCtorEq]
             dsimp only at *))

private theorem plain_product {a b c : I128} (run : a * b = ok c) :
    (c.val : ℚ) = a.val * (b.val : ℚ) := by
  have spec := IScalar.mul_equiv a b
  change IScalar.mul a b = ok c at run
  rw [run] at spec
  exact_mod_cast spec.2.2.1

private theorem signed (w : I64) : ((IScalar.cast .I128 w).val : ℚ) = w.val := by
  exact_mod_cast signed_widen w

private theorem unsigned (w : U64) : ((UScalar.hcast .I128 w).val : ℚ) = w.val := by
  exact_mod_cast unsigned_widen w

private theorem checked_mul {a b c : I128} (run : I128.checked_mul a b = some c) :
    (c.val : ℚ) = a.val * (b.val : ℚ) := by exact_mod_cast mul_value run

private theorem checked_add {a b c : I128} (run : I128.checked_add a b = some c) :
    (c.val : ℚ) = a.val + (b.val : ℚ) := by exact_mod_cast add_value run

private theorem checked_sub {a b c : I128} (run : I128.checked_sub a b = some c) :
    (c.val : ℚ) = a.val - (b.val : ℚ) := by exact_mod_cast sub_value run

theorem word_equal_sound {l r : Rational} (hl : 0 < l.denominator.val) (hr : 0 < r.denominator.val)
    (run : word_equal l r = ok true) : rationalValue l = rationalValue r := by
  simp only [word_equal, lift, bind_tc_ok] at run
  obtain ⟨a, ha, run⟩ := bind_success run
  obtain ⟨b, hb, run⟩ := bind_success run
  have eq : a = b := by simpa using run
  have cross := congrArg (fun w : I128 => (w.val : ℚ)) eq
  simp only [plain_product ha, plain_product hb, signed, unsigned] at cross
  exact (div_eq_div_iff (show (l.denominator.val : ℚ) ≠ 0 by exact_mod_cast hl.ne')
    (show (r.denominator.val : ℚ) ≠ 0 by exact_mod_cast hr.ne')).mpr cross

theorem word_at_most_sound {l r : Rational} (hl : 0 < l.denominator.val)
    (hr : 0 < r.denominator.val) (run : word_at_most l r = ok true) :
    rationalValue l ≤ rationalValue r := by
  simp only [word_at_most, lift, bind_tc_ok] at run
  obtain ⟨a, ha, run⟩ := bind_success run
  obtain ⟨b, hb, run⟩ := bind_success run
  have cmp : a.val ≤ b.val := by simpa [IScalar.le_equiv] using run
  have cross : (a.val : ℚ) ≤ b.val := by exact_mod_cast cmp
  simp only [plain_product ha, plain_product hb, signed, unsigned] at cross
  exact (div_le_div_iff₀ (show (0 : ℚ) < l.denominator.val by exact_mod_cast hl)
    (show (0 : ℚ) < r.denominator.val by exact_mod_cast hr)).mpr cross

private structure Encodes (f : Fraction) (x : ℚ) : Prop where
  positive : (0 : ℚ) < f.denominator.val
  numerator : (f.numerator.val : ℚ) = x * f.denominator.val

private def wideWord (w : Rational) : Fraction :=
  ⟨IScalar.cast .I128 w.numerator, UScalar.hcast .I128 w.denominator⟩

private theorem from_word_eq (w : Rational) : from_word w = ok (wideWord w) := rfl

private theorem word_encodes {w : Rational} (hd : 0 < w.denominator.val) :
    Encodes (wideWord w) (rationalValue w) := by
  have pos : (0 : ℚ) < w.denominator.val := by exact_mod_cast hd
  constructor
  · simpa only [wideWord, unsigned] using pos
  · simp only [wideWord, rationalValue, signed, unsigned]
    exact (div_mul_cancel₀ _ pos.ne').symm

private theorem cross_sound {l r : Fraction} {a b : I128}
    (run : cross_products l r = ok (some (a, b))) :
    (a.val : ℚ) = l.numerator.val * (r.denominator.val : ℚ) ∧
      (b.val : ℚ) = r.numerator.val * (l.denominator.val : ℚ) := by
  simp only [cross_products, lift, bind_tc_ok] at run
  readChecked p, hp ← I128.checked_mul l.numerator r.denominator
  readChecked q, hq ← I128.checked_mul r.numerator l.denominator
  cases run
  exact ⟨checked_mul hp, checked_mul hq⟩

private theorem add_sound {l r out : Fraction} {x y : ℚ} (hl : Encodes l x) (hr : Encodes r y)
    (run : add l r = ok (some out)) : Encodes out (x + y) := by
  unfold add at run
  readSome pair, hc at run
  rcases pair with ⟨a, b⟩
  change (match I128.checked_add a b with
    | none => ok none
    | some n => match I128.checked_mul l.denominator r.denominator with
      | none => ok none
      | some d => ok (some (⟨n, d⟩ : Fraction))) = ok (some out) at run
  readChecked num, hn ← I128.checked_add a b
  readChecked den, hd ← I128.checked_mul l.denominator r.denominator
  cases run
  obtain ⟨ha, hb⟩ := cross_sound hc
  refine ⟨(checked_mul hd).symm ▸ mul_pos hl.positive hr.positive, ?_⟩
  change (num.val : ℚ) = (x + y) * (den.val : ℚ)
  rw [checked_add hn, checked_mul hd, ha, hb, hl.numerator, hr.numerator]
  ring

private theorem sub_sound {l r out : Fraction} {x y : ℚ} (hl : Encodes l x) (hr : Encodes r y)
    (run : sub l r = ok (some out)) : Encodes out (x - y) := by
  unfold sub at run
  readSome pair, hc at run
  rcases pair with ⟨a, b⟩
  change (match I128.checked_sub a b with
    | none => ok none
    | some n => match I128.checked_mul l.denominator r.denominator with
      | none => ok none
      | some d => ok (some (⟨n, d⟩ : Fraction))) = ok (some out) at run
  readChecked num, hn ← I128.checked_sub a b
  readChecked den, hd ← I128.checked_mul l.denominator r.denominator
  cases run
  obtain ⟨ha, hb⟩ := cross_sound hc
  refine ⟨(checked_mul hd).symm ▸ mul_pos hl.positive hr.positive, ?_⟩
  change (num.val : ℚ) = (x - y) * (den.val : ℚ)
  rw [checked_sub hn, checked_mul hd, ha, hb, hl.numerator, hr.numerator]
  ring

private theorem mul_sound {l r out : Fraction} {x y : ℚ} (hl : Encodes l x) (hr : Encodes r y)
    (run : mul l r = ok (some out)) : Encodes out (x * y) := by
  simp only [mul, lift, bind_tc_ok] at run
  readChecked num, hn ← I128.checked_mul l.numerator r.numerator
  readChecked den, hd ← I128.checked_mul l.denominator r.denominator
  cases run
  refine ⟨(checked_mul hd).symm ▸ mul_pos hl.positive hr.positive, ?_⟩
  change (num.val : ℚ) = (x * y) * (den.val : ℚ)
  rw [checked_mul hn, checked_mul hd, hl.numerator, hr.numerator]
  ring

private theorem equal_sound {l r : Fraction} {x y : ℚ} (hl : Encodes l x) (hr : Encodes r y)
    (run : equal l r = ok (some true)) : x = y := by
  unfold equal at run
  readSome pair, hc at run
  rcases pair with ⟨a, b⟩
  have eq : a = b := by simpa using run
  have cross := congrArg (fun w : I128 => (w.val : ℚ)) eq
  obtain ⟨ha, hb⟩ := cross_sound hc
  simp only [ha, hb, hl.numerator, hr.numerator] at cross
  apply mul_right_cancel₀ (mul_pos hl.positive hr.positive).ne'
  linear_combination cross

private theorem at_most_sound {l r : Fraction} {x y : ℚ} (hl : Encodes l x) (hr : Encodes r y)
    (run : at_most l r = ok (some true)) : x ≤ y := by
  unfold at_most at run
  readSome pair, hc at run
  rcases pair with ⟨a, b⟩
  have cmp : a.val ≤ b.val := by simpa [IScalar.le_equiv] using run
  have cross : (a.val : ℚ) ≤ b.val := by exact_mod_cast cmp
  obtain ⟨ha, hb⟩ := cross_sound hc
  rw [ha, hb, hl.numerator, hr.numerator] at cross
  apply (mul_le_mul_iff_of_pos_right (mul_pos hl.positive hr.positive)).mp
  linarith only [cross]

private theorem bool_some {op : Result Bool}
    (run : (do let b ← op; ok (some b)) = ok (some true)) : op = ok true := by
  obtain ⟨b, hb, out⟩ := bind_success run
  cases out
  exact hb

private theorem zero_value {w : Rational} (h : w.numerator = 0#i64) :
    rationalValue w = 0 := by simp [rationalValue, h]

private theorem one_positive : 0 < ONE.denominator.val := by decide +kernel

private theorem one_value : rationalValue ONE = 1 := by
  norm_num [rationalValue, ONE]

private theorem half_encodes : Encodes HALF (1 / 2) := by
  constructor <;> norm_num [HALF]

theorem shift_matches_sound {base parameter delta observed : Rational}
    (hb : 0 < base.denominator.val) (hp : 0 < parameter.denominator.val)
    (hd : 0 < delta.denominator.val) (ho : 0 < observed.denominator.val)
    (run : shift_matches base parameter delta observed = ok (some true)) :
    rationalValue observed = rationalValue base + rationalValue parameter * rationalValue delta := by
  unfold shift_matches at run
  by_cases pzero : parameter.numerator = 0#i64
  · simp only [pzero, if_true] at run
    rw [zero_value pzero, zero_mul, add_zero]
    exact (word_equal_sound hb ho (bool_some run)).symm
  by_cases dzero : delta.numerator = 0#i64
  · simp only [pzero, dzero, if_false, if_true] at run
    rw [zero_value dzero, mul_zero, add_zero]
    exact (word_equal_sound hb ho (bool_some run)).symm
  simp only [pzero, dzero, if_false] at run
  obtain ⟨flag, cmp, run⟩ := bind_success run
  obtain ⟨p, pick, run⟩ := bind_success run
  have selected : 0 < p.denominator.val ∧ rationalValue p = rationalValue parameter := by
    cases flag with
    | false => cases pick; exact ⟨hp, rfl⟩
    | true => cases pick; exact ⟨one_positive, (word_equal_sound hp one_positive cmp).symm⟩
  simp only [from_word_eq, bind_tc_ok] at run
  readSome shift, hs at run
  readSome expected, he at run
  have term := mul_sound (word_encodes selected.1) (word_encodes hd) hs
  have total := add_sound (word_encodes hb) term he
  simpa only [selected.2] using (equal_sound total (word_encodes ho) run).symm

theorem elastic_le_prefix_sound {stiffness child parent previous next : Rational}
    (hk : 0 < stiffness.denominator.val) (hc : 0 < child.denominator.val)
    (hp : 0 < parent.denominator.val) (hv : 0 < previous.denominator.val)
    (hn : 0 < next.denominator.val)
    (run : elastic_le_prefix stiffness child parent previous next = ok (some true)) :
    rationalValue previous + rationalValue stiffness *
      (rationalValue child - rationalValue parent)^2 / 2 ≤ rationalValue next := by
  unfold elastic_le_prefix at run
  obtain ⟨flag, cmp, run⟩ := bind_success run
  cases flag with
  | true =>
    have same := word_equal_sound hc hp cmp
    simpa [same] using word_at_most_sound hv hn (bool_some run)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, from_word_eq, bind_tc_ok] at run
    readSome drop, hd at run
    readSome square, hs at run
    readSome weighted, hw at run
    readSome elastic, he at run
    readSome required, hq at run
    have difference := sub_sound (word_encodes hc) (word_encodes hp) hd
    have squared := mul_sound difference difference hs
    have work := mul_sound (mul_sound (word_encodes hk) squared hw) half_encodes he
    have cmp := at_most_sound (add_sound (word_encodes hv) work hq) (word_encodes hn) run
    linarith only [cmp]

theorem lower_le_secant_sound {t left right upper claim : Rational}
    (ht : 0 < t.denominator.val) (hl : 0 < left.denominator.val)
    (hr : 0 < right.denominator.val) (hu : 0 < upper.denominator.val)
    (hc : 0 < claim.denominator.val)
    (run : lower_le_secant t left right upper claim = ok (some true)) :
    rationalValue claim ≤ (1 - rationalValue t) * rationalValue left +
      rationalValue t * rationalValue right -
      rationalValue t * (1 - rationalValue t) * rationalValue upper := by
  unfold lower_le_secant at run
  by_cases zero : t.numerator = 0#i64
  · simp only [zero, if_true] at run
    simpa [zero_value zero] using word_at_most_sound hc hl (bool_some run)
  simp only [zero, if_false] at run
  obtain ⟨flag, cmp, run⟩ := bind_success run
  cases flag with
  | true =>
    have one : rationalValue t = 1 := (word_equal_sound ht one_positive cmp).trans one_value
    simpa [one] using word_at_most_sound hc hr (bool_some run)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, from_word_eq, bind_tc_ok] at run
    readSome remaining, remRun at run
    readSome loss, lossRun at run
    readSome change, changeRun at run
    readSome corrected, correctedRun at run
    readSome bound, boundRun at run
    readSome changeClaim, claimRun at run
    have complement := sub_sound (word_encodes one_positive) (word_encodes ht) remRun
    have penalty := mul_sound complement (word_encodes hu) lossRun
    have difference := sub_sound (word_encodes hr) (word_encodes hl) changeRun
    have increment := mul_sound (word_encodes ht) (sub_sound difference penalty correctedRun) boundRun
    have result := at_most_sound (sub_sound (word_encodes hc) (word_encodes hl) claimRun) increment run
    rw [one_value] at result
    linarith only [result]

end Max.CollectiveFracture.LoadArithmetic
