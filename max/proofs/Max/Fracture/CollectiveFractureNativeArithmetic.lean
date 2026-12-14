import Max.Fracture.CollectiveFractureNativeInterval

/-! Exact semantics of successful bounded arithmetic in the physical fracture replay. -/

namespace Max.CollectiveFracture.NativeArithmetic

open Aeneas Aeneas.Std Result
open MaxCollectiveFractureSource.collective_fracture
open MaxCollectiveFractureSource.collective_fracture.arithmetic
open Max.CollectiveFractureNativeInterval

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

def rationalValue (q : Rational) : ℚ := (q.numerator.val : ℚ) / q.denominator.val

@[simp] theorem coe_rationalValue (q : Rational) :
    (rationalValue q : ℝ) = (q.numerator.val : ℝ) / q.denominator.val := by
  simp [rationalValue]

theorem polynomialValue_coefficients (p : Polynomial) (x : ℝ) :
    polynomialValue p x = (p.quadratic.val : ℝ) / p.denominator.val * x^2 +
      (p.linear.val : ℝ) / p.denominator.val * x +
      (p.«constant».val : ℝ) / p.denominator.val := by
  change (_ * x^2 + _ * x + _) / _ = _
  ring

private theorem plain_mul {a b c : I128} (run : a * b = ok c) :
    (c.val : ℝ) = a.val * (b.val : ℝ) := by
  have spec := IScalar.mul_equiv a b
  change IScalar.mul a b = ok c at run
  rw [run] at spec
  exact_mod_cast spec.2.2.1

private theorem plain_neg {a b : I128} (run : -. a = ok b) :
    (b.val : ℝ) = -(a.val : ℝ) := by
  have spec := IScalar.tryMk_eq .I128 (-a.val)
  change IScalar.tryMk .I128 (-a.val) = ok b at run
  rw [run] at spec
  exact_mod_cast spec.1

private theorem product3_value {a b c out : I128} (run : product3 a b c = ok (some out)) :
    (out.val : ℝ) = a.val * (b.val : ℝ) * c.val := by
  simp only [product3, lift, bind_tc_ok] at run
  readChecked ab, h ← I128.checked_mul a b
  rw [mul_value (Result.ok.inj run), mul_value h]

private theorem difference_value {a b c d out : I128} (run : difference a b c d = ok (some out)) :
    (out.val : ℝ) = a.val * (b.val : ℝ) - c.val * (d.val : ℝ) := by
  simp only [difference, lift, bind_tc_ok] at run
  readChecked first, hf ← I128.checked_mul a b
  readChecked second, hs ← I128.checked_mul c d
  rw [sub_value (Result.ok.inj run), mul_value hf, mul_value hs]

private theorem fraction_sum_sound {p q r : I64} {pd qd rd : U64}
    (hp : 0 < pd.val) (hq : 0 < qd.val) (hr : 0 < rd.val)
    (run : fraction_sum_matches p pd q qd r rd = ok (some true)) :
    (r.val : ℝ) / rd.val = (p.val : ℝ) / pd.val + (q.val : ℝ) / qd.val := by
  simp only [fraction_sum_matches, lift, bind_tc_ok] at run
  obtain ⟨left, hl, run⟩ := bind_success run
  obtain ⟨right, hr', run⟩ := bind_success run
  readChecked num, hn ← I128.checked_add left right
  readChecked actual, ha ← I128.checked_mul num (UScalar.hcast .I128 rd)
  readSome claim, hc at run
  have eq : actual = claim := by simpa using run
  have cross := congrArg (fun w : I128 => (w.val : ℝ)) eq
  simp only [mul_value ha, add_value hn, plain_mul hl, plain_mul hr', product3_value hc,
    signed_widen, unsigned_widen] at cross
  field_simp
  linear_combination -cross

theorem rat_sum_matches_sound {p q r : Rational}
    (hp : 0 < p.denominator.val) (hq : 0 < q.denominator.val) (hr : 0 < r.denominator.val)
    (run : rat_sum_matches p q r = ok (some true)) :
    rationalValue r = rationalValue p + rationalValue q := by
  apply Rat.cast_injective (α := ℝ)
  simpa only [Rat.cast_add, coe_rationalValue] using fraction_sum_sound hp hq hr run

theorem sum_matches_sound {p q r : Polynomial}
    (hp : 0 < p.denominator.val) (hq : 0 < q.denominator.val) (hr : 0 < r.denominator.val)
    (run : sum_matches p q r = ok (some true)) (x : ℝ) :
    polynomialValue r x = polynomialValue p x + polynomialValue q x := by
  unfold sum_matches at run
  obtain ⟨sa, ha, run⟩ := bind_success run
  cases sa with
  | none => cases run
  | some a =>
    obtain ⟨sb, hb, run⟩ := bind_success run
    cases sb with
    | none => cases run
    | some b =>
      obtain ⟨sc, hc, run⟩ := bind_success run
      cases sc with
      | none => cases run
      | some c =>
        cases a <;> cases b <;> cases c <;> simp_all only [Bool.false_eq_true,
          ↓reduceIte, Result.ok.injEq, Option.some.injEq]
        simp only [polynomialValue_coefficients, fraction_sum_sound hp hq hr ha,
          fraction_sum_sound hp hq hr hb, fraction_sum_sound hp hq hr hc]
        ring

private theorem evaluation_numerator_value {p : Polynomial} {n d out : I128}
    (run : evaluation_numerator p n d = ok (some out)) :
    (out.val : ℝ) = p.quadratic.val * (n.val : ℝ) * n.val +
      p.linear.val * (n.val : ℝ) * d.val + p.«constant».val * (d.val : ℝ) * d.val := by
  simp only [evaluation_numerator, lift, bind_tc_ok] at run
  readSome a, ha at run
  readSome b, hb at run
  readSome c, hc at run
  readChecked ab, hab ← I128.checked_add a b
  simp only [add_value (Result.ok.inj run), add_value hab, product3_value ha, product3_value hb,
    product3_value hc, signed_widen]


/-- The minimizing coordinate of one admissible branch, using zero for a constant. -/
def scorePoint (p : Polynomial) (anchor : Option Rational) : ℚ :=
  match anchor with
  | some a => rationalValue a
  | none => -(p.linear.val : ℚ) / (2 * p.quadratic.val)

/-- The Rust polynomial validity check admits exactly these two coefficient cases. -/
def ConvexBranch (p : Polynomial) : Prop :=
  0 < p.quadratic.val ∨ (p.quadratic.val = 0 ∧ p.linear.val = 0)

private theorem score_at_anchor {p : Polynomial} {anchor claim : Rational} {out : I128}
    (hp : 0 < p.denominator.val) (ha : 0 < anchor.denominator.val)
    (hc : 0 < claim.denominator.val) (run : score_difference p (some anchor) claim = ok (some out)) :
    (out.val : ℝ) = (p.denominator.val : ℝ) * anchor.denominator.val^2 * claim.denominator.val *
       (polynomialValue p (rationalValue anchor : ℝ) - (rationalValue claim : ℝ)) := by
  simp only [score_difference, lift, bind_tc_ok] at run
  readSome num, hn at run
  readSome den, hd at run
  rw [difference_value run, evaluation_numerator_value hn, product3_value hd]
  simp only [unsigned_widen, signed_widen, coe_rationalValue, polynomialValue_coefficients]
  field_simp

/-- The signed result has the sign of the exact minimum minus the claim.
For a prescribed row, the minimum is the value at its prescribed coordinate. -/
theorem score_difference_spec {p : Polynomial} {anchor : Option Rational} {claim : Rational}
    {out : I128} (hp : 0 < p.denominator.val) (convex : ConvexBranch p)
    (ha : ∀ a, anchor = some a → 0 < a.denominator.val) (hc : 0 < claim.denominator.val)
    (run : score_difference p anchor claim = ok (some out)) :
    ∃ scale : ℝ, 0 < scale ∧ (out.val : ℝ) =
      scale * (polynomialValue p (scorePoint p anchor : ℝ) - (rationalValue claim : ℝ)) := by
  cases anchor with
  | some a =>
    have ha' := ha a rfl
    exact ⟨_, by positivity, score_at_anchor hp ha' hc run⟩
  | none =>
    by_cases zero : p.quadratic = 0#i64
    · simp only [score_difference, zero, if_true, lift, bind_tc_ok] at run
      have za : p.quadratic.val = 0 := by simp [zero]
      have zb : p.linear.val = 0 := by
        rcases convex with positive | flat
        · omega
        · exact flat.2
      refine ⟨(p.denominator.val : ℝ) * claim.denominator.val, by positivity, ?_⟩
      rw [difference_value run]
      simp only [unsigned_widen, signed_widen, coe_rationalValue, polynomialValue_coefficients, za,
        zb, Int.cast_zero, zero_div, zero_mul, zero_add]
      field_simp
    · have nz : p.quadratic.val ≠ 0 := fun h => zero (IScalar.eq_of_val_eq (by simpa using h))
      have pos : 0 < p.quadratic.val := convex.resolve_right (fun h => nz h.1)
      simp only [score_difference, zero, if_false, lift, bind_tc_ok] at run
      obtain ⟨fourA, h4, run⟩ := bind_success run
      readSome num, hn at run
      readChecked den, hd ← I128.checked_mul fourA (UScalar.hcast .I128 p.denominator)
      refine ⟨4 * (p.quadratic.val : ℝ) * p.denominator.val * claim.denominator.val,
        by positivity, ?_⟩
      rw [difference_value run, difference_value hn, mul_value hd, plain_mul h4]
      simp only [unsigned_widen, signed_widen, scorePoint, coe_rationalValue,
        polynomialValue_coefficients, Rat.cast_div, Rat.cast_neg, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_ofNat]
      norm_num
      field_simp
      ring

theorem scorePoint_le {p : Polynomial} (hp : 0 < p.denominator.val) (convex : ConvexBranch p)
    (x : ℝ) : polynomialValue p (scorePoint p none : ℝ) ≤ polynomialValue p x := by
  rcases convex with pos | ⟨za, zb⟩
  · have den : 0 < (p.denominator.val : ℝ) := by exact_mod_cast hp
    have qa : 0 < (p.quadratic.val : ℝ) := by exact_mod_cast pos
    have identity : polynomialValue p x - polynomialValue p (scorePoint p none : ℝ) =
        (2 * p.quadratic.val * x + p.linear.val)^2 /
          (4 * (p.quadratic.val : ℝ) * p.denominator.val) := by
      simp only [scorePoint, polynomialValue_coefficients, Rat.cast_div, Rat.cast_neg,
        Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat]
      field_simp
      ring
    exact sub_nonneg.mp (identity.trans_ge (by positivity))
  · simp [polynomialValue_coefficients, za, zb]

theorem score_difference_lower {p : Polynomial} {anchor : Option Rational} {claim : Rational}
    {out : I128} (hp : 0 < p.denominator.val) (convex : ConvexBranch p)
    (ha : ∀ a, anchor = some a → 0 < a.denominator.val) (hc : 0 < claim.denominator.val)
    (run : score_difference p anchor claim = ok (some out)) (nonnegative : 0 ≤ out.val)
    (x : ℝ) (prescribed : ∀ a, anchor = some a → x = (rationalValue a : ℝ)) :
    (rationalValue claim : ℝ) ≤ polynomialValue p x := by
  obtain ⟨scale, positive, equation⟩ := score_difference_spec hp convex ha hc run
  have hn : 0 ≤ (out.val : ℝ) := by exact_mod_cast nonnegative
  rw [equation] at hn
  have lower := sub_nonneg.mp (nonneg_of_mul_nonneg_right hn positive)
  cases anchor with
  | none => exact lower.trans (scorePoint_le hp convex x)
  | some a => simpa only [scorePoint, prescribed a rfl] using lower

theorem score_difference_attained {p : Polynomial} {anchor : Option Rational} {claim : Rational}
    {out : I128} (hp : 0 < p.denominator.val) (convex : ConvexBranch p)
    (ha : ∀ a, anchor = some a → 0 < a.denominator.val) (hc : 0 < claim.denominator.val)
    (run : score_difference p anchor claim = ok (some out)) (zero : out.val = 0) :
    ∃ x : ℚ, (∀ a, anchor = some a → x = rationalValue a) ∧
      polynomialValue p (x : ℝ) = (rationalValue claim : ℝ) := by
  obtain ⟨scale, positive, eq⟩ := score_difference_spec hp convex ha hc run
  refine ⟨scorePoint p anchor, ?_, ?_⟩
  · rintro a rfl
    rfl
  · rw [zero, Int.cast_zero] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left positive.ne')


theorem cap_matches_sound {cap : Polynomial} {charge minimum : Rational}
    (hp : 0 < cap.denominator.val) (hc : 0 < charge.denominator.val)
    (hm : 0 < minimum.denominator.val) (run : cap_matches cap charge minimum = ok (some true))
    (x : ℝ) : polynomialValue cap x = (rationalValue charge : ℝ) + (rationalValue minimum : ℝ) := by
  unfold cap_matches at run
  split at run <;> try cases run
  rename_i qa
  split at run <;> try cases run
  rename_i qb
  have za : cap.quadratic.val = 0 := by simpa using qa
  have zb : cap.linear.val = 0 := by simpa using qb
  have e := congrArg (fun q : ℚ => (q : ℝ)) (rat_sum_matches_sound hc hm hp run)
  simpa [polynomialValue_coefficients, za, zb, rationalValue] using e

theorem anchor_matches_sound {anchor spring minimum : Rational} {r : Polynomial}
    (ha : 0 < anchor.denominator.val) (hk : 0 < spring.denominator.val)
    (hm : 0 < minimum.denominator.val) (hr : 0 < r.denominator.val)
    (run : anchor_matches anchor spring minimum r = ok (some true)) (x : ℝ) :
    polynomialValue r x = (rationalValue minimum : ℝ) +
      (rationalValue spring : ℝ) * (x - (rationalValue anchor : ℝ))^2/2 := by
  simp only [anchor_matches, lift, bind_tc_ok] at run
  obtain ⟨twoA, h2, run⟩ := bind_success run
  readSome square, hs at run
  readSome left, hl at run
  obtain ⟨negK, hk', run⟩ := bind_success run
  readSome right, hh at run
  readSome value, hv at run
  split at run <;> try cases run
  rename_i sz
  split at run <;> try cases run
  rename_i equal
  have vz : value = 0#i128 := by simpa using run
  have sa := congrArg (fun w : I128 => (w.val : ℝ)) sz
  have sb := congrArg (fun w : I128 => (w.val : ℝ)) equal
  simp only [difference_value hs, plain_mul h2, signed_widen, unsigned_widen] at sa
  simp only [product3_value hl, product3_value hh, plain_neg hk', signed_widen, unsigned_widen] at sb
  norm_num at sa
  have sc := score_at_anchor hr ha hm hv
  rw [vz] at sc
  have positive : 0 < (r.denominator.val : ℝ) * anchor.denominator.val^2 * minimum.denominator.val :=
    by positivity
  have wordZero : ((0#i128).val : ℝ) = 0 := by norm_num
  rw [wordZero] at sc
  have baseline := sub_eq_zero.mp ((mul_eq_zero.mp sc.symm).resolve_left positive.ne')
  have sqCoeff : (r.quadratic.val : ℝ) / r.denominator.val = (rationalValue spring : ℝ) / 2 := by
    rw [coe_rationalValue]
    field_simp
    linear_combination sa
  have linCoeff : (r.linear.val : ℝ) / r.denominator.val =
      -(rationalValue spring : ℝ) * (rationalValue anchor : ℝ) := by
    simp only [coe_rationalValue]
    field_simp
    linear_combination sb
  rw [← baseline]
  simp only [polynomialValue_coefficients, sqCoeff, linCoeff]
  ring


private theorem retain_equations {p r : Polynomial} {spring : Rational}
    (run : retain_matches p spring r = ok (some true)) :
    ∃ m : ℝ, m = 2 * (p.quadratic.val : ℝ) * spring.denominator.val +
        spring.numerator.val * (p.denominator.val : ℝ) ∧
      r.quadratic.val * m = spring.numerator.val * (p.quadratic.val : ℝ) * r.denominator.val ∧
      r.linear.val * m = spring.numerator.val * (p.linear.val : ℝ) * r.denominator.val ∧
      (2 * p.«constant».val * m -
        (p.linear.val : ℝ) * p.linear.val * spring.denominator.val) * r.denominator.val =
        (r.«constant».val : ℝ) * (2 * (p.denominator.val : ℝ)) * m := by
  simp only [retain_matches, lift, bind_tc_ok] at run
  obtain ⟨twoA, h2a, run⟩ := bind_success run
  readChecked elastic, he ← I128.checked_mul twoA (UScalar.hcast .I128 spring.denominator)
  obtain ⟨physical, hp, run⟩ := bind_success run
  readChecked m, hm ← I128.checked_add elastic physical
  obtain ⟨ka, hka, run⟩ := bind_success run
  readSome qa, hqa at run
  obtain ⟨kb, hkb, run⟩ := bind_success run
  readSome qb, hqb at run
  obtain ⟨bb, hbb, run⟩ := bind_success run
  readChecked square, hs ← I128.checked_mul bb (UScalar.hcast .I128 spring.denominator)
  obtain ⟨twoC, h2c, run⟩ := bind_success run
  readChecked cm, hcm ← I128.checked_mul twoC m
  readChecked constantNum, hcn ← I128.checked_sub cm square
  readChecked actual, hac ← I128.checked_mul constantNum (UScalar.hcast .I128 r.denominator)
  obtain ⟨twoPd, h2pd, run⟩ := bind_success run
  readSome claim, hclaim at run
  split at run <;> try cases run
  rename_i sqZero
  split at run <;> try cases run
  rename_i linZero
  have eq : actual = claim := by simpa using run
  have sq : (qa.val : ℝ) = 0 := by rw [sqZero]; norm_num
  have lin : (qb.val : ℝ) = 0 := by rw [linZero]; norm_num
  have constEq := congrArg (fun w : I128 => (w.val : ℝ)) eq
  simp only [difference_value hqa, plain_mul hka, signed_widen, unsigned_widen] at sq
  simp only [difference_value hqb, plain_mul hkb, signed_widen, unsigned_widen] at lin
  simp only [mul_value hac, sub_value hcn, mul_value hcm, mul_value hs, plain_mul hbb,
    plain_mul h2c, product3_value hclaim, plain_mul h2pd, signed_widen, unsigned_widen] at constEq
  refine ⟨m.val, ?_, sub_eq_zero.mp sq, sub_eq_zero.mp lin, ?_⟩
  · simp only [add_value hm, mul_value he, plain_mul hp, plain_mul h2a, signed_widen, unsigned_widen]
    norm_num
  · norm_num at constEq
    exact constEq

/-- Successful retained coefficients attain the finite-spring infimum on the real line. -/
theorem retain_matches_sound {p r : Polynomial} {spring : Rational}
    (hp : 0 < p.denominator.val) (ha : 0 ≤ p.quadratic.val) (hr : 0 < r.denominator.val)
    (hk : 0 < spring.numerator.val) (hd : 0 < spring.denominator.val)
    (run : retain_matches p spring r = ok (some true)) (x : ℝ) :
    (∀ y : ℝ, polynomialValue r x ≤
      polynomialValue p y + (rationalValue spring : ℝ) * (x-y)^2/2) ∧
    ∃ y : ℝ, polynomialValue r x =
      polynomialValue p y + (rationalValue spring : ℝ) * (x-y)^2/2 := by
  obtain ⟨m, hm, qa, qb, qc⟩ := retain_equations run
  have pos : 0 < m := by rw [hm]; positivity
  have ca : (r.quadratic.val : ℝ) / r.denominator.val =
      spring.numerator.val * (p.quadratic.val : ℝ) / m := by
    field_simp
    linear_combination qa
  have cb : (r.linear.val : ℝ) / r.denominator.val =
      spring.numerator.val * (p.linear.val : ℝ) / m := by
    field_simp
    linear_combination qb
  have cc : (r.«constant».val : ℝ) / r.denominator.val =
      (2 * p.«constant».val * m - (p.linear.val : ℝ)^2 * spring.denominator.val) /
        (2 * (p.denominator.val : ℝ) * m) := by
    field_simp
    linear_combination -qc
  let yMin : ℝ := (spring.numerator.val * (p.denominator.val : ℝ) * x -
    p.linear.val * (spring.denominator.val : ℝ)) / m
  have square (y : ℝ) : polynomialValue p y + (rationalValue spring : ℝ) * (x-y)^2/2 =
      polynomialValue r x + m / (2 * (p.denominator.val : ℝ) * spring.denominator.val) *
        (y-yMin)^2 := by
    simp only [polynomialValue_coefficients, coe_rationalValue, ca, cb, cc, yMin]
    field_simp
    rw [hm]
    ring
  refine ⟨fun y => ?_, yMin, ?_⟩
  · rw [square]
    exact le_add_of_nonneg_right (by positivity)
  · rw [square yMin]
    simp

end Max.CollectiveFracture.NativeArithmetic
