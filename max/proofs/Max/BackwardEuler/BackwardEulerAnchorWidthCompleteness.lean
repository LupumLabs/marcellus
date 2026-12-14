import Max.BackwardEuler.BackwardEulerAnchorArithmetic

/-! Width conditions for the checked fraction operations used by anchor replay. -/

namespace Max.BackwardEulerAnchorWidthCompleteness

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerAnchorArithmetic

set_option autoImplicit false

/-- Both products after cross-cancellation fit in a word. -/
def MulFits (x y : Fraction) : Prop :=
  let left := Nat.gcd x.numerator.val y.denominator.val
  let right := Nat.gcd y.numerator.val x.denominator.val
  (x.numerator.val / left) * (y.numerator.val / right) ≤ U128.max ∧
    (x.denominator.val / right) * (y.denominator.val / left) ≤ U128.max

/-- Both scaled numerators, their checked combination, and the denominator after
cancelling a factor of the shared GCD fit in a word. -/
def CombineFits (x y : Fraction) (subtract : Bool) : Prop :=
  let common := Nat.gcd x.denominator.val y.denominator.val
  let left := x.numerator.val * (y.denominator.val / common)
  let right := y.numerator.val * (x.denominator.val / common)
  let numerator := if subtract then left - right else left + right
  left ≤ U128.max ∧ right ≤ U128.max ∧
    ((if subtract then right ≤ left else True) ∧ numerator ≤ U128.max) ∧
    (x.denominator.val / common) * (y.denominator.val / Nat.gcd numerator common) ≤ U128.max

private theorem divide (a : U128) {b : U128} (positive : 0 < b.val) :
    ∃ q : U128, a / b = ok q ∧ q.val = a.val / b.val :=
  spec_imp_exists (U128.div_spec a positive.ne')

private theorem mul_checked {x y : Fraction} (hx : fractionValid x) (hy : fractionValid y) :
    (∃ out, Fraction.mul x y = ok out) ∧
      ((∃ out, Fraction.mul x y = ok (some out)) ↔ MulFits x y) := by
  obtain ⟨l, lRun, lValue⟩ := gcd_spec x.numerator y.denominator
  obtain ⟨r, rRun, rValue⟩ := gcd_spec y.numerator x.denominator
  have hl : 0 < l.val := lValue ▸ Nat.gcd_pos_of_pos_right _ hy
  have hr : 0 < r.val := rValue ▸ Nat.gcd_pos_of_pos_right _ hx
  obtain ⟨xn, xnRun, xnValue⟩ := divide x.numerator hl
  obtain ⟨yn, ynRun, ynValue⟩ := divide y.numerator hr
  obtain ⟨xd, xdRun, xdValue⟩ := divide x.denominator hr
  obtain ⟨yd, ydRun, ydValue⟩ := divide y.denominator hl
  simp only [MulFits, ← lValue, ← rValue, ← xnValue, ← ynValue, ← xdValue, ← ydValue,
    Fraction.mul, lRun, rRun, xnRun, ynRun, lift, bind_tc_ok]
  have numeratorCheck := U128.checked_mul_bv_spec xn yn
  cases nRun : U128.checked_mul xn yn with
  | none =>
    rw [nRun] at numeratorCheck
    exact ⟨⟨none, rfl⟩, by simp [not_le.mpr numeratorCheck]⟩
  | some numerator =>
    rw [nRun] at numeratorCheck
    have denominatorCheck := U128.checked_mul_bv_spec xd yd
    simp only [xdRun, ydRun, bind_tc_ok]
    cases dRun : U128.checked_mul xd yd with
    | none =>
      rw [dRun] at denominatorCheck
      exact ⟨⟨none, rfl⟩, by simp [not_le.mpr denominatorCheck]⟩
    | some denominator =>
      rw [dRun] at denominatorCheck
      exact ⟨⟨some ⟨numerator, denominator⟩, rfl⟩, by simp [numeratorCheck.1, denominatorCheck.1]⟩

/-- The extracted product succeeds exactly when its cross-cancelled words fit. -/
theorem mul_success_iff {x y : Fraction} (hx : fractionValid x) (hy : fractionValid y) :
    (∃ out, Fraction.mul x y = ok (some out)) ↔ MulFits x y :=
  (mul_checked hx hy).2

/-- Magnitude overflow returns the native checked refusal. -/
theorem mul_returns {x y : Fraction} (hx : fractionValid x) (hy : fractionValid y) :
    ∃ out, Fraction.mul x y = ok out :=
  (mul_checked hx hy).1

private theorem cancel_gcd (n d : ℕ) (hd : 0 < d) :
    let g := Nat.gcd n d
    ((n / g : ℕ) : ℚ) / ((d / g : ℕ) : ℚ) = (n : ℚ) / d := by
  have hg : (Nat.gcd n d : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right n hd).ne'
  dsimp only
  rw [Rat.natCast_div _ _ (Nat.gcd_dvd_left n d), Rat.natCast_div _ _ (Nat.gcd_dvd_right n d)]
  exact div_div_div_cancel_right₀ hg _ _

/-- For reduced input fractions, cross-cancellation produces the reduced rational product. -/
theorem mul_success_iff_reduced {x y : Fraction} (hx : fractionValid x) (hy : fractionValid y)
    (xReduced : Nat.Coprime x.numerator.val x.denominator.val)
    (yReduced : Nat.Coprime y.numerator.val y.denominator.val) :
    let product := fractionValue x * fractionValue y
    (∃ out, Fraction.mul x y = ok (some out)) ↔
      product.num.natAbs ≤ U128.max ∧ product.den ≤ U128.max := by
  let l := Nat.gcd x.numerator.val y.denominator.val
  let r := Nat.gcd y.numerator.val x.denominator.val
  let xn := x.numerator.val / l
  let yd := y.denominator.val / l
  let yn := y.numerator.val / r
  let xd := x.denominator.val / r
  let n := xn * yn
  let d := xd * yd
  have hl : 0 < l := Nat.gcd_pos_of_pos_right _ hy
  have hr : 0 < r := Nat.gcd_pos_of_pos_right _ hx
  have lCross : Nat.Coprime xn yd := Nat.coprime_div_gcd_div_gcd hl
  have rCross : Nat.Coprime yn xd := Nat.coprime_div_gcd_div_gcd hr
  have xSame : Nat.Coprime xn xd := xReduced.of_dvd
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  have ySame : Nat.Coprime yn yd := yReduced.of_dvd
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  have reduced : Nat.Coprime n d := (xSame.mul_right lCross).mul_left (rCross.mul_right ySame)
  have xdPos : 0 < xd := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_right _ _)) hr
  have ydPos : 0 < yd := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right _ _)) hl
  have dPos : 0 < d := Nat.mul_pos xdPos ydPos
  have value : (n : ℚ) / d = fractionValue x * fractionValue y := by
    calc
      _ = (xn : ℚ) / yd * ((yn : ℚ) / xd) := by
        rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_comm yd xd]
      _ = _ := by
        change (((x.numerator.val / l : ℕ) : ℚ) / (y.denominator.val / l : ℕ)) *
          (((y.numerator.val / r : ℕ) : ℚ) / (x.denominator.val / r : ℕ)) = _
        rw [cancel_gcd _ _ hy, cancel_gcd _ _ hx]
        simp only [fractionValue, div_mul_div_comm,
          mul_comm (y.denominator.val : ℚ) (x.denominator.val : ℚ)]
  have intPos : (0 : ℤ) < d := by exact_mod_cast dPos
  have intReduced : Nat.Coprime (n : ℤ).natAbs (d : ℤ).natAbs := by simpa using reduced
  have num : ((n : ℚ) / d).num = n := by
    simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime intPos intReduced
  have den : ((n : ℚ) / d).den = d := by
    apply Int.natCast_inj.mp
    simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime intPos intReduced
  rw [mul_success_iff hx hy]
  change n ≤ U128.max ∧ d ≤ U128.max ↔
    (fractionValue x * fractionValue y).num.natAbs ≤ U128.max ∧
      (fractionValue x * fractionValue y).den ≤ U128.max
  rw [← value, num, den, Int.natAbs_natCast]

private theorem checked_numerator (subtract : Bool) (left right : U128) :
    let allowed := (if subtract then right.val ≤ left.val else True) ∧
      (if subtract then left.val - right.val else left.val + right.val) ≤ U128.max
    match (if subtract then U128.checked_sub left right else U128.checked_add left right) with
    | none => ¬ allowed
    | some numerator => allowed ∧
      numerator.val = (if subtract then left.val - right.val else left.val + right.val) := by
  cases subtract
  · have add := U128.checked_add_bv_spec left right
    cases run : U128.checked_add left right <;> rw [run] at add
    · simp [not_le.mpr add]
    · simp [add.1, add.2.1]
  · have sub := U128.checked_sub_bv_spec left right
    have bound : left.val - right.val ≤ U128.max := by
      rw [U128.max_eq]
      exact (Nat.sub_le _ _).trans (U128.le_max left)
    cases run : U128.checked_sub left right <;> rw [run] at sub
    · simp [not_le.mpr sub]
    · simp [sub.1, sub.2.1, bound]

private theorem combine_checked {x y : Fraction} (subtract : Bool) (hy : fractionValid y) :
    (∃ out, Fraction.combine x y subtract = ok out) ∧
      ((∃ out, Fraction.combine x y subtract = ok (some out)) ↔ CombineFits x y subtract) := by
  obtain ⟨common, commonRun, commonValue⟩ := gcd_spec x.denominator y.denominator
  have commonPos : 0 < common.val := commonValue ▸ Nat.gcd_pos_of_pos_right _ hy
  obtain ⟨leftScale, leftScaleRun, leftScaleValue⟩ := divide y.denominator commonPos
  obtain ⟨rightScale, rightScaleRun, rightScaleValue⟩ := divide x.denominator commonPos
  simp only [CombineFits, ← commonValue, ← leftScaleValue, ← rightScaleValue,
    Fraction.combine, commonRun, leftScaleRun, rightScaleRun, lift, bind_tc_ok]
  have leftCheck := U128.checked_mul_bv_spec x.numerator leftScale
  cases leftRun : U128.checked_mul x.numerator leftScale with
  | none =>
    rw [leftRun] at leftCheck
    exact ⟨⟨none, rfl⟩, by simp [not_le.mpr leftCheck]⟩
  | some left =>
    rw [leftRun] at leftCheck
    have rightCheck := U128.checked_mul_bv_spec y.numerator rightScale
    cases rightRun : U128.checked_mul y.numerator rightScale with
    | none =>
      rw [rightRun] at rightCheck
      exact ⟨⟨none, rfl⟩, by simp [not_le.mpr rightCheck]⟩
    | some right =>
      rw [rightRun] at rightCheck
      have select :
          (if subtract then ok (U128.checked_sub left right) else ok (U128.checked_add left right)) =
            ok (if subtract then U128.checked_sub left right else U128.checked_add left right) := by
        cases subtract <;> rfl
      simp only [leftCheck.1, rightCheck.1, true_and]
      simp only [← leftCheck.2.1, ← rightCheck.2.1, select, bind_tc_ok]
      have numeratorCheck := checked_numerator subtract left right
      cases numeratorRun :
          (if subtract then U128.checked_sub left right else U128.checked_add left right) with
      | none =>
        simp only [numeratorRun] at numeratorCheck
        refine ⟨⟨none, rfl⟩, ?_⟩
        constructor
        · rintro ⟨out, run⟩
          cases run
        · exact fun h => (numeratorCheck h.1).elim
      | some numerator =>
        simp only [numeratorRun] at numeratorCheck
        obtain ⟨divisor, divisorRun, divisorValue⟩ := gcd_spec numerator common
        have divisorPos : 0 < divisor.val := divisorValue ▸ Nat.gcd_pos_of_pos_right _ commonPos
        obtain ⟨other, otherRun, otherValue⟩ := divide y.denominator divisorPos
        obtain ⟨reduced, reducedRun, _⟩ := divide numerator divisorPos
        simp only [numeratorCheck.1, true_and]
        simp only [← numeratorCheck.2, ← divisorValue, ← otherValue, divisorRun, otherRun, bind_tc_ok]
        have denominatorCheck := U128.checked_mul_bv_spec rightScale other
        cases denominatorRun : U128.checked_mul rightScale other with
        | none =>
          rw [denominatorRun] at denominatorCheck
          exact ⟨⟨none, rfl⟩, by simp [not_le.mpr denominatorCheck]⟩
        | some denominator =>
          rw [denominatorRun] at denominatorCheck
          refine ⟨⟨some ⟨reduced, denominator⟩, by simp [reducedRun]⟩, ?_⟩
          simp [reducedRun, denominatorCheck.1]

/-- The extracted sum or difference succeeds exactly when its word-width checks pass. -/
theorem combine_success_iff {x y : Fraction} (subtract : Bool)
    (_hx : fractionValid x) (hy : fractionValid y) :
    (∃ out, Fraction.combine x y subtract = ok (some out)) ↔ CombineFits x y subtract :=
  (combine_checked subtract hy).2

/-- Overflow or a negative difference returns the native checked refusal. -/
theorem combine_returns {x y : Fraction} (subtract : Bool) (hy : fractionValid y) :
    ∃ out, Fraction.combine x y subtract = ok out :=
  (combine_checked subtract hy).1

/-- Continued-fraction comparison terminates for positive denominators. -/
theorem lt_total {x y : Fraction} (hx : fractionValid x) (hy : fractionValid y) :
    ∃ b, Fraction.lt x y = ok b := by
  obtain ⟨lw, lwRun, _⟩ := divide x.numerator hx
  obtain ⟨rw, rwRun, _⟩ := divide y.numerator hy
  obtain ⟨lr, lrRun, lrValue⟩ := spec_imp_exists (U128.rem_spec x.numerator
    (show 0 < x.denominator.val from hx).ne')
  obtain ⟨rr, rrRun, rrValue⟩ := spec_imp_exists (U128.rem_spec y.numerator
    (show 0 < y.denominator.val from hy).ne')
  let body := fun q : Fraction × Fraction => Fraction.lt_loop.body q.1 q.2
  change ∃ b, loop body (x, y) = ok b
  rw [loop.eq_1]
  simp only [show body (x, y) = Fraction.lt_loop.body x y from rfl,
    Fraction.lt_loop.body, lwRun, rwRun, bind_tc_ok, bne_iff_ne]
  by_cases equal : lw = rw
  · simp only [if_neg (not_not_intro equal), lrRun, rrRun, bind_tc_ok]
    by_cases lzero : lr = 0#u128
    · simp [lzero]
    by_cases rzero : rr = 0#u128
    · simp [lzero, rzero]
    have lpos : 0 < lr.val := Nat.pos_of_ne_zero fun h => lzero (UScalar.eq_of_val_eq h)
    have rpos : 0 < rr.val := Nat.pos_of_ne_zero fun h => rzero (UScalar.eq_of_val_eq h)
    obtain ⟨b, run⟩ := lt_total (x := ⟨y.denominator, rr⟩) (y := ⟨x.denominator, lr⟩) rpos lpos
    change loop body (⟨y.denominator, rr⟩, ⟨x.denominator, lr⟩) = ok b at run
    exact ⟨b, by simpa only [if_neg lzero, if_neg rzero, bind_tc_ok] using run⟩
  · simp [equal]
termination_by x.denominator.val + y.denominator.val
decreasing_by
  have hl : lr.val < x.denominator.val := lrValue ▸ Nat.mod_lt _ hx
  have hr : rr.val < y.denominator.val := rrValue ▸ Nat.mod_lt _ hy
  omega

/-- The generated comparison returns the decision of the exact rational order. -/
theorem lt_eq_decide {x y : Fraction} (hx : fractionValid x) (hy : fractionValid y) :
    Fraction.lt x y = ok (decide (fractionValue x < fractionValue y)) := by
  obtain ⟨b, run⟩ := lt_total hx hy
  have order := lt_spec hx hy run
  rw [run]
  cases b <;> simp_all

/-- The generated non-strict comparison returns the decision of the exact rational order. -/
theorem le_eq_decide {x y : Fraction} (hx : fractionValid x) (hy : fractionValid y) :
    Fraction.le x y = ok (decide (fractionValue x ≤ fractionValue y)) := by
  simp only [Fraction.le, lt_eq_decide hy hx, bind_tc_ok, decide_eq_true_eq, not_lt]

/-- The signed sum uses the width checks for its sign and magnitude branch. -/
def SignedAddFits (x y : SignedFraction) : Prop :=
  if x.negative = y.negative then CombineFits x.magnitude y.magnitude false
  else if fractionValue x.magnitude < fractionValue y.magnitude then
    CombineFits y.magnitude x.magnitude true
  else CombineFits x.magnitude y.magnitude true

/-- Signed subtraction flips the right sign and canonicalizes zero before choosing its branch. -/
def SignedSubFits (x y : SignedFraction) : Prop :=
  SignedAddFits x ⟨!y.negative && decide (y.magnitude.numerator ≠ 0#u128), y.magnitude⟩

theorem from_parts_run (negative : Bool) (x : Fraction) :
    SignedFraction.from_parts negative x =
      ok ⟨negative && decide (x.numerator ≠ 0#u128), x⟩ := by
  cases negative <;> simp [SignedFraction.from_parts, Fraction.is_zero, UScalar.eq_equiv]

private theorem signed_result_iff (negative : Bool) (result : Result (Option Fraction)) :
    (∃ out : SignedFraction, (do
      let candidate ← result
      match candidate with
      | none => ok none
      | some magnitude =>
        let signed ← SignedFraction.from_parts negative magnitude
        ok (some signed)) = ok (some out)) ↔
    (∃ magnitude, result = ok (some magnitude)) := by
  cases result with
  | fail err => simp
  | div => simp
  | ok candidate => cases candidate <;> simp [from_parts_run]

/-- Signed multiplication succeeds exactly under the corresponding magnitude budget. -/
theorem signed_mul_success_iff {x y : SignedFraction}
    (hx : fractionValid x.magnitude) (hy : fractionValid y.magnitude) :
    (∃ out, SignedFraction.mul x y = ok (some out)) ↔ MulFits x.magnitude y.magnitude := by
  exact (signed_result_iff (x.negative != y.negative) (Fraction.mul x.magnitude y.magnitude)).trans
    (mul_success_iff hx hy)

/-- Signed addition succeeds exactly under the budget for the selected magnitude branch. -/
theorem signed_add_success_iff {x y : SignedFraction}
    (hx : fractionValid x.magnitude) (hy : fractionValid y.magnitude) :
    (∃ out, SignedFraction.add x y = ok (some out)) ↔ SignedAddFits x y := by
  by_cases sign : x.negative = y.negative
  · simp only [SignedFraction.add, SignedAddFits, if_pos sign, bind_assoc_eq, bind_tc_ok]
    exact (signed_result_iff x.negative (Fraction.add x.magnitude y.magnitude)).trans
      (combine_success_iff false hx hy)
  · simp only [SignedFraction.add, SignedAddFits, if_neg sign, lt_eq_decide hx hy,
      bind_tc_ok, decide_eq_true_eq]
    by_cases order : fractionValue x.magnitude < fractionValue y.magnitude
    · simp only [if_pos order, bind_assoc_eq, bind_tc_ok]
      exact (signed_result_iff y.negative (Fraction.sub y.magnitude x.magnitude)).trans
        (combine_success_iff true hy hx)
    · simp only [if_neg order, bind_assoc_eq, bind_tc_ok]
      exact (signed_result_iff x.negative (Fraction.sub x.magnitude y.magnitude)).trans
        (combine_success_iff true hx hy)

/-- Signed subtraction succeeds exactly under the budget of its canonicalized addition. -/
theorem signed_sub_success_iff {x y : SignedFraction}
    (hx : fractionValid x.magnitude) (hy : fractionValid y.magnitude) :
    (∃ out, SignedFraction.sub x y = ok (some out)) ↔ SignedSubFits x y := by
  have flip : decide (¬ y.negative = true) = !y.negative := by cases y.negative <;> rfl
  simp only [SignedFraction.sub, SignedSubFits, from_parts_run, bind_tc_ok, flip]
  exact signed_add_success_iff hx hy

end Max.BackwardEulerAnchorWidthCompleteness
