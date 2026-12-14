import Max.Generated.BackwardEulerWindowSource
import Max.BackwardEuler.SwitchedQuadraticReadCaptureLoop
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Basic

/-! Exact rational semantics of the extracted bounded window arithmetic. -/

namespace Max.BackwardEulerWindowArithmetic

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.SwitchedQuadraticReadCapture (bind_ok_iff loop_post)

set_option autoImplicit false

/-- The rational value represented by an extracted fraction. -/
def fractionValue (x : Fraction) : ℚ := (x.numerator.val : ℚ) / x.denominator.val

/-- The rational value represented by the input words. -/
def ratioValue (x : Ratio) : ℚ := (x.numerator.val : ℚ) / x.denominator.val

/-- Valid fractions have a positive denominator. -/
def fractionValid (x : Fraction) : Prop := 0 < x.denominator.val

/-- Every fraction value is nonnegative because both words are unsigned. -/
theorem fractionValue_nonneg (x : Fraction) : 0 ≤ fractionValue x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem denominator_pos {x : Fraction} (hx : fractionValid x) :
    0 < (x.denominator.val : ℚ) := by
  exact_mod_cast hx

/-- Each Euclidean step preserves the GCD and decreases the right argument. -/
theorem gcd_spec (a b : U128) :
    ∃ g : U128, gcd a b = ok g ∧ g.val = Nat.gcd a.val b.val := by
  change ∃ g, loop _ (a, b) = ok g ∧ _
  rw [loop.eq_1]
  by_cases zero : b = 0#u128
  · refine ⟨a, by simp [gcd_loop.body, zero], by simp [zero]⟩
  · have nonzero : b.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨rem, remRun, remValue⟩ := spec_imp_exists (U128.rem_spec a nonzero)
    have step : gcd_loop.body a b = ok (cont (b, rem)) := by
      simp [gcd_loop.body, zero, remRun]
    obtain ⟨g, run, value⟩ := gcd_spec b rem
    refine ⟨g, by simpa only [step, gcd_loop] using run, ?_⟩
    calc
      g.val = b.val.gcd rem.val := value
      _ = (a.val % b.val).gcd b.val := by rw [remValue, Nat.gcd_comm]
      _ = b.val.gcd a.val := (Nat.gcd_rec b.val a.val).symm
      _ = a.val.gcd b.val := Nat.gcd_comm _ _
termination_by b.val
decreasing_by
  rw [remValue]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero nonzero)

/-- Dividing by a positive factor yields a quotient which multiplies back exactly. -/
theorem divide_exact (a b : U128) (hb : 0 < b.val) (hdiv : b.val ∣ a.val) :
    ∃ q : U128, a / b = ok q ∧ q.val * b.val = a.val := by
  obtain ⟨q, run, value⟩ := spec_imp_exists (U128.div_spec a hb.ne')
  exact ⟨q, run, value ▸ Nat.div_mul_cancel hdiv⟩

/-- A successful checked product is the natural-number product of the words. -/
theorem checked_mul_of_some {x y z : U128} (run : U128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  have h := U128.checked_mul_bv_spec x y
  rw [run] at h
  exact h.2.1

private theorem factor_pos {q d n : ℕ} (h : q * d = n) (hn : 0 < n) : 0 < q := by
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero, zero_mul] at h
  omega

private theorem cancel_ratio {qn qd n d factor : ℕ} (h : 0 < factor)
    (hn : qn * factor = n) (hd : qd * factor = d) :
    (qn : ℚ) / qd = (n : ℚ) / d := by
  have nonzero : (factor : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  rw [← hn, ← hd, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ nonzero]

/-- Constructing a fraction cancels a positive common factor. -/
theorem new_spec {input : Ratio} {out : Fraction}
    (run : Fraction.new input = ok (some out)) :
    fractionValid out ∧ fractionValue out = ratioValue input := by
  by_cases zero : input.denominator = 0#u128
  · simp [Fraction.new, zero] at run
  have hd : 0 < input.denominator.val := Nat.pos_of_ne_zero fun h =>
    zero (UScalar.eq_of_val_eq h)
  obtain ⟨g, gRun, gValue⟩ := gcd_spec input.numerator input.denominator
  have hg : 0 < g.val := gValue ▸ Nat.gcd_pos_of_pos_right _ hd
  obtain ⟨n, nRun, nValue⟩ := divide_exact input.numerator g hg
    (gValue ▸ Nat.gcd_dvd_left _ _)
  obtain ⟨d, dRun, dValue⟩ := divide_exact input.denominator g hg
    (gValue ▸ Nat.gcd_dvd_right _ _)
  simp only [Fraction.new, if_neg zero, gRun, nRun, dRun, bind_tc_ok] at run
  cases run
  exact ⟨factor_pos dValue hd, cancel_ratio hg nValue dValue⟩

/-- A whole-number fraction has denominator one. -/
theorem whole_spec {n : U128} {out : Fraction} (run : Fraction.whole n = ok out) :
    fractionValid out ∧ fractionValue out = (n.val : ℚ) := by
  simp only [Fraction.whole, Result.ok.injEq] at run
  subst out
  change 0 < (1 : ℕ) ∧ (n.val : ℚ) / (1 : ℕ) = (n.val : ℚ)
  simp

/-- Zero is detected by its numerator when the denominator is positive. -/
theorem is_zero_spec {x : Fraction} {b : Bool} (hx : fractionValid x)
    (run : Fraction.is_zero x = ok b) : b = true ↔ fractionValue x = 0 := by
  have value : decide (x.numerator = 0#u128) = b := Result.ok.inj run
  rw [← value, decide_eq_true_eq, UScalar.eq_equiv]
  change x.numerator.val = 0 ↔ fractionValue x = 0
  simp [fractionValue, (denominator_pos hx).ne']

/-- If the zero test returns false, the rational value is strictly positive. -/
theorem fractionValue_pos_of_is_zero_false {x : Fraction} (hx : fractionValid x)
    (run : Fraction.is_zero x = ok false) : 0 < fractionValue x := by
  exact lt_of_le_of_ne (fractionValue_nonneg x)
    fun eq => Bool.false_ne_true ((is_zero_spec hx run).mpr eq.symm)

/-- Equal word pairs have equal rational values. -/
theorem same_spec {x y : Fraction} (run : Fraction.same x y = ok true) :
    fractionValue x = fractionValue y := by
  unfold Fraction.same at run
  split at run
  · rename_i hn
    have hd : x.denominator = y.denominator :=
      of_decide_eq_true (Result.ok.inj run)
    simp only [fractionValue, hn, hd]
  · cases run

private theorem combine_numerator (subtract : Bool) {left right numerator : U128}
    (run : (if subtract then U128.checked_sub left right else U128.checked_add left right) =
      some numerator) :
    (numerator.val : ℚ) =
      if subtract then (left.val : ℚ) - right.val else (left.val : ℚ) + right.val := by
  cases subtract
  · change U128.checked_add left right = some numerator at run
    change (numerator.val : ℚ) = (left.val : ℚ) + right.val
    have h := U128.checked_add_bv_spec left right
    rw [run] at h
    rw [h.2.1, Nat.cast_add]
  · change U128.checked_sub left right = some numerator at run
    change (numerator.val : ℚ) = (left.val : ℚ) - right.val
    have h := U128.checked_sub_bv_spec left right
    rw [run] at h
    rw [h.2.1, Nat.cast_sub h.1]

/-- The two summands use denominator `(x.denominator / common) * y.denominator`.
Cancellation of a divisor of the shared factor preserves their sum or difference. -/
private theorem combine_spec {x y out : Fraction} (subtract : Bool)
    (hx : fractionValid x) (hy : fractionValid y)
    (run : Fraction.combine x y subtract = ok (some out)) :
    fractionValid out ∧ fractionValue out =
      if subtract then fractionValue x - fractionValue y else fractionValue x + fractionValue y := by
  obtain ⟨common, commonRun, commonValue⟩ := gcd_spec x.denominator y.denominator
  have commonPos : 0 < common.val := commonValue ▸ Nat.gcd_pos_of_pos_right _ hy
  have commonDvdY : common.val ∣ y.denominator.val := commonValue ▸ Nat.gcd_dvd_right _ _
  obtain ⟨leftScale, leftScaleRun, leftScaleValue⟩ :=
    divide_exact y.denominator common commonPos commonDvdY
  obtain ⟨rightScale, rightScaleRun, rightScaleValue⟩ :=
    divide_exact x.denominator common commonPos (commonValue ▸ Nat.gcd_dvd_left _ _)
  simp only [Fraction.combine, commonRun, leftScaleRun, rightScaleRun, lift, bind_tc_ok] at run
  cases leftRun : U128.checked_mul x.numerator leftScale
  · simp [leftRun] at run
  rename_i left
  simp only [leftRun] at run
  cases rightRun : U128.checked_mul y.numerator rightScale
  · simp [rightRun] at run
  rename_i right
  have select :
      (if subtract then ok (U128.checked_sub left right) else ok (U128.checked_add left right)) =
        ok (if subtract then U128.checked_sub left right else U128.checked_add left right) := by
    cases subtract <;> rfl
  simp only [rightRun, select, bind_tc_ok] at run
  cases numeratorRun : (if subtract then U128.checked_sub left right else U128.checked_add left right)
  · simp [numeratorRun] at run
  rename_i numerator
  obtain ⟨divisor, divisorRun, divisorValue⟩ := gcd_spec numerator common
  have divisorPos : 0 < divisor.val := divisorValue ▸ Nat.gcd_pos_of_pos_right _ commonPos
  have divisorDvdCommon : divisor.val ∣ common.val := divisorValue ▸ Nat.gcd_dvd_right _ _
  obtain ⟨other, otherRun, otherValue⟩ :=
    divide_exact y.denominator divisor divisorPos (dvd_trans divisorDvdCommon commonDvdY)
  obtain ⟨reduced, reducedRun, reducedValue⟩ :=
    divide_exact numerator divisor divisorPos (divisorValue ▸ Nat.gcd_dvd_left _ _)
  simp only [numeratorRun, divisorRun, otherRun, bind_tc_ok] at run
  cases denominatorRun : U128.checked_mul rightScale other
  · simp [denominatorRun] at run
  rename_i denominator
  simp only [denominatorRun, reducedRun, bind_tc_ok, Result.ok.injEq, Option.some.injEq] at run
  subst out
  have denominatorValue := checked_mul_of_some denominatorRun
  have rightPos := factor_pos rightScaleValue hx
  have leftPos := factor_pos leftScaleValue hy
  constructor
  · change 0 < denominator.val
    rw [denominatorValue]
    exact Nat.mul_pos rightPos (factor_pos otherValue hy)
  · have denominatorFactor : denominator.val * divisor.val = rightScale.val * y.denominator.val := by
      rw [denominatorValue, Nat.mul_assoc, otherValue]
    have commonDenominator : (rightScale.val : ℚ) * y.denominator.val =
        (leftScale.val : ℚ) * x.denominator.val := by
      have product : rightScale.val * y.denominator.val = leftScale.val * x.denominator.val := by
        rw [← leftScaleValue, ← rightScaleValue]
        ac_rfl
      exact_mod_cast product
    have leftNonzero : (leftScale.val : ℚ) ≠ 0 := by exact_mod_cast leftPos.ne'
    have rightNonzero : (rightScale.val : ℚ) ≠ 0 := by exact_mod_cast rightPos.ne'
    have leftValue : (left.val : ℚ) / ((rightScale.val : ℚ) * y.denominator.val) =
        fractionValue x := by
      rw [checked_mul_of_some leftRun, Nat.cast_mul, commonDenominator]
      simpa [fractionValue, mul_comm] using
        mul_div_mul_right (x.numerator.val : ℚ) (x.denominator.val : ℚ) leftNonzero
    have rightValue : (right.val : ℚ) / ((rightScale.val : ℚ) * y.denominator.val) =
        fractionValue y := by
      rw [checked_mul_of_some rightRun, Nat.cast_mul]
      simpa [fractionValue, mul_comm] using
        mul_div_mul_right (y.numerator.val : ℚ) (y.denominator.val : ℚ) rightNonzero
    change (reduced.val : ℚ) / denominator.val = _
    rw [cancel_ratio divisorPos reducedValue denominatorFactor, Nat.cast_mul,
      combine_numerator subtract numeratorRun]
    cases subtract <;> simp [leftValue, rightValue, add_div, sub_div]

/-- Successful addition preserves the exact rational sum. -/
theorem add_spec {x y out : Fraction} (hx : fractionValid x) (hy : fractionValid y)
    (run : Fraction.add x y = ok (some out)) :
    fractionValid out ∧ fractionValue out = fractionValue x + fractionValue y :=
  combine_spec false hx hy run

/-- Successful subtraction preserves the exact rational difference. -/
theorem sub_spec {x y out : Fraction} (hx : fractionValid x) (hy : fractionValid y)
    (run : Fraction.sub x y = ok (some out)) :
    fractionValid out ∧ fractionValue out = fractionValue x - fractionValue y :=
  combine_spec true hx hy run

/-- Cross-cancellation preserves multiplication and both reduced denominators stay positive. -/
theorem mul_spec {x y out : Fraction} (hx : fractionValid x) (hy : fractionValid y)
    (run : Fraction.mul x y = ok (some out)) :
    fractionValid out ∧ fractionValue out = fractionValue x * fractionValue y := by
  obtain ⟨l, lRun, lValue⟩ := gcd_spec x.numerator y.denominator
  obtain ⟨r, rRun, rValue⟩ := gcd_spec y.numerator x.denominator
  have hl : 0 < l.val := lValue ▸ Nat.gcd_pos_of_pos_right _ hy
  have hr : 0 < r.val := rValue ▸ Nat.gcd_pos_of_pos_right _ hx
  obtain ⟨xn, xnRun, xnValue⟩ := divide_exact x.numerator l hl
    (lValue ▸ Nat.gcd_dvd_left _ _)
  obtain ⟨yn, ynRun, ynValue⟩ := divide_exact y.numerator r hr
    (rValue ▸ Nat.gcd_dvd_left _ _)
  obtain ⟨xd, xdRun, xdValue⟩ := divide_exact x.denominator r hr
    (rValue ▸ Nat.gcd_dvd_right _ _)
  obtain ⟨yd, ydRun, ydValue⟩ := divide_exact y.denominator l hl
    (lValue ▸ Nat.gcd_dvd_right _ _)
  simp only [Fraction.mul, lRun, rRun, xnRun, ynRun, lift, bind_tc_ok] at run
  cases hn : U128.checked_mul xn yn with
  | none => simp [hn] at run
  | some numerator =>
    simp only [hn, xdRun, ydRun, bind_tc_ok] at run
    cases hd : U128.checked_mul xd yd with
    | none => simp [hd] at run
    | some denominator =>
      simp only [hd, Result.ok.injEq, Option.some.injEq] at run
      subst out
      have numValue := checked_mul_of_some hn
      have denValue := checked_mul_of_some hd
      constructor
      · change 0 < denominator.val
        rw [denValue]
        exact Nat.mul_pos (factor_pos xdValue hx) (factor_pos ydValue hy)
      · change (numerator.val : ℚ) / denominator.val = _
        calc
          _ = (xn.val : ℚ) / yd.val * ((yn.val : ℚ) / xd.val) := by
            rw [numValue, denValue, div_mul_div_comm, Nat.cast_mul, Nat.cast_mul,
              mul_comm (yd.val : ℚ) (xd.val : ℚ)]
          _ = fractionValue x * fractionValue y := by
            rw [cancel_ratio hl xnValue ydValue, cancel_ratio hr ynValue xdValue]
            simp only [fractionValue, div_mul_div_comm,
              mul_comm (y.denominator.val : ℚ) (x.denominator.val : ℚ)]

/-- Division uses the reciprocal of the nonzero right fraction. -/
theorem div_spec {x y out : Fraction} (hx : fractionValid x) (_hy : fractionValid y)
    (run : Fraction.div x y = ok (some out)) :
    fractionValid out ∧ fractionValue out = fractionValue x / fractionValue y := by
  by_cases zero : y.numerator = 0#u128
  · simp [Fraction.div, Fraction.is_zero, zero] at run
  let reciprocal : Fraction := ⟨y.denominator, y.numerator⟩
  have reciprocalValid : fractionValid reciprocal := Nat.pos_of_ne_zero fun h =>
    zero (UScalar.eq_of_val_eq h)
  have productRun : Fraction.mul x reciprocal = ok (some out) := by
    simpa only [Fraction.div, Fraction.is_zero, bind_tc_ok, zero, decide_false,
      Bool.false_eq_true, if_false, reciprocal] using run
  obtain ⟨valid, value⟩ := mul_spec hx reciprocalValid productRun
  refine ⟨valid, ?_⟩
  rw [value, div_eq_mul_inv]
  simp only [fractionValue, reciprocal, inv_div]

private theorem fraction_decompose {x : Fraction} (hx : fractionValid x) {whole rem : U128}
    (wholeValue : whole.val = x.numerator.val / x.denominator.val)
    (remValue : rem.val = x.numerator.val % x.denominator.val) :
    fractionValue x = (whole.val : ℚ) + (rem.val : ℚ) / x.denominator.val ∧
      rem.val < x.denominator.val := by
  have decomposition : rem.val + x.denominator.val * whole.val = x.numerator.val := by
    rw [wholeValue, remValue]
    exact Nat.mod_add_div _ _
  have castDecomposition : (rem.val : ℚ) + (x.denominator.val : ℚ) * whole.val =
      (x.numerator.val : ℚ) := by
    exact_mod_cast decomposition
  refine ⟨?_, remValue ▸ Nat.mod_lt _ hx⟩
  unfold fractionValue
  apply (div_eq_iff (denominator_pos hx).ne').mpr
  rw [add_mul, div_mul_cancel₀ _ (denominator_pos hx).ne', ← castDecomposition]
  ac_rfl

private theorem separated_whole_parts {left right : ℕ} {a b : ℚ}
    (h : left < right) (ha : a < 1) (hb : 0 ≤ b) : (left : ℚ) + a < (right : ℚ) + b := by
  have gap : (left : ℚ) + 1 ≤ (right : ℚ) := by exact_mod_cast Nat.succ_le_of_lt h
  exact ((add_lt_add_iff_left _).mpr ha).trans_le (gap.trans (le_add_of_nonneg_right hb))

private theorem remainder_lt_at_zero {l r dl dr : ℕ} (hdr : 0 < dr)
    (zero : l = 0 ∨ r = 0) : l < r ↔ (l : ℚ) / dl < (r : ℚ) / dr := by
  rcases zero with rfl | rfl
  · have positive : (0 : ℚ) < dr := by exact_mod_cast hdr
    simp [div_pos_iff_of_pos_right positive]
  · have nonneg : 0 ≤ (l : ℚ) / dl := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp [not_lt_of_ge nonneg]

/-- One continued-fraction comparison step either decides the order or preserves it
with a smaller sum of positive denominators after taking reciprocals and swapping. -/
private theorem lt_body_spec {x y : Fraction} (hx : fractionValid x) (hy : fractionValid y)
    {c : ControlFlow (Fraction × Fraction) Bool}
    (run : Fraction.lt_loop.body x y = ok c) :
    match c with
    | done b => b = true ↔ fractionValue x < fractionValue y
    | cont (l, r) =>
      fractionValid l ∧ fractionValid r ∧
        l.denominator.val + r.denominator.val < x.denominator.val + y.denominator.val ∧
        (fractionValue l < fractionValue r ↔ fractionValue x < fractionValue y) := by
  obtain ⟨lw, lwRun, lwValue⟩ := spec_imp_exists (U128.div_spec x.numerator
    (show 0 < x.denominator.val from hx).ne')
  obtain ⟨rw, rwRun, rwValue⟩ := spec_imp_exists (U128.div_spec y.numerator
    (show 0 < y.denominator.val from hy).ne')
  obtain ⟨lr, lrRun, lrValue⟩ := spec_imp_exists (U128.rem_spec x.numerator
    (show 0 < x.denominator.val from hx).ne')
  obtain ⟨rr, rrRun, rrValue⟩ := spec_imp_exists (U128.rem_spec y.numerator
    (show 0 < y.denominator.val from hy).ne')
  obtain ⟨leftValue, leftBound⟩ := fraction_decompose hx lwValue lrValue
  obtain ⟨rightValue, rightBound⟩ := fraction_decompose hy rwValue rrValue
  simp only [Fraction.lt_loop.body, lwRun, rwRun, bind_tc_ok, bne_iff_ne] at run
  by_cases equal : lw = rw
  · simp only [if_neg (not_not_intro equal), lrRun, rrRun, bind_tc_ok] at run
    have partOrder : fractionValue x < fractionValue y ↔
        (lr.val : ℚ) / x.denominator.val < (rr.val : ℚ) / y.denominator.val := by
      rw [leftValue, rightValue, equal, add_lt_add_iff_left]
    by_cases zero : lr = 0#u128 ∨ rr = 0#u128
    · have result : ok (done (decide (lr < rr))) = ok c := by
        by_cases lzero : lr = 0#u128
        · simpa only [if_pos lzero] using run
        · simpa only [if_neg lzero, if_pos (zero.resolve_left lzero)] using run
      obtain rfl : c = done (decide (lr < rr)) := (Result.ok.inj result).symm
      change decide (lr < rr) = true ↔ _
      rw [decide_eq_true_eq, UScalar.lt_equiv, partOrder]
      exact remainder_lt_at_zero hy (by simpa [UScalar.eq_equiv] using zero)
    · have lzero : lr ≠ 0#u128 := fun h => zero (Or.inl h)
      have rzero : rr ≠ 0#u128 := fun h => zero (Or.inr h)
      simp only [if_neg lzero, if_neg rzero, Result.ok.injEq] at run
      subst c
      have lpos : 0 < lr.val := Nat.pos_of_ne_zero fun h => lzero (UScalar.eq_of_val_eq h)
      have rpos : 0 < rr.val := Nat.pos_of_ne_zero fun h => rzero (UScalar.eq_of_val_eq h)
      refine ⟨rpos, lpos, ?_, ?_⟩
      · change rr.val + lr.val < x.denominator.val + y.denominator.val
        omega
      · rw [partOrder]
        change (y.denominator.val : ℚ) / rr.val < (x.denominator.val : ℚ) / lr.val ↔ _
        have linvert : (x.denominator.val : ℚ) / lr.val =
            1 / ((lr.val : ℚ) / x.denominator.val) := by rw [one_div_div]
        have rinvert : (y.denominator.val : ℚ) / rr.val =
            1 / ((rr.val : ℚ) / y.denominator.val) := by rw [one_div_div]
        rw [linvert, rinvert]
        exact one_div_lt_one_div
          (div_pos (by exact_mod_cast rpos) (denominator_pos hy))
          (div_pos (by exact_mod_cast lpos) (denominator_pos hx))
  · simp only [if_pos equal, Result.ok.injEq] at run
    subst c
    change decide (lw < rw) = true ↔ _
    rw [decide_eq_true_eq, UScalar.lt_equiv, leftValue, rightValue]
    have leftPartLt : (lr.val : ℚ) / x.denominator.val < 1 :=
      (div_lt_one (denominator_pos hx)).mpr (by exact_mod_cast leftBound)
    have rightPartLt : (rr.val : ℚ) / y.denominator.val < 1 :=
      (div_lt_one (denominator_pos hy)).mpr (by exact_mod_cast rightBound)
    have leftPartNonneg : 0 ≤ (lr.val : ℚ) / x.denominator.val :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have rightPartNonneg : 0 ≤ (rr.val : ℚ) / y.denominator.val :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine ⟨fun h => separated_whole_parts h leftPartLt rightPartNonneg, ?_⟩
    intro order
    have unequal : lw.val ≠ rw.val := fun h => equal (UScalar.eq_of_val_eq h)
    rcases lt_or_gt_of_ne unequal with h | h
    · exact h
    · exact (not_lt_of_gt (separated_whole_parts h rightPartLt leftPartNonneg) order).elim

/-- The extracted comparison yields the strict rational order. -/
theorem lt_spec {x y : Fraction} {b : Bool} (hx : fractionValid x) (hy : fractionValid y)
    (run : Fraction.lt x y = ok b) : b = true ↔ fractionValue x < fractionValue y := by
  refine loop_post (fun q : Fraction × Fraction => Fraction.lt_loop.body q.1 q.2)
    (fun q => q.1.denominator.val + q.2.denominator.val)
    (fun q => fractionValid q.1 ∧ fractionValid q.2 ∧
      (fractionValue q.1 < fractionValue q.2 ↔ fractionValue x < fractionValue y))
    (fun v => v = true ↔ fractionValue x < fractionValue y)
    ?_ ?_ (x, y) ⟨hx, hy, Iff.rfl⟩ b run
  · rintro ⟨l, r⟩ ⟨nextL, nextR⟩ ⟨hl, hr, order⟩ step
    obtain ⟨nextHL, nextHR, smaller, nextOrder⟩ := lt_body_spec hl hr step
    exact ⟨⟨nextHL, nextHR, nextOrder.trans order⟩, smaller⟩
  · rintro ⟨l, r⟩ v ⟨hl, hr, order⟩ step
    exact (lt_body_spec hl hr step).trans order

/-- Negating the reverse strict comparison yields the rational non-strict order. -/
theorem le_spec {x y : Fraction} {b : Bool} (hx : fractionValid x) (hy : fractionValid y)
    (run : Fraction.le x y = ok b) : b = true ↔ fractionValue x ≤ fractionValue y := by
  unfold Fraction.le at run
  obtain ⟨strict, strictRun, run⟩ := bind_ok_iff.mp run
  have order := lt_spec hy hx strictRun
  cases strict
  · cases run
    have notLess : ¬ fractionValue y < fractionValue x := fun h =>
      Bool.false_ne_true (order.mpr h)
    simp [le_of_not_gt notLess]
  · cases run
    simp [not_le_of_gt (order.mp rfl)]

/-- The chosen subtraction gives exactly the absolute rational difference. -/
theorem abs_diff_spec {x y out : Fraction} (hx : fractionValid x) (hy : fractionValid y)
    (run : Fraction.abs_diff x y = ok (some out)) :
    fractionValid out ∧ fractionValue out = |fractionValue x - fractionValue y| := by
  unfold Fraction.abs_diff at run
  obtain ⟨less, lessRun, run⟩ := bind_ok_iff.mp run
  have order := lt_spec hx hy lessRun
  cases less
  · have yLeX : fractionValue y ≤ fractionValue x := le_of_not_gt fun h =>
      Bool.false_ne_true (order.mpr h)
    obtain ⟨valid, value⟩ := sub_spec hx hy (by simpa using run)
    exact ⟨valid, value.trans (abs_of_nonneg (sub_nonneg.mpr yLeX)).symm⟩
  · have xLtY : fractionValue x < fractionValue y := order.mp rfl
    obtain ⟨valid, value⟩ := sub_spec hy hx (by simpa using run)
    exact ⟨valid, by rw [value, abs_of_neg (sub_neg.mpr xLtY), neg_sub]⟩

private abbrev PowState := Fraction × Fraction × U64

private def powStateValue (s : PowState) : ℚ :=
  fractionValue s.1 * fractionValue s.2.1 ^ s.2.2.val

private def PowStep (remaining : U64) (value : ℚ) :
    ControlFlow PowState (Option Fraction) → Prop
  | cont next =>
    fractionValid next.1 ∧ fractionValid next.2.1 ∧ next.2.2.val < remaining.val ∧
      powStateValue next = value
  | done none => True
  | done (some out) => fractionValid out ∧ fractionValue out = value

/-- Halving the remaining exponent transfers its even part to a squared factor.
When the halved exponent is zero, the next state already holds the result. -/
private theorem pow_advance_spec {power factor : Fraction} {remaining half : U64}
    {value : ℚ} {c : ControlFlow PowState (Option Fraction)}
    (hp : fractionValid power) (hf : fractionValid factor)
    (smaller : half.val < remaining.val)
    (valueEq : fractionValue power * fractionValue factor ^ (2 * half.val) = value)
    (run : (if half ≠ 0#u64 then
      do
        let result ← Fraction.mul factor factor
        match result with
        | none => ok (done none)
        | some square => ok (cont (power, square, half))
      else ok (cont (power, factor, half))) = ok c) :
    PowStep remaining value c := by
  by_cases zero : half = 0#u64
  · simp only [if_neg (not_not_intro zero), Result.ok.injEq] at run
    subst c
    exact ⟨hp, hf, smaller, by simpa [powStateValue, zero] using valueEq⟩
  · simp only [if_pos zero] at run
    obtain ⟨result, resultRun, step⟩ := bind_ok_iff.mp run
    cases result
    · cases step
      trivial
    · rename_i square
      cases step
      obtain ⟨squareValid, squareValue⟩ := mul_spec hf hf resultRun
      refine ⟨hp, squareValid, smaller, ?_⟩
      simp only [powStateValue, squareValue]
      rw [← pow_two, ← pow_mul]
      exact valueEq

/-- A square-and-multiply step preserves the accumulator times the remaining
power and decreases the exponent whenever it continues. -/
private theorem pow_body_spec {power factor : Fraction} {remaining : U64}
    {c : ControlFlow PowState (Option Fraction)}
    (hp : fractionValid power) (hf : fractionValid factor)
    (run : Fraction.pow_loop.body power factor remaining = ok c) :
    PowStep remaining (powStateValue (power, factor, remaining)) c := by
  by_cases zero : remaining = 0#u64
  · simp only [Fraction.pow_loop.body, bne_iff_ne, if_neg (not_not_intro zero),
      Result.ok.injEq] at run
    subst c
    exact ⟨hp, by simp [powStateValue, zero]⟩
  have positive : 0 < remaining.val := Nat.pos_of_ne_zero fun h =>
    zero (UScalar.eq_of_val_eq h)
  obtain ⟨half, halfRun, halfValue, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec remaining (1#i32) (by decide) (by decide))
  change half.val = remaining.val >>> 1 at halfValue
  have halfDiv : half.val = remaining.val / 2 := by
    simpa [Nat.shiftRight_eq_div_pow] using halfValue
  have smaller : half.val < remaining.val := halfDiv ▸ Nat.div_lt_self positive (by decide)
  have lowBit : (remaining &&& 1#u64) ≠ 0#u64 ↔ remaining.val % 2 = 1 := by
    simp only [ne_eq, UScalar.eq_equiv, UScalar.val_and]
    change remaining.val &&& 1 ≠ 0 ↔ _
    rw [Nat.and_one_is_mod]
    omega
  simp only [Fraction.pow_loop.body, bne_iff_ne, if_pos zero, lift, bind_tc_ok, lowBit] at run
  by_cases odd : remaining.val % 2 = 1
  · simp only [if_pos odd] at run
    obtain ⟨result, resultRun, step⟩ := bind_ok_iff.mp run
    cases result
    · cases step
      trivial
    · rename_i product
      simp only [halfRun, bind_tc_ok] at step
      obtain ⟨productValid, productValue⟩ := mul_spec hp hf resultRun
      refine pow_advance_spec productValid hf smaller ?_ step
      have splitExponent : remaining.val = 2 * half.val + 1 := by omega
      simp only [powStateValue, productValue, splitExponent, pow_succ]
      ac_rfl
  · simp only [if_neg odd, halfRun, bind_tc_ok] at run
    refine pow_advance_spec hp hf smaller ?_ run
    have splitExponent : remaining.val = 2 * half.val := by omega
    simp only [powStateValue, splitExponent]

private theorem pow_loop_spec {power factor out : Fraction} {n : U64}
    (hp : fractionValid power) (hf : fractionValid factor)
    (run : Fraction.pow_loop power factor n = ok (some out)) :
    fractionValid out ∧ fractionValue out = powStateValue (power, factor, n) := by
  let value := powStateValue (power, factor, n)
  refine loop_post (fun s : PowState => Fraction.pow_loop.body s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val)
    (fun s => fractionValid s.1 ∧ fractionValid s.2.1 ∧ powStateValue s = value)
    (fun result => ∀ out, result = some out → fractionValid out ∧ fractionValue out = value)
    ?_ ?_ (power, factor, n) ⟨hp, hf, rfl⟩ (some out) run out rfl
  · rintro ⟨p, f, k⟩ next ⟨pValid, fValid, currentValue⟩ step
    obtain ⟨nextP, nextF, smaller, nextValue⟩ := pow_body_spec pValid fValid step
    exact ⟨⟨nextP, nextF, nextValue.trans currentValue⟩, smaller⟩
  · rintro ⟨p, f, k⟩ _ ⟨pValid, fValid, currentValue⟩ step result rfl
    obtain ⟨valid, resultValue⟩ := pow_body_spec pValid fValid step
    exact ⟨valid, resultValue.trans currentValue⟩

/-- Successful square-and-multiply returns the exact nonnegative rational power. -/
theorem pow_spec {x out : Fraction} {n : U64} (hx : fractionValid x)
    (run : Fraction.pow x n = ok (some out)) :
    fractionValid out ∧ fractionValue out = fractionValue x ^ n.val := by
  unfold Fraction.pow at run
  obtain ⟨initial, initialRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨initialValid, initialValue⟩ := whole_spec initialRun
  obtain ⟨valid, value⟩ := pow_loop_spec initialValid hx run
  exact ⟨valid, by simpa [powStateValue, initialValue] using value⟩

end Max.BackwardEulerWindowArithmetic
