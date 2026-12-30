import Max.Generated.FieldPortSource
import Max.Arithmetic.WidePacking
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! Exact division of the signed accumulator for the winding pickup. -/

namespace Max.Field.PortQuotient

open Aeneas Aeneas.Std Result ControlFlow WP MaxFieldPortSource.sum Max.WideMagnitude

set_option autoImplicit false

private abbrev radix : Nat := 2 ^ 64

private theorem take_digit (words : List U64) (j : Nat) (bound : j < words.length) :
    limbValue (words.take (j + 1)) =
      limbValue (words.take j) + radix ^ j * words[j].val := by
  induction j generalizing words with
  | zero =>
    cases words with
    | nil => simp at bound
    | cons => simp [limbValue]
  | succ j ih =>
    cases words with
    | nil => simp at bound
    | cons w words =>
      simp only [List.take_succ_cons, limbValue, List.getElem_cons_succ]
      rw [ih words (by simpa using bound), Nat.pow_succ' (m := radix), Nat.mul_add,
        Nat.add_assoc, Nat.mul_assoc]

/-- The low word and incoming remainder occupy disjoint halves of the pair. -/
private theorem pair (r : U128) (word : U64) (small : r.val < radix) :
    ∃ hi : U128, (r <<< 64#i32 : Result U128) = ok hi ∧
      (hi ||| core.convert.num.FromU128U64.from word).val = radix * r.val + word.val := by
  refine spec_imp_exists ?_
  step as ⟨hi, value, _⟩
  have fits : r.val * 2 ^ 64 < 2 ^ 128 := by
    exact Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos 64)
  rw [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.U128_numBits_eq,
    Nat.mod_eq_of_lt fits] at value
  rw [UScalar.val_or, core.convert.num.FromU128U64.from_val_eq, value, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (U64.lt_succ_max word : word.val < 2 ^ 64) r.val).symm

private theorem euclid (d r : U128) :
    ∃ g : U128, StackSum.cancel_odd_loop1 d r = ok (g, 0#u128) ∧
      g.val = Nat.gcd d.val r.val := by
  by_cases zero : r = 0#u128
  · subst r
    refine ⟨d, ?_, ?_⟩
    · change loop _ (d, 0#u128) = _
      rw [loop.eq_1]
      simp [StackSum.cancel_odd_loop1.body]
    · exact (Nat.gcd_zero_right _).symm
  · have nz : r.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨next, rem, val⟩ := spec_imp_exists (U128.rem_spec d nz)
    have smaller : next.val < r.val := val ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero nz)
    obtain ⟨g, done, gcd⟩ := euclid r next
    refine ⟨g, ?_, ?_⟩
    · change loop _ (d, r) = _
      rw [loop.eq_1]
      have step : StackSum.cancel_odd_loop1.body d r = ok (.cont (r, next)) := by
        simp [StackSum.cancel_odd_loop1.body, zero, rem]
      simp only [step]
      exact done
    · rw [gcd, val, Nat.gcd_comm d.val r.val, Nat.gcd_rec r.val d.val, Nat.gcd_comm]
termination_by r.val

private def pending (s : StackSum) (i : Usize) (r : U128) : Nat :=
  limbValue (s.words.val.take i.val) + radix ^ i.val * r.val

/-- One high-to-low step removes one quotient digit. The unread prefix
and remainder represent the portion still to be divided. -/
private theorem advance (s : StackSum) (i j : Usize) (d r p t : U128)
    (index : i.val = j.val + 1) (bound : j.val < s.words.val.length)
    (value : p.val = radix * r.val + s.words.val[j.val].val)
    (rem : t.val = p.val % d.val) :
    pending s i r = pending s j t + d.val * (radix ^ j.val * (p.val / d.val)) := by
  have split : radix * r.val + s.words.val[j.val].val =
      t.val + d.val * (p.val / d.val) := by
    rw [rem, Nat.mod_add_div, value]
  unfold pending
  rw [index, take_digit _ _ bound, Nat.pow_succ]
  calc
    _ = limbValue (s.words.val.take j.val) +
        radix ^ j.val * (radix * r.val + s.words.val[j.val].val) := by ring
    _ = _ := by rw [split]; ring

private theorem remainder (s : StackSum) (d r : U128) (i : Usize)
    (width : d.val < radix) (carry : r.val < d.val) (size : i.val ≤ s.words.val.length) :
    ∃ t, StackSum.cancel_odd_loop0 s d r i = ok (s, t) ∧
      t.val = pending s i r % d.val := by
  by_cases zero : i = 0#usize
  · subst i
    refine ⟨r, ?_, ?_⟩
    · change loop _ (r, 0#usize) = _
      rw [loop.eq_1]
      simp [StackSum.cancel_odd_loop0.body]
    · change r.val = (0 + radix ^ 0 * r.val) % d.val
      simp [Nat.mod_eq_of_lt carry]
  · have positive : 0 < i.val := Nat.pos_of_ne_zero fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨j, sub, jval, _⟩ :=
      spec_imp_exists (Usize.sub_spec (x := i) (y := 1#usize) positive)
    change j.val = i.val - 1 at jval
    have bound : j.val < s.words.val.length := by omega
    obtain ⟨_, atJ, rfl⟩ := spec_imp_exists (Std.Array.index_usize_spec s.words j bound)
    obtain ⟨hi, shift, joined⟩ := pair r s.words.val[j.val] (lt_trans carry width)
    let p := hi ||| core.convert.num.FromU128U64.from s.words.val[j.val]
    have nz : d.val ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt carry)
    obtain ⟨t, rem, tval⟩ := spec_imp_exists (U128.rem_spec p nz)
    have next : t.val < d.val := by rw [tval]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero nz)
    obtain ⟨last, done, exactRem⟩ := remainder s d t j width next bound.le
    refine ⟨last, ?_, ?_⟩
    · change loop _ (r, i) = _
      rw [loop.eq_1]
      have step : StackSum.cancel_odd_loop0.body s d r i = ok (.cont (t, j)) := by
        dsimp [p] at rem
        simp only [StackSum.cancel_odd_loop0.body, bne_iff_ne, if_pos zero, sub, shift, atJ,
          lift, bind_tc_ok, rem]
      simp only [step]
      exact done
    · rw [advance s i j d r p t (by omega) bound joined tval, Nat.add_mul_mod_self_left]
      exact exactRem
termination_by i.val
decreasing_by omega

/-- Above the cursor the same array already contains quotient digits. -/
private def dividend (s : StackSum) (i : Usize) (d r : U128) : Nat :=
  pending s i r + d.val * (radix ^ i.val * limbValue (s.words.val.drop i.val))

private theorem write_digit (s : StackSum) (i j : Usize) (d r p t : U128) (q : U64)
    (index : i.val = j.val + 1) (bound : j.val < s.words.val.length)
    (value : p.val = radix * r.val + s.words.val[j.val].val)
    (rem : t.val = p.val % d.val) (quot : q.val = p.val / d.val) :
    dividend s i d r = dividend { s with words := s.words.set j q } j d t := by
  have changed := advance s i j d r p t index bound value rem
  unfold dividend
  rw [changed]
  simp only [pending, Std.Array.set_val_eq, List.take_set_of_le (le_refl j.val)]
  have fits : j.val < (s.words.val.set j.val q).length := by simpa using bound
  rw [List.drop_eq_getElem_cons fits, List.getElem_set_self fits,
    List.drop_set_of_lt (Nat.lt_succ_self _), limbValue, quot, index, Nat.pow_succ]
  ring

private theorem divide (s : StackSum) (d r : U128) (i : Usize)
    (width : d.val < radix) (carry : r.val < d.val) (size : i.val ≤ s.words.val.length) :
    ∃ out t, StackSum.cancel_odd_loop2 s d r i = ok (out, t) ∧
      out.negative = s.negative ∧ t.val < d.val ∧
      dividend s i d r = t.val + d.val * limbValue out.words.val := by
  by_cases zero : i = 0#usize
  · subst i
    refine ⟨s, r, ?_, rfl, carry, ?_⟩
    · change loop _ (s, r, 0#usize) = _
      rw [loop.eq_1]
      simp [StackSum.cancel_odd_loop2.body]
    · simp [dividend, pending, limbValue]
  · have positive : 0 < i.val := Nat.pos_of_ne_zero fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨j, sub, jval, _⟩ :=
      spec_imp_exists (Usize.sub_spec (x := i) (y := 1#usize) positive)
    change j.val = i.val - 1 at jval
    have bound : j.val < s.words.val.length := by omega
    obtain ⟨_, atJ, rfl⟩ := spec_imp_exists (Std.Array.index_usize_spec s.words j bound)
    obtain ⟨hi, shift, joined⟩ := pair r s.words.val[j.val] (lt_trans carry width)
    let p := hi ||| core.convert.num.FromU128U64.from s.words.val[j.val]
    have pos := Nat.zero_lt_of_lt carry
    have nz : d.val ≠ 0 := Nat.ne_of_gt pos
    obtain ⟨q, div, qval⟩ := spec_imp_exists (U128.div_spec p nz)
    have small : q.val < radix := by
      rw [qval, Nat.div_lt_iff_lt_mul pos]
      have low := U64.lt_succ_max s.words.val[j.val]
      have high := Nat.mul_le_mul_left radix (Nat.succ_le_of_lt carry)
      rw [Nat.mul_succ] at high
      change p.val = _ at joined
      rw [joined]
      exact lt_of_lt_of_le (Nat.add_lt_add_left low _) high
    let digit := UScalar.cast .U64 q
    have quotient : digit.val = p.val / d.val :=
      (UScalar.cast_val_mod_pow_of_inBounds_eq .U64 q small).trans qval
    obtain ⟨_, update, rfl⟩ := spec_imp_exists (Std.Array.update_spec s.words j digit bound)
    obtain ⟨t, rem, tval⟩ := spec_imp_exists (U128.rem_spec p nz)
    have next : t.val < d.val := by rw [tval]; exact Nat.mod_lt _ pos
    let reduced := { s with words := s.words.set j digit }
    have shorter : j.val ≤ reduced.words.val.length := by
      simpa [reduced, Std.Array.set_val_eq] using bound.le
    obtain ⟨out, last, ran, sign, bounded, equation⟩ := divide reduced d t j width next shorter
    refine ⟨out, last, ?_, sign, bounded, ?_⟩
    · change loop _ (s, r, i) = _
      rw [loop.eq_1]
      have step : StackSum.cancel_odd_loop2.body d s r i = ok (.cont (reduced, t, j)) := by
        dsimp [p] at rem div
        dsimp [digit] at update
        simp only [StackSum.cancel_odd_loop2.body, bne_iff_ne, if_pos zero, sub, shift, atJ,
          lift, bind_tc_ok, div, update, rem]
        rfl
      simp only [step]
      exact ran
    · exact (write_digit s i j d r p t digit (by omega) bound joined tval quotient).trans equation
termination_by i.val
decreasing_by omega

private theorem full (s : StackSum) : WORD_COUNT.val = s.words.val.length := by
  rw [Std.Array.length_eq, WORD_COUNT]

private theorem divide_exact (s : StackSum) (g : U128) (width : g.val < radix)
    (positive : 0 < g.val) (factor : g.val ∣ limbValue s.words.val) :
    ∃ out, StackSum.cancel_odd_loop2 s g 0#u128 WORD_COUNT = ok (out, 0#u128) ∧
      out.negative = s.negative ∧ g.val * limbValue out.words.val = limbValue s.words.val := by
  obtain ⟨out, r, ran, sign, bound, eq⟩ := divide s g 0#u128 WORD_COUNT width positive (full s).le
  simp only [dividend, pending, full s, List.take_length, List.drop_length, limbValue,
    show (0#u128 : U128).val = 0 by rfl, Nat.mul_zero, Nat.add_zero] at eq
  have zero := Nat.mod_eq_zero_of_dvd factor
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound] at zero
  have exactZero : r = 0#u128 := UScalar.eq_of_val_eq zero
  rw [exactZero] at ran
  rw [zero, Nat.zero_add] at eq
  exact ⟨out, ran, sign, eq.symm⟩

private theorem gcd_execution (s : StackSum) (d : U128) (width : d.val < radix)
    (positive : 0 < d.val) :
    ∃ r g, StackSum.cancel_odd_loop0 s d 0#u128 WORD_COUNT = ok (s, r) ∧
      StackSum.cancel_odd_loop1 d r = ok (g, 0#u128) ∧
      g.val = Nat.gcd d.val (limbValue s.words.val) := by
  obtain ⟨r, first, rem⟩ := remainder s d 0#u128 WORD_COUNT width positive (full s).le
  obtain ⟨g, second, val⟩ := euclid d r
  refine ⟨r, g, first, second, ?_⟩
  simp only [pending, full s, List.take_length, show (0#u128 : U128).val = 0 by rfl, Nat.mul_zero,
    Nat.add_zero] at rem
  rw [val, rem, Nat.gcd_comm, ← Nat.gcd_rec]

private theorem lowBit (d : U64) : (d &&& 1#u64).val = d.val % 2 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod d.val 1

/-- Zero and every nonzero even divisor are rejected before any division. -/
theorem even (s : StackSum) (d : U64) (parity : d.val % 2 = 0) :
    s.cancel_odd d = ok none := by
  have zero : d &&& 1#u64 = 0#u64 := UScalar.eq_of_val_eq ((lowBit d).trans parity)
  simp only [StackSum.cancel_odd, lift, bind_tc_ok, zero, if_true]

/-- The extracted routine preserves the sign and divides both full integers
by their greatest common divisor, including a zero numerator. -/
theorem cancel (s : StackSum) (d : U64) (odd : d.val % 2 = 1) :
    ∃ out reduced, s.cancel_odd d = ok (some (out, reduced)) ∧ out.negative = s.negative ∧
      let g := Nat.gcd d.val (limbValue s.words.val)
      g * limbValue out.words.val = limbValue s.words.val ∧ g * reduced.val = d.val := by
  have low : d &&& 1#u64 ≠ 0#u64 := by
    intro h
    have z : (d &&& 1#u64).val = 0 := congrArg UScalar.val h
    rw [lowBit, odd] at z
    contradiction
  simp only [StackSum.cancel_odd, lift, bind_tc_ok, if_neg low]
  by_cases one : d = 1#u64
  · subst d
    refine ⟨s, 1#u64, ?_, rfl, ?_, ?_⟩
    · rw [if_pos rfl]
    · change Nat.gcd 1 _ * _ = _
      simp
    · change Nat.gcd 1 _ * 1 = 1
      simp
  · let wide := core.convert.num.FromU128U64.from d
    have widen : wide.val = d.val := core.convert.num.FromU128U64.from_val_eq d
    have pos : 0 < d.val := by omega
    have fits : d.val < radix := U64.lt_succ_max d
    obtain ⟨r, g, first, second, gcd⟩ :=
      gcd_execution s wide (widen ▸ fits) (widen ▸ pos)
    rw [widen] at gcd
    have gd : g.val ∣ d.val := gcd.symm ▸ Nat.gcd_dvd_left _ _
    have gs : g.val ∣ limbValue s.words.val := gcd.symm ▸ Nat.gcd_dvd_right _ _
    have positive : 0 < g.val := by rw [gcd]; exact Nat.gcd_pos_of_pos_left _ pos
    have bounded : g.val < radix := lt_of_le_of_lt (Nat.le_of_dvd pos gd) fits
    have cast := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 g bounded
    have nz : (UScalar.cast .U64 g).val ≠ 0 := by rw [cast]; exact Nat.ne_of_gt positive
    obtain ⟨reduced, divideD, value⟩ := spec_imp_exists (U64.div_spec d nz)
    have eq : g.val * reduced.val = d.val := by rw [value, cast]; exact Nat.mul_div_cancel' gd
    dsimp [wide] at first second
    by_cases unit : g = 1#u128
    · subst g
      refine ⟨s, reduced, ?_, rfl, ?_, ?_⟩
      · simp [one, first, second, divideD]
      · rw [← gcd]
        exact Nat.one_mul _
      · rwa [← gcd]
    · obtain ⟨out, ran, sign, exactN⟩ := divide_exact s g bounded positive gs
      refine ⟨out, reduced, ?_, sign, ?_, ?_⟩
      · have nonunit : g.val ≠ 1 := fun h => unit (UScalar.eq_of_val_eq h)
        simp [one, first, second, nonunit, ran, divideD]
      · rwa [← gcd]
      · rwa [← gcd]

noncomputable section

/-- Signed value for a common unit, such as the smallest subnormal. -/
def amount (s : StackSum) (u : ℝ) : ℝ :=
  (if s.negative then -u else u) * limbValue s.words.val

private theorem reduce (s : StackSum) (d : U64) (odd : d.val % 2 = 1) (u : ℝ) :
    ∃ out reduced, s.cancel_odd d = ok (some (out, reduced)) ∧
      reduced.val % 2 = 1 ∧ amount out u * d.val = amount s u * reduced.val := by
  obtain ⟨out, reduced, ran, sign, mag, denom⟩ := cancel s d odd
  have parity : reduced.val % 2 = 1 := by
    rw [← denom, Nat.mul_mod] at odd
    by_contra h
    have even : reduced.val % 2 = 0 := by omega
    simp [even] at odd
  refine ⟨out, reduced, ran, parity, ?_⟩
  generalize Nat.gcd d.val (limbValue s.words.val) = g at mag denom
  unfold amount
  rw [sign, ← denom, ← mag]
  push_cast
  ring

private theorem reduce_pair (s : StackSum) (d e : U64)
    (hd : d.val % 2 = 1) (he : e.val % 2 = 1) (u : ℝ) :
    ∃ part out x y,
      s.cancel_odd d = ok (some (part, x)) ∧ part.cancel_odd e = ok (some (out, y)) ∧
      x.val % 2 = 1 ∧ y.val % 2 = 1 ∧
      amount out u * d.val * e.val = amount s u * x.val * y.val := by
  obtain ⟨part, x, first, px, left⟩ := reduce s d hd u
  obtain ⟨out, y, second, py, right⟩ := reduce part e he u
  refine ⟨part, out, x, y, first, second, px, py, ?_⟩
  rw [mul_right_comm, right, mul_right_comm, left]

/-- Reduce by the odd parts of area and load separately. The four
captured calls preserve the sum, including repeated common factors.
Scaling and accumulation here are real operations. -/
theorem plus (a b c : StackSum) (d e : U64) (u area load : ℝ)
    (positive : 0 < amount b u) (hd : d.val % 2 = 1) (he : e.val % 2 = 1)
    (ha : 0 < area) (hl : 0 < load) :
    ∃ part term x y rest multiple h k,
      c.cancel_odd d = ok (some (part, x)) ∧ part.cancel_odd e = ok (some (term, y)) ∧
      b.cancel_odd x = ok (some (rest, h)) ∧ rest.cancel_odd y = ok (some (multiple, k)) ∧
      let scaled := amount term u * (d.val / area) * (e.val / load)
      let top := amount a u * h.val * k.val + scaled * amount multiple u
      let bottom := amount multiple u * x.val * y.val
      let total := amount a u / amount b u + amount c u / area / load
      0 < bottom ∧ top / bottom = total ∧ (top = 0 ↔ total = 0) := by
  obtain ⟨part, term, x, y, first, second, px, py, num⟩ := reduce_pair c d e hd he u
  obtain ⟨rest, multiple, h, k, third, fourth, ph, pk, den⟩ := reduce_pair b x y px py u
  have hp : 0 < (h.val : ℝ) := by exact_mod_cast (show 0 < h.val by omega)
  have kp : 0 < (k.val : ℝ) := by exact_mod_cast (show 0 < k.val by omega)
  have pos : 0 < amount multiple u * x.val * y.val := by
    rw [den]
    exact mul_pos (mul_pos positive hp) kp
  refine ⟨part, term, x, y, rest, multiple, h, k, first, second, third, fourth, ?_⟩
  intro scaled top bottom total
  have sum : top / bottom = total := by
    apply (div_eq_iff pos.ne').mpr
    dsimp only [top, scaled, total]
    rw [add_mul]
    congr 1
    · rw [den]
      field_simp
    · calc
        _ = (amount term u * d.val * e.val) * amount multiple u / area / load := by field_simp
        _ = _ := by rw [num]; ring
  exact ⟨pos, sum, by rw [← sum, div_eq_zero_iff, or_iff_left pos.ne']⟩

private theorem all_zero (words : List U64) :
    limbValue words = 0 ↔ words = List.replicate words.length 0#u64 := by
  induction words with
  | nil => simp [limbValue]
  | cons head tail ih =>
    have zero : head.val = 0 ↔ head = 0#u64 :=
      ⟨fun h => UScalar.eq_of_val_eq h, fun h => congrArg UScalar.val h⟩
    simp only [limbValue, Nat.add_eq_zero_iff, Nat.mul_eq_zero, zero, ih, List.length_cons,
      List.replicate_succ, List.cons.injEq, show (2 : Nat)^64 ≠ 0 by decide, false_or]

/-- The zero test reads every word. Either stored sign denotes zero. -/
theorem is_zero (s : StackSum) (u : ℝ) (hu : 0 < u) :
    amount s u = 0 ↔ s.words.val = List.replicate 34 0#u64 := by
  have signed : (if s.negative then -u else u) ≠ 0 := by split <;> simp [hu.ne']
  rw [amount, mul_eq_zero, or_iff_right signed, Nat.cast_eq_zero, all_zero, Std.Array.length_eq]
  rfl

set_option exponentiation.threshold 1074 in
/-- The packed binary64 denominator used to start or restart a sum is one. -/
theorem initial_denominator :
    ∃ words, MaxWideMagnitudeSource.sum.magnitude_words 0x3ff0000000000000#u64 = ok words ∧
      amount ⟨words, false⟩ ((2 : ℝ) ^ 1074)⁻¹ = 1 := by
  obtain ⟨words, ran, val⟩ := magnitude_words_execution 0x3ff0000000000000#u64
    (by unfold Max.CompactBinary64.FiniteWord; decide)
  refine ⟨words, ran, ?_⟩
  have units : limbValue words.val = 2 ^ 1074 := val.trans (by decide)
  change ((2 : ℝ) ^ 1074)⁻¹ * (limbValue words.val : ℝ) = 1
  rw [units, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]

end

end Max.Field.PortQuotient

/-- info: 'Max.Field.PortQuotient.cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.PortQuotient.cancel

/-- info: 'Max.Field.PortQuotient.even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.PortQuotient.even

/-- info: 'Max.Field.PortQuotient.plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.PortQuotient.plus

/-- info: 'Max.Field.PortQuotient.is_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.PortQuotient.is_zero

/-- info: 'Max.Field.PortQuotient.initial_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.PortQuotient.initial_denominator
