import Max.Arithmetic.CheckedRefinementOrder

/-! A preflight on term counts and word heights that excludes refusal.

Hypothesis ledger. `Bounded w A B` means `w` is valid with `|n| ≤ A` and `d ≤ B`.
* R6 proved for `checked_dot` (`dot_preflight`, hypotheses `DotPreflight`): every address
  `offset + i * stride` for `i < right.length` lies in `left`; every left read is
  `Bounded _ A B` and every right read `Bounded _ C E`; with `N = A * C` and `M = B * E`,
  `N ≤ 2^127 - 1`, `M ≤ 2^127 - 1`, `k * N * M ^ k ≤ 2^127 - 1` and `M ^ k ≤ 2^127 - 1` for
  `k = right.length`. Then the extracted loop returns a word `Bounded _ (k * N * M ^ k) (M ^ k)`.
  The address clause is necessary: `dot_heights_alone` meets every other clause and fails
  with an out-of-bounds read.
* R6 proved for `balanced_column` (`balance_preflight`): for `Bounded work A B` and
  `Bounded reaction C E` with cross sum `A * E + C * B ≤ 2^127 - 1` and denominator product
  `B * E ≤ 2^127 - 1`, the check returns a verdict. The product clause is necessary:
  `balance_cross_sum_alone` has a fitting cross sum and refuses. Composing this with
  `dot_preflight` for the three column dot products of `Trial::equilibrium` is not stated.
* R6 proved for one row of `energy_from` (`energy_row_preflight`): the product of a bounded
  field entry and a bounded row action, then its addition to a bounded subtotal, under the
  stated cross-sum and product bounds. The whole loop is not covered.
* R6 conservative: `dot_preflight_conservative`. With wire denominators `2^64 - 1` the
  preflight's `M ^ 2 ≤ 2^127 - 1` fails, yet the extracted `checked_dot` returns
  `2/(2^64 - 1)`. Kernel-level, like every instance in this module. -/

namespace Max.CheckedRefinementPreflight

open Aeneas Aeneas.Std Result WP ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxEllipsoidCurlSource.patch_curl.chain.kernel
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic
open CheckedRefinementWords
open WhitneyChainKernelSoundness (entry)
open WhitneyChainKernelEval (dotRun)

set_option autoImplicit false

/-- A valid word with numerator magnitude at most `A` and denominator at most `B`. -/
def Bounded (w : Rational) (A B : ℤ) : Prop :=
  Valid w ∧ |w.numerator.val| ≤ A ∧ w.denominator.val ≤ B

private theorem value_mul (x y : Rational) :
    value x * value y = ((x.numerator.val * y.numerator.val : ℤ) : ℚ) /
      ((x.denominator.val * y.denominator.val : ℤ) : ℚ) := by
  unfold value
  push_cast
  rw [div_mul_div_comm]

private theorem value_add (x y : Rational) (hx : Valid x) (hy : Valid y) :
    value x + value y = ((x.numerator.val * y.denominator.val +
      y.numerator.val * x.denominator.val : ℤ) : ℚ) /
      ((x.denominator.val * y.denominator.val : ℤ) : ℚ) := by
  have dx : (x.denominator.val : ℚ) ≠ 0 := by exact_mod_cast (show 0 < x.denominator.val from hx).ne'
  have dy : (y.denominator.val : ℚ) ≠ 0 := by exact_mod_cast (show 0 < y.denominator.val from hy).ne'
  unfold value
  push_cast
  field_simp

/-- Bounded `mul`: products of the bounds within range never refuse. -/
theorem mul_bounded {x y : Rational} {A B C E : ℤ} (hx : Bounded x A B) (hy : Bounded y C E)
    (hn : A * C ≤ 2 ^ 127 - 1) (hd : B * E ≤ 2 ^ 127 - 1) :
    ∃ out, x.mul y = ok (some out) ∧ Bounded out (A * C) (B * E) := by
  obtain ⟨vx, nx, dx⟩ := hx
  obtain ⟨vy, ny, dy⟩ := hy
  have dxp : 0 < x.denominator.val := vx
  have dyp : 0 < y.denominator.val := vy
  have pn : |x.numerator.val| * |y.numerator.val| ≤ A * C :=
    mul_le_mul nx ny (abs_nonneg _) ((abs_nonneg _).trans nx)
  have pd : x.denominator.val * y.denominator.val ≤ B * E :=
    mul_le_mul dx dy dyp.le (dxp.le.trans dx)
  obtain ⟨out, run⟩ := mul_safe vx vy (pn.trans hn) (pd.trans hd)
  rcases mul_spec vx vy with ⟨h, -⟩ | ⟨o, h, -, normal, val⟩
  · rw [run] at h; cases h
  rw [run] at h
  cases h
  have b := normal_bound normal (mul_pos vx vy) ((val.trans (value_mul x y)))
  refine ⟨out, run, normal.valid, ?_, b.2.trans pd⟩
  rw [abs_mul] at b
  exact b.1.trans pn

/-- Bounded `add`: the cross sum and the denominator product of the bounds within range. -/
theorem add_bounded {x y : Rational} {A B C E : ℤ} (hx : Bounded x A B) (hy : Bounded y C E)
    (hn : A * E + C * B ≤ 2 ^ 127 - 1) (hd : B * E ≤ 2 ^ 127 - 1) :
    ∃ out, x.add y = ok (some out) ∧ Bounded out (A * E + C * B) (B * E) := by
  obtain ⟨vx, nx, dx⟩ := hx
  obtain ⟨vy, ny, dy⟩ := hy
  have dxp : 0 < x.denominator.val := vx
  have dyp : 0 < y.denominator.val := vy
  have B1 : 1 ≤ B := by omega
  have E1 : 1 ≤ E := by omega
  have A0 : 0 ≤ A := (abs_nonneg _).trans nx
  have C0 : 0 ≤ C := (abs_nonneg _).trans ny
  have c1 : |x.numerator.val| * y.denominator.val ≤ A * E := mul_le_mul nx dy dyp.le A0
  have c2 : |y.numerator.val| * x.denominator.val ≤ C * B := mul_le_mul ny dx dxp.le C0
  have pd : x.denominator.val * y.denominator.val ≤ B * E := mul_le_mul dx dy dyp.le (by omega)
  obtain ⟨out, run⟩ := add_safe vx vy (by linarith) (pd.trans hd)
  rcases add_spec vx vy with ⟨h, -⟩ | ⟨o, h, -, val, form⟩
  · rw [run] at h; cases h
  rw [run] at h
  cases h
  have AE : A ≤ A * E := le_mul_of_one_le_right A0 E1
  have CB : C ≤ C * B := le_mul_of_one_le_right C0 B1
  have BE : B ≤ B * E := le_mul_of_one_le_right (by omega) E1
  have EB : E ≤ B * E := le_mul_of_one_le_left (by omega) B1
  rcases form with ⟨-, rfl⟩ | ⟨-, rfl⟩ | normal
  · exact ⟨out, run, vy, by nlinarith, by omega⟩
  · exact ⟨out, run, vx, by nlinarith, by omega⟩
  · have b := normal_bound normal (mul_pos vx vy) (val.trans (value_add x y vx vy))
    refine ⟨out, run, normal.valid, b.1.trans ?_, b.2.trans pd⟩
    calc |x.numerator.val * y.denominator.val + y.numerator.val * x.denominator.val|
        ≤ |x.numerator.val * y.denominator.val| + |y.numerator.val * x.denominator.val| :=
          abs_add_le _ _
      _ = |x.numerator.val| * y.denominator.val + |y.numerator.val| * x.denominator.val := by
          rw [abs_mul, abs_mul, abs_of_pos dyp, abs_of_pos dxp]
      _ ≤ A * E + C * B := add_le_add c1 c2

/-- The preflight predicate of a strided dot product. -/
structure DotPreflight (left : Slice Rational) (offset stride : Usize) (right : Slice Rational)
    (A B C E : ℤ) : Prop where
  addresses : ∀ i < right.length, offset.val + i * stride.val < left.length
  leftBound : ∀ i < right.length,
    Bounded (left.val[offset.val + i * stride.val]?.getD Rational.ZERO) A B
  rightBound : ∀ i < right.length, Bounded (right.val[i]?.getD Rational.ZERO) C E
  products : A * C ≤ 2 ^ 127 - 1 ∧ B * E ≤ 2 ^ 127 - 1
  sum : (right.length : ℤ) * (A * C) * (B * E) ^ right.length ≤ 2 ^ 127 - 1
  denominator : (B * E) ^ right.length ≤ 2 ^ 127 - 1

private theorem read_word {α : Type} (xs : Slice α) (i : Usize) (fallback : α)
    (h : i.val < xs.length) : xs.index_usize i = ok (xs.val[i.val]?.getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private theorem advance_index (i : Usize) {limit : Nat} (within : i.val < limit)
    (fits : limit ≤ Usize.max) : ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

theorem Bounded.mono {w : Rational} {A B A' B' : ℤ} (h : Bounded w A B) (ha : A ≤ A')
    (hb : B ≤ B') : Bounded w A' B' :=
  ⟨h.1, h.2.1.trans ha, h.2.2.trans hb⟩

/-- One preflighted step of the running total. -/
private theorem sum_step {N M P : ℤ} {i len : ℕ} (N0 : 0 ≤ N) (M1 : 1 ≤ M) (hi : i + 1 ≤ len)
    (hP : P = M ^ i) (fits : (len : ℤ) * N * M ^ len ≤ 2 ^ 127 - 1) :
    (i : ℤ) * N * P * M + N * P ≤ ((i + 1 : ℕ) : ℤ) * N * M ^ (i + 1) ∧
      ((i + 1 : ℕ) : ℤ) * N * M ^ (i + 1) ≤ 2 ^ 127 - 1 := by
  have P1 : 1 ≤ P := hP ▸ one_le_pow₀ M1
  have NP : 0 ≤ N * P := mul_nonneg N0 (by omega)
  have grow : M ^ (i + 1) ≤ M ^ len := pow_le_pow_right₀ M1 hi
  have e : ((i + 1 : ℕ) : ℤ) * N * M ^ (i + 1) = (i : ℤ) * N * P * M + N * P * M := by
    rw [hP, pow_succ]; push_cast; ring
  refine ⟨by rw [e]; nlinarith, ?_⟩
  calc ((i + 1 : ℕ) : ℤ) * N * M ^ (i + 1) ≤ (len : ℤ) * N * M ^ len := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) N0) grow
          (by positivity) (mul_nonneg (by positivity) N0)
    _ ≤ 2 ^ 127 - 1 := fits

/-- R6 proved for `checked_dot`. The preflight excludes refusal and bounds the result. -/
theorem dot_preflight {left right : Slice Rational} {offset stride : Usize} {A B C E : ℤ}
    (pre : DotPreflight left offset stride right A B C E) :
    ∃ out, checked_dot left offset stride right = ok (some out) ∧
      Bounded out (right.length * (A * C) * (B * E) ^ right.length) ((B * E) ^ right.length) := by
  have step : ∀ (total : Rational) (i : Usize), i.val < right.length →
      Bounded total (i.val * (A * C) * (B * E) ^ i.val) ((B * E) ^ i.val) →
      ∃ next j, checked_dot_loop.body left offset stride right total i = ok (cont (next, j)) ∧
        j.val = i.val + 1 ∧
        Bounded next (((i.val + 1 : ℕ) : ℤ) * (A * C) * (B * E) ^ (i.val + 1))
          ((B * E) ^ (i.val + 1)) := by
    intro total i inside ht
    have bound := pre.addresses i.val inside
    have fits : left.length ≤ Usize.max := left.length_ineq
    obtain ⟨shift, hshift, shiftVal⟩ :=
      spec_imp_exists (Usize.mul_spec (x := i) (y := stride) (by omega))
    obtain ⟨pos, hpos, posVal⟩ :=
      spec_imp_exists (Usize.add_spec (x := offset) (y := shift) (by omega))
    have address : pos.val = offset.val + i.val * stride.val := by omega
    obtain ⟨j, hj, inc⟩ := advance_index i inside right.length_ineq
    have readX : left.index_usize pos = ok (left.val[pos.val]?.getD Rational.ZERO) :=
      read_word left pos Rational.ZERO (by omega)
    have readY : right.index_usize i = ok (right.val[i.val]?.getD Rational.ZERO) :=
      read_word right i Rational.ZERO inside
    have bx := pre.leftBound i.val inside
    rw [← address] at bx
    have by' := pre.rightBound i.val inside
    obtain ⟨t, ht', bt⟩ := mul_bounded bx by' pre.products.1 pre.products.2
    have B1 : 1 ≤ B := by have := bx.1; have := bx.2.2; unfold Valid at *; omega
    have E1 : 1 ≤ E := by have := by'.1; have := by'.2.2; unfold Valid at *; omega
    have M1 : 1 ≤ B * E := one_le_mul_of_one_le_of_one_le B1 E1
    have N0 : 0 ≤ A * C := mul_nonneg ((abs_nonneg _).trans bx.2.1) ((abs_nonneg _).trans by'.2.1)
    obtain ⟨sumLe, sumFits⟩ := sum_step (i := i.val) (len := right.length) N0 M1 (by omega) rfl
      pre.sum
    have denFits : (B * E) ^ i.val * (B * E) ≤ 2 ^ 127 - 1 := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ M1 (by omega)).trans pre.denominator
    obtain ⟨next, hn, bn⟩ := add_bounded ht bt (sumLe.trans sumFits) denFits
    refine ⟨next, j, ?_, inc, bn.mono sumLe (by rw [pow_succ])⟩
    simp only [checked_dot_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true, hshift,
      hpos, readX, readY, ht', hn, hj, bind_tc_ok]
  have run : ∀ (k : ℕ) (total : Rational) (i : Usize), i.val + k = right.length →
      Bounded total (i.val * (A * C) * (B * E) ^ i.val) ((B * E) ^ i.val) →
      ∃ out, loop (fun s => checked_dot_loop.body left offset stride right s.1 s.2) (total, i) =
        ok (some out) ∧
        Bounded out (right.length * (A * C) * (B * E) ^ right.length)
          ((B * E) ^ right.length) := by
    intro k
    induction k with
    | zero =>
      intro total i hi ht
      have endAt : i.val = right.length := by omega
      refine ⟨total, ?_, by rw [← endAt]; exact ht⟩
      rw [loop.eq_1]
      simp [checked_dot_loop.body, UScalar.lt_equiv, endAt]
    | succ k ih =>
      intro total i hi ht
      obtain ⟨next, j, hb, hj, bn⟩ := step total i (by omega) ht
      rw [loop.eq_1, hb]
      exact ih next j (by omega) (by rw [hj]; exact_mod_cast bn)
  have zero : Bounded Rational.ZERO (((0#usize : Usize).val : ℤ) * (A * C) *
      (B * E) ^ (0#usize : Usize).val) ((B * E) ^ (0#usize : Usize).val) := by
    rw [show (0#usize : Usize).val = 0 by rfl]
    norm_num [Bounded, Valid, Rational.ZERO]
  exact run right.length Rational.ZERO 0#usize (by rw [show (0#usize : Usize).val = 0 by rfl]; simp)
    zero

/-- R6 proved for `balanced_column`: bounded work and reaction with cross sum and denominator
product at most `2^127 - 1` return a verdict. -/
theorem balance_preflight {action work reaction : Rational} {A B C E : ℤ}
    (hw : Bounded work A B) (hr : Bounded reaction C E)
    (hn : A * E + C * B ≤ 2 ^ 127 - 1) (hd : B * E ≤ 2 ^ 127 - 1) :
    ∃ b, balanced_column action work reaction = ok (some b) := by
  obtain ⟨force, run, -⟩ := add_bounded hw hr hn hd
  by_cases h : action.numerator = force.numerator
  · exact ⟨decide (action.denominator = force.denominator),
      by simp [balanced_column, run, Rational.same, h]⟩
  · exact ⟨false, by simp [balanced_column, run, Rational.same, h]⟩

/-- R6 proved for one row of `energy_from`: under the stated product, cross-sum and
denominator bounds, the bounded field entry times the bounded row action, then its addition to
the bounded subtotal, return words. -/
theorem energy_row_preflight {total entry action : Rational} {P Q C E A B : ℤ}
    (ht : Bounded total P Q) (he : Bounded entry C E) (ha : Bounded action A B)
    (hm : C * A ≤ 2 ^ 127 - 1 ∧ E * B ≤ 2 ^ 127 - 1)
    (hn : P * (E * B) + C * A * Q ≤ 2 ^ 127 - 1) (hd : Q * (E * B) ≤ 2 ^ 127 - 1) :
    ∃ term next, entry.mul action = ok (some term) ∧ total.add term = ok (some next) ∧
      Bounded next (P * (E * B) + C * A * Q) (Q * (E * B)) := by
  obtain ⟨term, rm, bm⟩ := mul_bounded he ha hm.1 hm.2
  obtain ⟨next, ra, ba⟩ := add_bounded ht bm hn hd
  exact ⟨term, next, rm, ra, ba⟩

private def slice2 (x y : Rational) : Slice Rational := ⟨[x, y], by simp only [Usize.max]; scalar_tac⟩

/-- R6 conservative. The wire terms `1/(2^64 - 1)` fail the preflight, since
`(2^64 - 1)^2 > 2^127 - 1`, yet `checked_dot` returns `2/(2^64 - 1)`. Kernel-level: the left
operand stands for a table row, whose reachability is not established. -/
theorem dot_preflight_conservative :
    ¬ ((w64m.val * 1) ^ 2 ≤ 2 ^ 127 - 1) ∧
      returns (checked_dot (slice2 ⟨1#i128, w64m⟩ ⟨1#i128, w64m⟩) 0#usize 1#usize
        (slice2 ⟨1#i128, 1#i128⟩ ⟨1#i128, 1#i128⟩)) 2 (2 ^ 64 - 1) = true := by
  refine ⟨by decide +kernel, ?_⟩
  rw [← (dotRun _ _ _ _).property]
  decide +kernel

private def slice1 (x : Rational) : Slice Rational := ⟨[x], by simp only [Usize.max]; scalar_tac⟩

private def failsOutOfBounds (r : Result (Option Rational)) : Bool :=
  match r with
  | fail .arrayOutOfBounds => true
  | _ => false

/-- The address clause of `DotPreflight` is needed. One left word `1` and two right words `1`
meet every height and length clause (the missing left read defaults to `ZERO` in the
predicate), yet the extracted `checked_dot` fails with an out-of-bounds read. -/
theorem dot_heights_alone :
    ¬ (∀ i < 2, (0#usize : Usize).val + i * (1#usize : Usize).val < 1) ∧
      (∀ i < 2, Bounded (([⟨1#i128, 1#i128⟩] : List Rational)[(0#usize : Usize).val +
        i * (1#usize : Usize).val]?.getD Rational.ZERO) 1 1) ∧
      (∀ i < 2, Bounded (([⟨1#i128, 1#i128⟩, ⟨1#i128, 1#i128⟩] : List Rational)[i]?.getD
        Rational.ZERO) 1 1) ∧
      (1 * 1 ≤ (2 ^ 127 - 1 : ℤ) ∧ 1 * 1 ≤ (2 ^ 127 - 1 : ℤ)) ∧
      ((2 : ℤ) * (1 * 1) * (1 * 1) ^ 2 ≤ 2 ^ 127 - 1) ∧ ((1 * 1 : ℤ) ^ 2 ≤ 2 ^ 127 - 1) ∧
      failsOutOfBounds (checked_dot (slice1 ⟨1#i128, 1#i128⟩) 0#usize 1#usize
        (slice2 ⟨1#i128, 1#i128⟩ ⟨1#i128, 1#i128⟩)) = true := by
  refine ⟨by decide, by unfold Bounded Valid; decide +kernel, by unfold Bounded Valid; decide +kernel,
    by norm_num, by norm_num, by norm_num, ?_⟩
  rw [← (dotRun _ _ _ _).property]
  decide +kernel

private def balanceRefused (r : Result (Option Bool)) : Bool :=
  match r with
  | ok none => true
  | _ => false

/-- The denominator-product clause of `balance_preflight` is needed. The words `1/(2^64 - 1)`
and `1/(2^64 - 2)` have cross sum `(2^64 - 2) + (2^64 - 1)` in range, but their coprime
denominators need the aligned denominator `(2^64 - 1)(2^64 - 2)`, out of range, so the check
refuses. -/
theorem balance_cross_sum_alone :
    (1 : ℤ) * 18446744073709551614 + 1 * 18446744073709551615 ≤ 2 ^ 127 - 1 ∧
      ¬ ((18446744073709551615 : ℤ) * 18446744073709551614 ≤ 2 ^ 127 - 1) ∧
      balanceRefused (balanced_column ⟨0#i128, 1#i128⟩ ⟨1#i128, w64m⟩
        ⟨1#i128, 18446744073709551614#i128⟩) = true := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [← (WhitneyChainKernelEval.balanceRun _ _ _).property]
  decide +kernel

end Max.CheckedRefinementPreflight

/-- info: 'Max.CheckedRefinementWords.normal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementWords.normal_bound

/-- info: 'Max.CheckedRefinementPreflight.mul_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementPreflight.mul_bounded

/-- info: 'Max.CheckedRefinementPreflight.add_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementPreflight.add_bounded

/-- info: 'Max.CheckedRefinementPreflight.dot_preflight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementPreflight.dot_preflight

/-- info: 'Max.CheckedRefinementPreflight.balance_preflight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementPreflight.balance_preflight

/-- info: 'Max.CheckedRefinementPreflight.energy_row_preflight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementPreflight.energy_row_preflight

/-- info: 'Max.CheckedRefinementPreflight.dot_preflight_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementPreflight.dot_preflight_conservative

/-- info: 'Max.CheckedRefinementPreflight.dot_heights_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementPreflight.dot_heights_alone

/-- info: 'Max.CheckedRefinementPreflight.balance_cross_sum_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementPreflight.balance_cross_sum_alone
