import Max.BackwardEuler.BackwardEulerWindowArithmetic
import Max.BackwardEuler.BackwardEulerDeadlineCutoff
import Max.BackwardEuler.SwitchedQuadraticReadCaptureLoop

/-! # Directed Taylor enclosures from native window replay -/

namespace Max.BackwardEulerWindowTaylor

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.LossRelative (taylorLower taylorUpper exp_le_taylorUpper)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff loop_post)

set_option autoImplicit false
noncomputable section

/-- A stage that propagates arithmetic refusal must have produced a value. -/
theorem passed_some {α β : Type} {stage : Result (Option α)}
    {next : Option α → Result (Option β)} {out : β}
    (run : (stage >>= next) = ok (some out)) (none_case : next none = ok none) :
    ∃ a, stage = ok (some a) ∧ next (some a) = ok (some out) := by
  obtain ⟨(a | a), eqn, rest⟩ := bind_ok_iff.mp run
  · rw [none_case] at rest
    cases rest
  · exact ⟨a, eqn, rest⟩

private theorem div_factor {a b c : U128} (run : a / b = ok c) (hb : 0 < b.val)
    (dvd : b.val ∣ a.val) : (c.val : ℝ) * (b.val : ℝ) = a.val := by
  obtain ⟨q, quotient, factor⟩ := divide_exact a b hb dvd
  rw [run] at quotient
  cases quotient
  exact_mod_cast factor

private theorem real_value (x : Fraction) :
    (fractionValue x : ℝ) = (x.numerator.val : ℝ) / x.denominator.val := by
  simp [fractionValue]

private theorem numerator_factor (x : Fraction) (q b : U128)
    (factor : (q.val : ℝ) * (b.val : ℝ) = x.numerator.val) :
    (fractionValue { x with numerator := q } : ℝ) * (b.val : ℝ) = fractionValue x := by
  rw [real_value, real_value]
  change (q.val : ℝ) / x.denominator.val * (b.val : ℝ) = (x.numerator.val : ℝ) / x.denominator.val
  rw [div_mul_eq_mul_div, factor]

/-- Cancellation in the native recurrence preserves its exact real value. -/
private theorem term_spec {term x out : Fraction} {d : U128}
    (ht : fractionValid term) (hx : fractionValid x) (hd : 0 < d.val)
    (run : taylor_term term x d = ok (some out)) :
    fractionValid out ∧
      (fractionValue out : ℝ) = (fractionValue term : ℝ) * (fractionValue x : ℝ) / d.val := by
  unfold taylor_term at run
  obtain ⟨ct, ctRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨dd, ddRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨cx, cxRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨nt, ntRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨nx, nxRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨p, productRun, run⟩ := passed_some run rfl
  obtain ⟨last, lastRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨den, denRun, run⟩ := passed_some run rfl
  cases run
  obtain ⟨_, ctEq, ctVal⟩ := gcd_spec term.numerator d
  rw [ctRun] at ctEq
  cases ctEq
  have ctp : 0 < ct.val := ctVal ▸ Nat.gcd_pos_of_pos_right _ hd
  have ddFactor := div_factor ddRun ctp (ctVal ▸ Nat.gcd_dvd_right _ _)
  have ddp : 0 < dd.val := by
    by_contra! hz
    have h : dd.val = 0 := Nat.eq_zero_of_le_zero hz
    have zero : (d.val : ℝ) = 0 := by simpa [h] using ddFactor.symm
    exact hd.ne' (by exact_mod_cast zero)
  obtain ⟨_, cxEq, cxVal⟩ := gcd_spec x.numerator dd
  rw [cxRun] at cxEq
  cases cxEq
  have cxp : 0 < cx.val := cxVal ▸ Nat.gcd_pos_of_pos_right _ ddp
  have lastFactor := div_factor lastRun cxp (cxVal ▸ Nat.gcd_dvd_right _ _)
  have lastp : 0 < last.val := by
    by_contra! hz
    have h : last.val = 0 := Nat.eq_zero_of_le_zero hz
    have zero : (dd.val : ℝ) = 0 := by simpa [h] using lastFactor.symm
    exact ddp.ne' (by exact_mod_cast zero)
  have tFactor := numerator_factor term nt ct (div_factor ntRun ctp (ctVal ▸ Nat.gcd_dvd_left _ _))
  have xFactor := numerator_factor x nx cx (div_factor nxRun cxp (cxVal ▸ Nat.gcd_dvd_left _ _))
  obtain ⟨hp, productValue⟩ := mul_spec (x := { term with numerator := nt })
    (y := { x with numerator := nx }) ht hx productRun
  have pReal : (fractionValue p : ℝ) = (fractionValue { term with numerator := nt } : ℝ) *
      (fractionValue { x with numerator := nx } : ℝ) := by exact_mod_cast productValue
  have denValue := checked_mul_of_some (Result.ok.inj denRun)
  have denPos : fractionValid { p with denominator := den } := by
    change 0 < den.val
    rw [denValue]
    exact Nat.mul_pos hp lastp
  refine ⟨denPos, (eq_div_iff (by exact_mod_cast hd.ne')).mpr ?_⟩
  have scale : (fractionValue { p with denominator := den } : ℝ) * (last.val : ℝ) =
      fractionValue p := by
    rw [real_value, real_value]
    change (p.numerator.val : ℝ) / den.val * (last.val : ℝ) =
      (p.numerator.val : ℝ) / p.denominator.val
    rw [denValue, Nat.cast_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ (by exact_mod_cast lastp.ne')]
  calc
    _ = ((fractionValue { p with denominator := den } : ℝ) * last.val) * ct.val * cx.val := by
      rw [← ddFactor, ← lastFactor]
      ring
    _ = (fractionValue term : ℝ) * (fractionValue x : ℝ) := by
      rw [scale, pReal, ← tFactor, ← xFactor]
      ring

private def seriesTerm (x : ℝ) (i : ℕ) : ℝ := x ^ i / (i.factorial : ℝ)

private theorem seriesTerm_succ (x : ℝ) (i : ℕ) :
    seriesTerm x i * x / ((i : ℝ) + 1) = seriesTerm x (i + 1) := by
  rw [seriesTerm, seriesTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
    div_mul_eq_mul_div, div_div, mul_comm ((i.factorial : ℝ))]

private theorem sum_and_term_spec {x lower term : Fraction} {order : U32} (hx : fractionValid x)
    (run : taylor_sum_and_term x order = ok (some (lower, term))) :
    fractionValid lower ∧ fractionValid term ∧
      (fractionValue lower : ℝ) = taylorLower order.val (fractionValue x) ∧
      (fractionValue term : ℝ) = seriesTerm (fractionValue x) order.val := by
  unfold taylor_sum_and_term at run
  split at run
  · cases run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨oneValid, oneValue⟩ := whole_spec oneRun
  have oneReal : (fractionValue one : ℝ) = 1 := by exact_mod_cast oneValue
  let v : ℝ := fractionValue x
  let invariant (s : Fraction × Fraction × U32) : Prop :=
    fractionValid s.1 ∧ fractionValid s.2.1 ∧
      0 < s.2.2.val ∧ s.2.2.val ≤ order.val + 1 ∧
      (fractionValue s.1 : ℝ) = taylorLower (s.2.2.val - 1) v ∧
      (fractionValue s.2.1 : ℝ) = seriesTerm v (s.2.2.val - 1)
  let post (o : Option (Fraction × Fraction)) : Prop := ∀ a b, o = some (a, b) →
    fractionValid a ∧ fractionValid b ∧ (fractionValue a : ℝ) = taylorLower order.val v ∧
      (fractionValue b : ℝ) = seriesTerm v order.val
  refine loop_post
    (fun (a, b, d) => taylor_sum_and_term_loop.body x order a b d)
    (fun s : Fraction × Fraction × U32 => order.val + 1 - s.2.2.val)
    invariant post ?_ ?_ (one, one, 1#u32) ?_ _ run lower term rfl
  · rintro ⟨a, b, d⟩ ⟨a', b', d'⟩ ⟨ha, hb, hd, _, ea, eb⟩ step
    dsimp only at ha hb hd ea eb ⊢
    change taylor_sum_and_term_loop.body x order a b d = _ at step
    by_cases cond : d ≤ order
    · simp only [taylor_sum_and_term_loop.body, cond, if_true, lift, bind_tc_ok] at step
      obtain ⟨o, advance, step⟩ := bind_ok_iff.mp step
      cases o with
      | none => cases step
      | some nb =>
        obtain ⟨o, add, step⟩ := bind_ok_iff.mp step
        cases o with
        | none => cases step
        | some na =>
          obtain ⟨nd, increment, step⟩ := bind_ok_iff.mp step
          cases step
          have plus := UScalar.add_equiv d (1#u32)
          rw [increment] at plus
          have dval : d'.val = d.val + 1 := plus.2.1
          have bound : d.val ≤ order.val := by simpa only [UScalar.le_equiv] using cond
          have dv : (UScalar.cast .U128 d).val = d.val := U32.cast_U128_val_eq d
          obtain ⟨hn, nextTerm⟩ := term_spec hb hx (dv.symm ▸ hd) advance
          obtain ⟨hs, nextSum⟩ := add_spec ha hn add
          have previous : d.val - 1 + 1 = d.val := by omega
          have nbv : (fractionValue b' : ℝ) = seriesTerm v d.val := by
            calc
              _ = seriesTerm v (d.val - 1) * v / (((d.val - 1 : ℕ) : ℝ) + 1) := by
                have castDegree : (d.val : ℝ) = ((d.val - 1 : ℕ) : ℝ) + 1 := by
                  exact_mod_cast previous.symm
                rw [nextTerm, dv, eb, castDegree]
              _ = _ := by rw [seriesTerm_succ, previous]
          have nav : (fractionValue a' : ℝ) = taylorLower d.val v := by
            have addReal : (fractionValue a' : ℝ) = (fractionValue a : ℝ) + fractionValue b' := by
              exact_mod_cast nextSum
            rw [addReal, ea, nbv, taylorLower, taylorLower, previous, Finset.sum_range_succ, seriesTerm]
          dsimp only [invariant]
          refine ⟨⟨hs, hn, by omega, by omega, ?_, ?_⟩, by omega⟩
          · simpa only [dval, Nat.add_sub_cancel] using nav
          · simpa only [dval, Nat.add_sub_cancel] using nbv
    · simp only [taylor_sum_and_term_loop.body, cond, if_false] at step
      cases step
  · rintro ⟨a, b, d⟩ o ⟨ha, hb, _, bound, ea, eb⟩ finish a' b' rfl
    dsimp only at ha hb bound ea eb
    change taylor_sum_and_term_loop.body x order a b d = _ at finish
    by_cases cond : d ≤ order
    · simp only [taylor_sum_and_term_loop.body, cond, if_true, lift, bind_tc_ok] at finish
      obtain ⟨value, _, finish⟩ := bind_ok_iff.mp finish
      cases value with
      | none => cases finish
      | some t =>
        obtain ⟨value, _, finish⟩ := bind_ok_iff.mp finish
        cases value with
        | none => cases finish
        | some t =>
          obtain ⟨_, _, finish⟩ := bind_ok_iff.mp finish
          cases finish
    · simp only [taylor_sum_and_term_loop.body, cond, if_false] at finish
      cases finish
      have past : ¬ d.val ≤ order.val := by simpa only [UScalar.le_equiv] using cond
      have degree : d.val - 1 = order.val := by omega
      exact ⟨ha, hb, degree ▸ ea, degree ▸ eb⟩
  · simp [invariant, oneValid, oneReal, taylorLower, seriesTerm]

private theorem lower_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 < taylorLower n x := by
  unfold taylorLower
  rw [Finset.sum_range_succ']
  positivity

/-- Successful lower replay returns exactly the requested Taylor partial sum. -/
theorem taylor_lower_value {x lower : Fraction} {order : U32} (hx : fractionValid x)
    (run : taylor_lower x order = ok (some lower)) :
    fractionValid lower ∧ (fractionValue lower : ℝ) = taylorLower order.val (fractionValue x) := by
  unfold taylor_lower at run
  obtain ⟨⟨a, b⟩, sums, run⟩ := passed_some run rfl
  cases run
  obtain ⟨ha, _, value, _⟩ := sum_and_term_spec hx sums
  exact ⟨ha, value⟩

/-- The returned partial sum is positive and no greater than the exact exponential. -/
theorem taylor_lower_spec {x lower : Fraction} {order : U32} (hx : fractionValid x)
    (run : taylor_lower x order = ok (some lower)) :
    fractionValid lower ∧ 0 < (fractionValue lower : ℝ) ∧
      (fractionValue lower : ℝ) ≤ Real.exp (fractionValue x : ℝ) := by
  obtain ⟨ha, value⟩ := taylor_lower_value hx run
  have nonneg : 0 ≤ (fractionValue x : ℝ) := by exact_mod_cast fractionValue_nonneg x
  rw [value]
  exact ⟨ha, lower_pos nonneg _, Real.sum_le_exp_of_nonneg nonneg _⟩

/-- The extracted enclosure uses the exact partial sum and its geometric tail. -/
theorem taylor_bounds_spec {x lower upper : Fraction} {order : U32} (hx : fractionValid x)
    (run : taylor_bounds x order = ok (some (lower, upper))) :
    fractionValid lower ∧ fractionValid upper ∧ 0 < (fractionValue lower : ℝ) ∧
      (fractionValue lower : ℝ) ≤ Real.exp (fractionValue x : ℝ) ∧
      Real.exp (fractionValue x : ℝ) ≤ (fractionValue upper : ℝ) := by
  simp only [taylor_bounds, lift, bind_tc_ok] at run
  obtain ⟨limitNum, limitNumRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨limit, limitRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨cmp, cmpRun, run⟩ := bind_ok_iff.mp run
  cases cmp
  · cases run
  simp only [if_true] at run
  obtain ⟨⟨sum, term⟩, sumRun, run⟩ := passed_some run rfl
  obtain ⟨degree, degreeRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨omitted, omittedRun, run⟩ := passed_some run rfl
  obtain ⟨ratio, ratioRun, run⟩ := passed_some run rfl
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨margin, marginRun, run⟩ := passed_some run rfl
  obtain ⟨tail, tailRun, run⟩ := passed_some run rfl
  obtain ⟨u, upperRun, run⟩ := passed_some run rfl
  cases run
  obtain ⟨hlim, limValue⟩ := whole_spec limitRun
  have limAdd := UScalar.add_equiv (UScalar.cast .U128 order) (2#u128)
  rw [limitNumRun] at limAdd
  have limitReal : (fractionValue limit : ℝ) = (order.val : ℝ) + 2 := by
    rw [limValue, limAdd.2.1, U32.cast_U128_val_eq, Nat.cast_add]
    norm_num
  have cmpReal : (fractionValue x : ℝ) < (order.val : ℝ) + 2 := by
    rw [← limitReal]
    exact_mod_cast (lt_spec hx hlim cmpRun).mp rfl
  obtain ⟨hs, ht, sValue, tValue⟩ := sum_and_term_spec hx sumRun
  have degreeAdd := UScalar.add_equiv (UScalar.cast .U128 order) (1#u128)
  rw [degreeRun] at degreeAdd
  have dValue : degree.val = order.val + 1 := by
    rw [degreeAdd.2.1, U32.cast_U128_val_eq]
    rfl
  obtain ⟨ho, oValue⟩ := term_spec ht hx (by omega : 0 < degree.val) omittedRun
  obtain ⟨hr, rValue⟩ := div_spec hx hlim ratioRun
  obtain ⟨h1, oneValue⟩ := whole_spec oneRun
  obtain ⟨hm, mValue⟩ := sub_spec h1 hr marginRun
  obtain ⟨htail, tailValue⟩ := div_spec ho hm tailRun
  obtain ⟨hu, uValue⟩ := add_spec hs htail upperRun
  have oReal : (fractionValue omitted : ℝ) = seriesTerm (fractionValue x) (order.val + 1) := by
    rw [oValue, tValue, dValue, Nat.cast_add, Nat.cast_one, seriesTerm_succ]
  have upperValue : (fractionValue upper : ℝ) = taylorUpper order.val (fractionValue x) := by
    rw [uValue, tailValue, mValue, rValue, oneValue, show (1#u128 : U128).val = 1 by rfl]
    push_cast
    change (fractionValue lower : ℝ) + (fractionValue omitted : ℝ) /
      (1 - (fractionValue x : ℝ) / (fractionValue limit : ℝ)) = _
    rw [sValue, oReal, limitReal, taylorUpper, seriesTerm, div_div]
  have nonneg : 0 ≤ (fractionValue x : ℝ) := by exact_mod_cast fractionValue_nonneg x
  exact ⟨hs, hu, sValue ▸ lower_pos nonneg _, sValue ▸ Real.sum_le_exp_of_nonneg nonneg _,
    upperValue ▸ exp_le_taylorUpper _ nonneg cmpReal⟩

end

end Max.BackwardEulerWindowTaylor
