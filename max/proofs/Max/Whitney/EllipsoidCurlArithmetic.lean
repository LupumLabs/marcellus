import Max.Whitney.EllipsoidCurlWordReplay

/-! Composition of the extracted checked rational operations. Every conclusion
is conditional on the actual successful return with its result word. -/

namespace Max.EllipsoidCurlArithmetic

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open EllipsoidCurlWordReplay

set_option autoImplicit false

private theorem bind_success {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, run⟩
  | fail e => simp at run
  | div => simp at run

private theorem zero_valid : Valid Rational.ZERO := by norm_num [Valid, Rational.ZERO]

private theorem zero_value : value Rational.ZERO = 0 := by
  norm_num [value, Rational.ZERO]

private theorem value_of_zero_numerator {x : Rational} (h : x.numerator = 0#i128) :
    value x = 0 := by simp [value, h]

/-- The zero case, exact division, and the identity fallback all preserve
the represented rational. The successful exact division checks its own divisor. -/
theorem reduce_sound {x out : Rational} (hx : Valid x) (run : x.reduce = ok out) :
    Valid out ∧ value out = value x := by
  by_cases hz : x.numerator = 0#i128
  · simp [Rational.reduce, Rational.is_zero, hz] at run
    subst out
    exact ⟨zero_valid, zero_value.trans (value_of_zero_numerator hz).symm⟩
  · simp only [Rational.reduce, Rational.is_zero, hz, decide_false, bind_tc_ok, Bool.false_eq_true,
      if_false] at run
    obtain ⟨rem, _, run⟩ := bind_success run
    obtain ⟨magnitude, _, run⟩ := bind_success run
    obtain ⟨divisor, _, run⟩ := bind_success run
    obtain ⟨reduced, checked, final⟩ := bind_success run
    cases reduced with
    | none => cases final; exact ⟨hx, rfl⟩
    | some result => cases final; exact reduce_words_sound checked

/-- The returned arguments to a row operation preserve both input values.
The subsequent checked word operation enforces its shared denominator. -/
theorem align_sound {x y l r : Rational} (hx : Valid x) (hy : Valid y)
    (run : x.align y = ok (some (l, r))) :
    (Valid l ∧ value l = value x) ∧ (Valid r ∧ value r = value y) := by
  by_cases same : x.denominator = y.denominator
  · simp [Rational.align, same] at run
    rcases run with ⟨rfl, rfl⟩
    exact ⟨⟨hx, rfl⟩, hy, rfl⟩
  · simp only [Rational.align, same, if_false] at run
    obtain ⟨divisor, _, run⟩ := bind_success run
    obtain ⟨leftScale, _, run⟩ := bind_success run
    obtain ⟨left, hl, run⟩ := bind_success run
    cases left with
    | none => cases run
    | some left =>
      obtain ⟨rightScale, _, run⟩ := bind_success run
      obtain ⟨right, hr, final⟩ := bind_success run
      cases right with
      | none => cases final
      | some right =>
        cases final
        exact ⟨scale_words_sound hl, scale_words_sound hr⟩

/-- Finishing a successful operation requires a result word to reduce. -/
theorem finish_sound {input : Option Rational} {out : Rational}
    (run : finish input = ok (some out)) :
    ∃ x, input = some x ∧ (Valid x → Valid out ∧ value out = value x) := by
  cases input with
  | none => simp [finish] at run
  | some x =>
    unfold finish at run
    obtain ⟨normalized, reduced, final⟩ := bind_success run
    cases final
    exact ⟨x, rfl, fun hx => reduce_sound hx reduced⟩

private theorem finished_success {op : Result (Option Rational)} {out : Rational}
    (run : (op >>= finish) = ok (some out)) :
    ∃ x, op = ok (some x) ∧ (Valid x → Valid out ∧ value out = value x) := by
  obtain ⟨o, ho, hf⟩ := bind_success run
  obtain ⟨x, rfl, hx⟩ := finish_sound hf
  exact ⟨x, ho, hx⟩

private theorem aligned_sum {x y out : Rational} (hx : Valid x) (hy : Valid y) (subtract : Bool)
    (run : (do
      let o ← x.align y
      match o with
      | none => ok none
      | some p =>
        let (l, r) := p
        do
          let word ← combine_words l r subtract
          finish word) = ok (some out)) :
    Valid out ∧ value out = if subtract then value x - value y else value x + value y := by
  obtain ⟨o, ha, rest⟩ := bind_success run
  cases o with
  | none => cases rest
  | some lr =>
    obtain ⟨l, r⟩ := lr
    obtain ⟨x', hc, hf⟩ := finished_success rest
    obtain ⟨vx, combined⟩ := combine_words_sound hc
    obtain ⟨vo, val⟩ := hf vx
    obtain ⟨⟨_, hl⟩, _, hr⟩ := align_sound hx hy ha
    exact ⟨vo, val.trans (by simpa only [hl, hr] using combined)⟩

theorem add_sound {x y out : Rational} (hx : Valid x) (hy : Valid y)
    (run : x.add y = ok (some out)) : Valid out ∧ value out = value x + value y := by
  by_cases zx : x.numerator = 0#i128
  · simp [Rational.add, Rational.is_zero, zx] at run
    subst out
    exact ⟨hy, by rw [value_of_zero_numerator zx, zero_add]⟩
  by_cases zy : y.numerator = 0#i128
  · simp [Rational.add, Rational.is_zero, zx, zy] at run
    subst out
    exact ⟨hx, by rw [value_of_zero_numerator zy, add_zero]⟩
  simp only [Rational.add, Rational.is_zero, zx, zy, decide_false, bind_tc_ok,
    Bool.false_eq_true, if_false] at run
  exact aligned_sum hx hy false run

theorem sub_sound {x y out : Rational} (hx : Valid x) (hy : Valid y)
    (run : x.sub y = ok (some out)) : Valid out ∧ value out = value x - value y := by
  by_cases zy : y.numerator = 0#i128
  · simp [Rational.sub, Rational.is_zero, zy] at run
    subst out
    exact ⟨hx, by rw [value_of_zero_numerator zy, sub_zero]⟩
  simp only [Rational.sub, Rational.is_zero, zy, decide_false, bind_tc_ok,
    Bool.false_eq_true, if_false] at run
  exact aligned_sum hx hy true run

theorem mul_sound {x y out : Rational} (run : x.mul y = ok (some out)) :
    Valid out ∧ value out = value x * value y := by
  by_cases zx : x.numerator = 0#i128
  · simp [Rational.mul, Rational.is_zero, zx] at run
    subst out
    exact ⟨zero_valid, by rw [zero_value, value_of_zero_numerator zx, zero_mul]⟩
  by_cases zy : y.numerator = 0#i128
  · simp [Rational.mul, Rational.is_zero, zx, zy] at run
    subst out
    exact ⟨zero_valid, by rw [zero_value, value_of_zero_numerator zy, mul_zero]⟩
  simp only [Rational.mul, Rational.is_zero, zx, zy, decide_false, bind_tc_ok,
    Bool.false_eq_true, if_false] at run
  obtain ⟨product, checked, normalized⟩ := finished_success run
  obtain ⟨vp, val⟩ := multiply_words_sound checked
  obtain ⟨vo, final⟩ := normalized vp
  exact ⟨vo, final.trans val⟩

theorem compare_sound {x y : Rational} {order : Ordering} (hx : Valid x) (hy : Valid y)
    (run : x.compare y = ok (some order)) : ComparisonHolds order (value x) (value y) := by
  unfold Rational.compare at run
  obtain ⟨o, ha, checked⟩ := bind_success run
  cases o with
  | none => cases checked
  | some lr =>
    obtain ⟨l, r⟩ := lr
    obtain ⟨⟨_, hl⟩, _, hr⟩ := align_sound hx hy ha
    rw [← hl, ← hr]
    exact compare_words_sound checked

end Max.EllipsoidCurlArithmetic

/-- info: 'Max.EllipsoidCurlArithmetic.reduce_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlArithmetic.reduce_sound

/-- info: 'Max.EllipsoidCurlArithmetic.align_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlArithmetic.align_sound

/-- info: 'Max.EllipsoidCurlArithmetic.finish_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlArithmetic.finish_sound

/-- info: 'Max.EllipsoidCurlArithmetic.add_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlArithmetic.add_sound

/-- info: 'Max.EllipsoidCurlArithmetic.sub_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlArithmetic.sub_sound

/-- info: 'Max.EllipsoidCurlArithmetic.mul_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlArithmetic.mul_sound

/-- info: 'Max.EllipsoidCurlArithmetic.compare_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlArithmetic.compare_sound
