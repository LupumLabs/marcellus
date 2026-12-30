import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Tables

/-! # Descent to the finite search

Start at the unconditional cutoff and apply the four verified modular
exclusions in each of three successive boxes. The remaining exponent is
bounded by direct comparison with the sum of the two positive blocks.
This proves the maximum is at most 19 and leaves only 616 possible triples
of exponents at 5, 7 and 11.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Descent

open Equation Box Tables

set_option autoImplicit false

variable {a b c d e A B C D E H : ℕ}

theorem stage (h : Solution a b c d e) (hm : 2 ≤ height a b c d e)
    (bound : height a b c d e ≤ H) (two : Restricts 2 A 5 7 H) (three : Restricts 3 B 5 7 H)
    (five : Restricts 5 C 2 3 H) (seven : Restricts 7 D 2 3 H)
    (test : 2 ^ (A - 1) * 3 ^ (B - 1) + 5 ^ (C - 1) * 7 ^ (D - 1) < 11 ^ E) :
    a < A ∧ b < B ∧ c < C ∧ d < D ∧ e < E := by
  have left := (first_size a b c d e).trans bound
  have right := (second_size a b c d e).trans bound
  have x := first h hm
  have y := second h hm
  have ha : a < A := by
    by_contra! bad
    exact two h x left (dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _)
  have hb : b < B := by
    by_contra! bad
    exact three h x left (dvd_mul_of_dvd_right (pow_dvd_pow _ bad) _)
  have hc : c < C := by
    by_contra! bad
    exact five (swap h) y right (dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _)
  have hd : d < D := by
    by_contra! bad
    exact seven (swap h) y right (dvd_mul_of_dvd_right (pow_dvd_pow _ bad) _)
  refine ⟨ha, hb, hc, hd, ?_⟩
  by_contra! high
  apply test.not_ge
  refine (Nat.pow_le_pow_right (by decide : 0 < 11) high).trans ((arch h).trans ?_)
  exact Nat.add_le_add
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem first_box (h : Solution a b c d e) (hm : 2 ≤ height a b c d e) :
    height a b c d e ≤ 254 := by
  obtain ⟨ha, hb, hc, hd, he⟩ := stage h hm (FivePrime.cutoff h).le
    firstTwo firstThree firstFive firstSeven (E := 255) (by decide +kernel)
  unfold height
  omega

theorem second_box (h : Solution a b c d e) (hm : 2 ≤ height a b c d e) :
    height a b c d e ≤ 29 := by
  obtain ⟨ha, hb, hc, hd, he⟩ := stage h hm (first_box h hm)
    secondTwo secondThree secondFive secondSeven (E := 30) (by decide +kernel)
  unfold height
  omega

/-- Final rectangular search range. This includes the solutions with maximum below two. -/
theorem small (h : Solution a b c d e) :
    a ≤ 19 ∧ b ≤ 11 ∧ c ≤ 7 ∧ d ≤ 6 ∧ e ≤ 10 := by
  by_cases hm : 2 ≤ height a b c d e
  · obtain ⟨ha, hb, hc, hd, he⟩ := stage h hm (second_box h hm)
      lastTwo lastThree lastFive lastSeven (E := 11) (by decide +kernel)
    omega
  unfold height at hm
  omega

theorem maximum (h : Solution a b c d e) : height a b c d e ≤ 19 := by
  obtain ⟨ha, hb, hc, hd, he⟩ := small h
  unfold height
  omega

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Descent
