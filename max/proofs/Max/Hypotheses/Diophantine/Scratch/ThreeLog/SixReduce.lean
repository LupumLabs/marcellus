import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTight
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixTables
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSmall

/-! # From the six-prime analytic bound to a finite box

After the first four exclusions the sum of the first two monomials
bounds both remaining exponents. Subsequent reductions use all six
places. At the last step the bound on the four rightmost exponents
is fed back into the first two congruences before applying the others.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixReduce

open SixEquation SixBox SixSmall

set_option autoImplicit false

variable {a b c d e f A B C D E F H : ℕ}

theorem first (h : Solution a b c d e f) (bound : max (max c d) (max e f) ≤ H)
    (two : Restricts 2 A 5 7 11 13 H) (three : Restricts 3 B 5 7 11 13 H) :
    a < A ∧ b < B := by
  constructor
  · by_contra! high
    exact two h (by positivity) bound (dvd_mul_of_dvd_left (pow_dvd_pow _ high) _)
  by_contra! high
  exact three h (by positivity) bound (dvd_mul_of_dvd_right (pow_dvd_pow _ high) _)

theorem second (h : Solution a b c d e f) (bound : max (max a b) (max e f) ≤ H)
    (five : Restricts 5 C 2 3 11 13 H) (seven : Restricts 7 D 2 3 11 13 H) :
    c < C ∧ d < D := by
  constructor
  · by_contra! high
    exact five (Equation.swap h) (by positivity) bound (dvd_mul_of_dvd_left (pow_dvd_pow _ high) _)
  by_contra! high
  exact seven (Equation.swap h) (by positivity) bound (dvd_mul_of_dvd_right (pow_dvd_pow _ high) _)

theorem third (h : Solution a b c d e f) (bound : max (max a b) (max c d) ≤ H)
    (eleven : Restricts 11 E 2 3 5 7 H) (thirteen : Restricts 13 F 2 3 5 7 H) :
    e < E ∧ f < F := by
  constructor
  · by_contra! high
    exact eleven (rotate h) (by positivity) bound (dvd_mul_of_dvd_left (pow_dvd_pow _ high) _)
  by_contra! high
  exact thirteen (rotate h) (by positivity) bound (dvd_mul_of_dvd_right (pow_dvd_pow _ high) _)

theorem arch (h : Solution a b c d e f) (ha : a ≤ A) (hb : b ≤ B)
    (hc : c ≤ C) (hd : d ≤ D) (test : 2 ^ A * 3 ^ B + 5 ^ C * 7 ^ D < 11 ^ H) :
    e < H ∧ f < H := by
  have z : 11 ^ e * 13 ^ f ≤ 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d := by
    unfold Solution Equation.sign at h
    omega
  have le := z.trans_lt (lt_of_le_of_lt
    (Nat.add_le_add
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) (Nat.pow_le_pow_right (by decide) hd)))
    test)
  constructor
  · by_contra! high
    exact le.not_ge ((Nat.pow_le_pow_right (by decide) high).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  by_contra! high
  exact le.not_ge ((Nat.pow_le_pow_right (by decide) high).trans
    ((Nat.pow_le_pow_left (by decide : 11 ≤ 13) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity))))

set_option exponentiation.threshold 6600 in
theorem medium (h : Solution a b c d e f) : height a b c d e f ≤ 6500 := by
  have hm := (SixTight.cutoff h).le
  unfold height at *
  obtain ⟨ha, hb⟩ := first h (by omega) SixTables.two_ok SixTables.three_ok
  obtain ⟨hc, hd⟩ := second h (by omega) SixTables.five_ok SixTables.seven_ok
  obtain ⟨he, hf⟩ := arch h (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
    (Nat.le_of_lt_succ hc) (Nat.le_of_lt_succ hd) (H := 6501) (by decide +kernel)
  omega

theorem short (h : Solution a b c d e f) : height a b c d e f ≤ 25 := by
  have hm := medium h
  unfold height at *
  obtain ⟨ha, hb⟩ := first h (by omega) mediumTwo_ok mediumThree_ok
  obtain ⟨hc, hd⟩ := second h (by omega) mediumFive_ok mediumSeven_ok
  obtain ⟨he, hf⟩ := third h (by omega) mediumEleven_ok mediumThirteen_ok
  obtain ⟨ha', hb'⟩ := first h (by omega) shortTwo_ok shortThree_ok
  omega

/-- Every solution occurs in a box with 5040 possible right-hand quadruples. -/
theorem small (h : Solution a b c d e f) :
    a ≤ 20 ∧ b ≤ 11 ∧ c ≤ 9 ∧ d ≤ 8 ∧ e ≤ 7 ∧ f ≤ 6 := by
  have hm := short h
  unfold height at hm
  obtain ⟨hc, hd⟩ := second h (by omega) shortFive_ok shortSeven_ok
  obtain ⟨he, hf⟩ := third h (by omega) shortEleven_ok shortThirteen_ok
  obtain ⟨ha, hb⟩ := first h (by omega) lastTwo_ok lastThree_ok
  obtain ⟨hc', hd'⟩ := second h (by omega) lastFive_ok lastSeven_ok
  obtain ⟨he', hf'⟩ := third h (by omega) lastEleven_ok lastThirteen_ok
  omega

theorem maximum (h : Solution a b c d e f) : height a b c d e f ≤ 20 := by
  have := small h
  unfold height
  omega

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixReduce
