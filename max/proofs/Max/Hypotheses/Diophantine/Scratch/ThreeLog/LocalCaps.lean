import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Signs

/-! # Four explicit local exponent bounds

For every solution of any of the three sign equations with maximum at least
two, places 2 and 3 use the square of the second block over 11^e. Places
5 and 7 use the fourth and sixth powers of the first block over 11^e.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.LocalCaps

open Equation Signs
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {a b c d e M : ℕ}

theorem two (S : RealLogSpec) (h : Solution a b c d e) (hm : 2 ≤ height a b c d e) :
    (a : ℝ) < 7 * 10 ^ 17 * S.L (height a b c d e) ^ 4 := by
  apply local_bound S Powered.two Ceiling.even hm (first_size a b c d e) (first h hm)
  exact divides (x := 5) (y := 7) (z := 11) (r := 2) h (by decide)
    (dvd_mul_right (2 ^ a) (3 ^ b))

theorem three (S : RealLogSpec) (h : Solution a b c d e) (hm : 2 ≤ height a b c d e) :
    (b : ℝ) < 24 * 10 ^ 16 * S.L (height a b c d e) ^ 4 := by
  apply local_bound S Powered.three Ceiling.odd hm (first_size a b c d e) (first h hm)
  exact divides (x := 5) (y := 7) (z := 11) (r := 2) h (by decide)
    (dvd_mul_left (3 ^ b) (2 ^ a))

theorem five (S : RealLogSpec) (h : Solution a b c d e) (hm : 2 ≤ height a b c d e) :
    (c : ℝ) < 24 * 10 ^ 16 * S.L (height a b c d e) ^ 4 := by
  apply local_bound S Powered.five Ceiling.odd hm (second_size a b c d e) (second h hm)
  exact divides (x := 2) (y := 3) (z := 11) (r := 4) (swap h) (by decide)
    (dvd_mul_right (5 ^ c) (7 ^ d))

theorem seven (S : RealLogSpec) (h : Solution a b c d e) (hm : 2 ≤ height a b c d e) :
    (d : ℝ) < 24 * 10 ^ 16 * S.L (height a b c d e) ^ 4 := by
  apply local_bound S Powered.seven Ceiling.odd hm (second_size a b c d e) (second h hm)
  exact divides (x := 2) (y := 3) (z := 11) (r := 6) (swap h) (by decide)
    (dvd_mul_left (7 ^ d) (5 ^ c))

/-- Joint caps with an explicit maximum in the arithmetic closure convention. -/
theorem four (S : RealLogSpec) (h : Solution a b c d e)
    (he : M = max (max (max a b) (max c d)) e) (hm : 2 ≤ M) :
    (a : ℝ) < 7 * 10 ^ 17 * S.L M ^ 4 ∧ (b : ℝ) < 24 * 10 ^ 16 * S.L M ^ 4 ∧
      (c : ℝ) < 24 * 10 ^ 16 * S.L M ^ 4 ∧ (d : ℝ) < 24 * 10 ^ 16 * S.L M ^ 4 := by
  subst M
  exact ⟨two S h hm, three S h hm, five S h hm, seven S h hm⟩

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.LocalCaps
