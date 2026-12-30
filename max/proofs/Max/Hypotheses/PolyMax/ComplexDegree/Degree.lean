import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! # The contributions from weak sites, pairs and triples -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

set_option autoImplicit false
noncomputable section

/-- Number of simple lifts predicted by the one-anchor degeneration. -/
def degree (n : ℕ) : ℕ :=
  4 * 2^(n-1) * (n-1) +
  18 * 2^(n-2) * (n-1).choose 2 +
  54 * 2^(n-3) * (n-1).choose 3

/-- A factored cubic in the number of sites beyond the anchor. -/
theorem degree_eq (n : ℕ) :
    8 * degree n = 2^n * (n-1) * (9 * (n-1) * (n-2) + 16) := by
  match n with
  | 0 | 1 | 2 => decide
  | m+3 =>
    have two : 2 * (m+2).choose 2 = (m+1) * (m+2) := by
      simpa [Nat.factorial, Nat.descFactorial] using
        (Nat.descFactorial_eq_factorial_mul_choose (m+2) 2).symm
    have three : 6 * (m+2).choose 3 = m * ((m+1) * (m+2)) := by
      simpa [Nat.factorial, Nat.descFactorial] using
        (Nat.descFactorial_eq_factorial_mul_choose (m+2) 3).symm
    unfold degree
    simp only [show m+3-1=m+2 by omega, show m+3-2=m+1 by omega,
      Nat.add_sub_cancel, pow_add]
    calc
      _ = 2^m * (128 * (m+2) + 144 * (2 * (m+2).choose 2) +
        72 * (6 * (m+2).choose 3)) := by ring
      _ = _ := by rw [two,three]; ring

end
end Max.Hypotheses.PolyMax.ComplexDegree
