import Max.Heat.HarmonicLiftOutsideShift
import Max.Heat.HarmonicLiftDensity

/-! # Selecting the strongest certified shift for a given height

Invert the height test with integer square root. At five or more digits
the one-lie game alone rules out any larger uniform shift. -/

namespace Max.HarmonicLiftOutsideShift

open HarmonicLiftDensity HarmonicLiftRoot TreeLies

set_option autoImplicit false

variable {n d t : ℕ}

def shift (n : ℕ) := (Nat.sqrt (8*n-7) - 5) / 2

private theorem one_upper {a : ℕ} (h : n ≤ capacity a) :
    cost n 1 ≤ n+a := by
  apply cost_le.mpr
  apply (HarmonicLiftOneLie.exact_budget (prefix_represented _) (prefix_selects _) _ _).mpr
  rw [show n+a-0-n = a by omega, ← twice_capacity]
  omega

theorem shift_iff (large : 4 ≤ n) :
    d ≤ shift n ↔ capacity (d+3) < n := by
  have sq : 5 ≤ Nat.sqrt (8*n-7) := Nat.le_sqrt.mpr (by omega)
  rw [shift, Nat.le_div_iff_mul_le (by decide : 0 < 2), Nat.le_sub_iff_add_le sq, Nat.le_sqrt]
  have h := twice_capacity (d+3)
  rw [show d+3-1 = d+2 by omega] at h
  rw [show (d*2+5)*(d*2+5) = 4*((d+3)*(d+2))+1 by ring]
  omega

/-- A computed lower bound for all positive lie allowances. -/
theorem lower (large : 4 ≤ n) (tp : 0 < t) :
    n + 3*t + min (t+shift n) (n-3) ≤ cost n t :=
  necessary (prefix_represented n) (d := shift n) ((shift_iff large).mp le_rfl) tp (attained n t)

theorem one_price (large : 4 ≤ n) : cost n 1 = n + shift n + 4 := by
  have fits : n ≤ capacity (shift n+1+3) :=
    le_of_not_gt fun h => (Nat.not_succ_le_self _) ((shift_iff large).mpr h)
  have size := (tall_enough _).trans
    (show threshold (shift n) ≤ n from (shift_iff large).mp le_rfl)
  have := one_upper fits
  have := lower large (by decide : 0 < 1)
  omega

/-- The one-lie price determines a lower bound at every higher allowance. -/
theorem from_one (large : 4 ≤ n) (tp : 0 < t) :
    min (cost n 1 + 4*(t-1)) (2*n + 3*t - 3) ≤ cost n t := by
  rw [one_price large]
  have := lower large tp
  omega

/-- A sufficient density test using the word length alone. -/
theorem price (large : 3 ≤ n) (dense : n ≤ t + shift n + 3) :
    cost n t = 2*n + 3*t - 3 := by
  by_cases small : n = 3
  · subst n
    have exactAt (k : ℕ) := three_iff (k := k) (u := 0) (t := t) (prefix_selects 3)
    have eq := le_antisymm (cost_le.mpr ((exactAt (3+3*t)).mpr le_rfl))
      ((exactAt _).mp (attained 3 t))
    omega
  have exactAt (k : ℕ) := exact_budget (d := shift n) (k := k) (u := 0)
    (prefix_represented n) (prefix_selects n) large
    ((shift_iff (by omega : 4 ≤ n)).mp (le_refl (shift n))) dense
  exact le_antisymm (cost_le.mpr ((exactAt _).mpr le_rfl)) ((exactAt _).mp (attained n t))

/-- Fix the height and require the lower bound at every positive
allowance. One lie already detects every excessive shift. -/
theorem uniform_iff (large : 5 ≤ n) :
    (∀ t : ℕ, 0 < t → n + 3*t + min (t+d) (n-3) ≤ cost n t) ↔ d ≤ shift n := by
  constructor
  · intro all
    have low := all 1 (by decide)
    rw [one_price (by omega)] at low
    have size : threshold (shift n) ≤ n := (shift_iff (by omega : 4 ≤ n)).mp le_rfl
    cases eq : shift n with
    | zero => omega
    | succ i =>
      rw [eq, threshold_succ] at size
      have := tall_enough i
      omega
  · intro le t tp
    have := lower (n := n) (by omega) tp
    omega

example : cost 100 86 = 455 := by
  have h := (shift_iff (by decide : 4 ≤ 100)).mpr (by decide : capacity (11+3) < 100)
  exact price (by decide) (by omega)

end Max.HarmonicLiftOutsideShift
