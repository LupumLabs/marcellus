import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Character

/-! # Unit pivot and the actual interpolation perturbation

The normalized additive coordinates of each column are p-adic integers. Its
multiplicative coordinate differs from the product of the first two principal
powers by a factor along the exponent line. Hence the entire entry error has
the original divisibility, uniformly over the column and all row exponents.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Pivot

open scoped Padic
open Pullback Cleared Rows Character Max.Arithmetic.PadicInterpolationDeterminant

set_option autoImplicit false
noncomputable section

variable {p s V K L : ℕ} [Fact p.Prime] {γ c : Triple} {b : Coeff p} {u : ℤ_[p]}

def x (u : ℤ_[p]) (c : Triple) (i : Index) : ℤ_[p] :=
  i.1 - u * i.2.2 * c 0

def y (u : ℤ_[p]) (c : Triple) (i : Index) : ℤ_[p] :=
  i.2.1 - u * i.2.2 * c 1

theorem left_cast (hu : (c 2 : ℤ_[p]) * u = 1) (i : Index) :
    (left c i : ℤ_[p]) = c 2 * x u c i := by
  simp only [left, x, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination i.2.2 * (c 0 : ℤ_[p]) * hu

theorem right_cast (hu : (c 2 : ℤ_[p]) * u = 1) (i : Index) :
    (right c i : ℤ_[p]) = c 2 * y u c i := by
  simp only [right, y, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination i.2.2 * (c 1 : ℤ_[p]) * hu

def base (hs : 0 < s) (b : Coeff p) (u : ℤ_[p]) (c : Triple) (i : Index) (l : ℕ) :
    ℤ_[p] :=
  principalPower hs (b 0) (l * x u c i) * principalPower hs (b 1) (l * y u c i)

theorem factor (hs : 0 < s) (h : Represents s b γ) (hu : (c 2 : ℤ_[p]) * u = 1)
    (i : Index) (l : ℕ) :
    (weight γ i : ℤ_[p]) ^ l = base hs b u c i l * along hs b c (l * u * i.2.2) := by
  have e : base hs b u c i l = value hs b (l * x u c i) (l * y u c i) 0 := by
    rw [value, Power.zero, mul_one]
    rfl
  rw [← scaled hs h, e, along, ← Character.add]
  congr 1
  · unfold x
    ring
  · unfold y
    ring
  · linear_combination -(l * (i.2.2 : ℤ_[p])) * hu

theorem congruent (hs : 0 < s) (h : Represents s b γ) (hu : (c 2 : ℤ_[p]) * u = 1)
    (hV : (p : ℤ) ^ V ∣ difference γ c) (i : Index) (l : ℕ) :
    (p : ℤ_[p]) ^ V ∣ (weight γ i : ℤ_[p]) ^ l - base hs b u c i l := by
  rw [factor hs h hu, ← mul_sub_one]
  exact dvd_mul_of_dvd_right (Character.extend hs h hV _) _

def monomial (u : ℤ_[p]) (c : Triple) (r : Row K L) (i : Index) : ℤ_[p] :=
  y u c i ^ second r.2 * x u c i ^ first r.2

def error (hs : 0 < s) (b : Coeff p) (u : ℤ_[p]) (c γ : Triple) (r : Row K L)
    (i : Index) : ℤ_[p] :=
  monomial u c r i * ((weight γ i : ℤ_[p]) ^ r.1.val - base hs b u c i r.1.val)

theorem error_dvd (hs : 0 < s) (h : Represents s b γ) (hu : (c 2 : ℤ_[p]) * u = 1)
    (hV : (p : ℤ) ^ V ∣ difference γ c) (r : Row K L) (i : Index) :
    (p : ℤ_[p]) ^ V ∣ error hs b u c γ r i :=
  dvd_mul_of_dvd_right (congruent hs h hu hV i r.1.val) _

/-- Exact specialization to the integral interpolation entry. -/
theorem entry (hs : 0 < s) (b : Coeff p) (hu : (c 2 : ℤ_[p]) * u = 1)
    (γ : Triple) (r : Row K L) (i : Index) :
    (integerEntry c γ r i : ℤ_[p]) = (c 2 : ℤ_[p]) ^ r.2.1.val *
      (monomial u c r i * base hs b u c i r.1.val + error hs b u c γ r i) := by
  rw [error, mul_sub, add_sub_cancel, integerEntry, Int.cast_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_pow, Int.cast_pow, left_cast hu, right_cast hu, ← degree r.2,
    mul_pow, mul_pow, pow_add, monomial]
  ring

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Pivot
