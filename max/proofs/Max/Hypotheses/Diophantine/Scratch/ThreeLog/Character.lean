import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Power
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Cleared

/-! # Signed three-logarithm products and congruences

Write the powered product as the quotient of two integer monomials. The
difference is exact even when some exponents vanish. For principal bases the
denominator is a unit. A congruence for this difference extends to a congruence
along the whole p-adic line of exponents.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Character

open scoped Padic
open Pullback Cleared Max.Arithmetic.PadicInterpolationDeterminant

set_option autoImplicit false
noncomputable section

/-- The nonnegative part of the integer exponent vector. -/
def positive (c : Triple) : Index := ((c 0).toNat, (c 1).toNat, (c 2).toNat)

/-- Numerator minus denominator of the multiplicative form before cancellation. -/
def difference (γ c : Triple) : ℤ := weight γ (positive c) - weight γ (positive (-c))

variable {p s V : ℕ} [Fact p.Prime] {γ : Triple}

abbrev Coeff (p : ℕ) [Fact p.Prime] := Fin 3 → ℤ_[p]

/-- A principal-unit representation of the three powered bases. -/
def Represents (s : ℕ) (b : Coeff p) (γ : Triple) : Prop :=
  ∀ i, (γ i : ℤ_[p]) = 1 + p ^ s * b i

theorem represent (hg : ∀ i, (p : ℤ) ^ s ∣ γ i - 1) :
    ∃ b : Coeff p, Represents s b γ := by
  choose a ha using hg
  refine ⟨fun i => a i, fun i => ?_⟩
  rw [show γ i = 1 + p ^ s * a i by linarith [ha i]]
  push_cast
  rfl

def value (hs : 0 < s) (b : Coeff p) (x y z : ℤ_[p]) : ℤ_[p] :=
  principalPower hs (b 0) x * principalPower hs (b 1) y * principalPower hs (b 2) z

theorem add (hs : 0 < s) (b : Coeff p) (x y z u v w : ℤ_[p]) :
    value hs b (x + u) (y + v) (z + w) = value hs b x y z * value hs b u v w := by
  simp only [value, Power.add]
  ring

theorem unit (hs : 0 < s) (b : Coeff p) (x y z : ℤ_[p]) : IsUnit (value hs b x y z) :=
  ((Power.unit hs _ _).mul (Power.unit hs _ _)).mul (Power.unit hs _ _)

variable {b : Coeff p}

theorem natural (hs : 0 < s) (h : Represents s b γ) (i : Index) :
    value hs b i.1 i.2.1 i.2.2 = (weight γ i : ℤ_[p]) := by
  simp only [value, weight, Int.cast_mul, Int.cast_pow, h 0, h 1, h 2, principalPower_natCast]

theorem scaled (hs : 0 < s) (h : Represents s b γ) (i : Index) (l : ℕ) :
    value hs b (l * (i.1 : ℤ_[p])) (l * (i.2.1 : ℤ_[p])) (l * (i.2.2 : ℤ_[p])) =
      (weight γ i : ℤ_[p]) ^ l := by
  rw [← natural hs h]
  simp only [value, ← Nat.cast_mul, principalPower_natCast, mul_pow]
  simp only [← pow_mul, mul_comm l]

def along (hs : 0 < s) (b : Coeff p) (c : Triple) (z : ℤ_[p]) : ℤ_[p] :=
  value hs b (z * c 0) (z * c 1) (z * c 2)

theorem continuous (hs : 0 < s) (b : Coeff p) (c : Triple) :
    Continuous (along hs b c) :=
  (((Power.continuous hs (b 0)).comp (continuous_id.mul continuous_const)).mul
    ((Power.continuous hs (b 1)).comp (continuous_id.mul continuous_const))).mul
    ((Power.continuous hs (b 2)).comp (continuous_id.mul continuous_const))

theorem cancel (hs : 0 < s) (h : Represents s b γ) (c : Triple) :
    along hs b c 1 * (weight γ (positive (-c)) : ℤ_[p]) = weight γ (positive c) := by
  have eq (i : Fin 3) :
      (c i : ℤ_[p]) + ((-c i).toNat : ℤ_[p]) = ((c i).toNat : ℤ_[p]) := by
    have e := congrArg (fun z : ℤ => (z : ℤ_[p])) (Int.toNat_sub_toNat_neg (c i))
    simp only [Int.cast_sub, Int.cast_natCast] at e
    exact (sub_eq_iff_eq_add.mp e).symm
  rw [← natural hs h, ← natural hs h, along, ← add]
  simp only [one_mul, positive, Pi.neg_apply, eq]

/-- The exact integer congruence agrees with the p-adic one without any denominator loss. -/
theorem iff_dvd (hs : 0 < s) (h : Represents s b γ) (c : Triple) :
    (p : ℤ_[p]) ^ V ∣ along hs b c 1 - 1 ↔ (p : ℤ) ^ V ∣ difference γ c := by
  have hu : IsUnit (weight γ (positive (-c)) : ℤ_[p]) := by
    rw [← natural hs h]
    exact unit ..
  rw [← PadicInt.pow_p_dvd_int_iff, difference, Int.cast_sub, ← hu.dvd_mul_left,
    mul_sub, mul_one, mul_comm _ (along hs b c 1), cancel hs h]

theorem extend (hs : 0 < s) (h : Represents s b γ) {c : Triple}
    (hV : (p : ℤ) ^ V ∣ difference γ c) (z : ℤ_[p]) :
    (p : ℤ_[p]) ^ V ∣ along hs b c z - 1 := by
  refine Power.extend (continuous hs b c) ?_ ?_ ((iff_dvd hs h c).mpr hV) z
  · simp [along, value, Power.zero]
  intro x y
  simp only [along, add_mul, add]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Character
