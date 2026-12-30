import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Power

/-! # Principal rational bases

A principal rational base is a rational number represented by 1 + p^s b
for a p-adic integer b. The condition permits the identity and all signed
powers. For nonidentity bases it is exactly a valuation lower bound.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneUnit

open scoped Padic
open Max.Arithmetic.PadicInterpolationDeterminant

set_option autoImplicit false
noncomputable section

variable {p s V : ℕ} [hp : Fact p.Prime] {α β : ℚ} {a : ℤ_[p]}

def Lift (s : ℕ) (α : ℚ) (a : ℤ_[p]) : Prop :=
  (α : ℚ_[p]) = ↑(1 + (p : ℤ_[p]) ^ s * a)

def Principal (p : ℕ) [Fact p.Prime] (s : ℕ) (α : ℚ) : Prop :=
  ∃ a : ℤ_[p], Lift s α a

theorem divisibility (h : (a : ℚ_[p]) = (α : ℚ_[p])) (hn : α ≠ 0) :
    (p : ℤ_[p]) ^ V ∣ a ↔ (V : ℤ) ≤ padicValRat p α := by
  have ha : a ≠ 0 := PadicInt.coe_ne_zero.mp (h.trans_ne (Rat.cast_ne_zero.mpr hn))
  rw [Power.norm_iff, PadicInt.norm_le_pow_iff_le_valuation _ ha,
    ← Padic.valuation_ratCast, ← h, PadicInt.valuation_coe, Int.ofNat_le]

theorem iff_valuation :
    Principal p s α ↔ α = 1 ∨ (s : ℤ) ≤ padicValRat p (α - 1) := by
  constructor
  · rintro ⟨a, ha⟩
    by_cases h : α = 1
    · exact Or.inl h
    have e : (((p : ℤ_[p]) ^ s * a : ℤ_[p]) : ℚ_[p]) = ↑(α - 1) := by
      rw [Rat.cast_sub, ha, Rat.cast_one, PadicInt.coe_add, PadicInt.coe_one, add_sub_cancel_left]
    exact Or.inr ((divisibility e (sub_ne_zero.mpr h)).mp (dvd_mul_right _ _))
  rintro (rfl | h)
  · exact ⟨0, by simp [Lift]⟩
  by_cases ha : α = 1
  · exact ⟨0, by simp [Lift, ha]⟩
  have hnorm : ‖((α - 1 : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast]
    exact (Int.natCast_nonneg s).trans h
  let b : ℤ_[p] := ⟨↑(α - 1), hnorm⟩
  have hb : (b : ℚ_[p]) = ↑(α - 1) := rfl
  obtain ⟨a, e⟩ := (divisibility hb (sub_ne_zero.mpr ha)).mpr h
  refine ⟨a, ?_⟩
  rw [Lift, ← e, PadicInt.coe_add, PadicInt.coe_one, hb, Rat.cast_sub, Rat.cast_one]
  ring

theorem integer {n : ℤ} (h : (p : ℤ) ^ s ∣ n - 1) : Principal p s n := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_⟩
  rw [Lift, Rat.cast_intCast, show n = 1 + p ^ s * b by linarith]
  push_cast
  rfl

theorem mul (h : Principal p s α) (g : Principal p s β) : Principal p s (α * β) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  refine ⟨a + b + (p : ℤ_[p]) ^ s * a * b, ?_⟩
  rw [Lift, Rat.cast_mul, ha, hb, ← PadicInt.coe_mul]
  exact congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (by ring)

theorem natural (hs : 0 < s) (h : Lift s α a) (n : ℕ) :
    (principalPower hs a n : ℚ_[p]) = ((α ^ n : ℚ) : ℚ_[p]) := by
  rw [principalPower_natCast, PadicInt.coe_pow, Rat.cast_pow, h]

theorem signed (hs : 0 < s) (h : Lift s α a) (n : ℤ) :
    (principalPower hs a n : ℚ_[p]) = ((α ^ n : ℚ) : ℚ_[p]) := by
  induction n using Int.negInduction with
  | nat n => rw [Int.cast_natCast, zpow_natCast, natural hs h]
  | neg ih n =>
    rw [Int.cast_neg, zpow_neg, Rat.cast_inv, ← ih, Int.cast_natCast]
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    rw [← PadicInt.coe_mul, ← Power.add, add_neg_cancel, Power.zero, PadicInt.coe_one]

theorem power (hs : 0 < s) (h : Principal p s α) (n : ℤ) : Principal p s (α ^ n) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨r, hr⟩ := principalPower_linear hs a n
  refine ⟨a * n + (p : ℤ_[p]) ^ s * r, ?_⟩
  rw [Lift, ← signed hs ha, hr]

/-- Passing to a nontrivial signed power of a principal unit cannot reduce
the valuation. No inequality is asserted at an identity power. -/
theorem monotone (hs : 0 < s) (h : Principal p s α) (ha : α ≠ 1) {n : ℤ} (hn : α ^ n ≠ 1) :
    padicValRat p (α - 1) ≤ padicValRat p (α ^ n - 1) := by
  have hv := (iff_valuation.mp h).resolve_left ha
  let V := (padicValRat p (α - 1)).toNat
  have eq : (V : ℤ) = padicValRat p (α - 1) :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hv)
  have pos : 0 < V := by omega
  have h' : Principal p V α := iff_valuation.mpr (Or.inr eq.le)
  exact eq.ge.trans ((iff_valuation.mp (power pos h' n)).resolve_left hn)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneUnit
