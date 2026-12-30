import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Quartic
import Mathlib.NumberTheory.Multiplicity

/-! # Valuation loss from the outer common divisor

Apply the integer lifting-the-exponent identity to the two unsigned monomials.
At two the identity uses divisibility of their difference by four. The powered
models supply divisibility by eight. Both differences must be nonzero to pass
from extended multiplicities to the finite valuation convention.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Lifting

open Pullback Powered Character Cleared

set_option autoImplicit false
noncomputable section

variable {p s g : ℕ} {x y : ℤ} {γ b c : Triple}

theorem multiplicity [Fact p.Prime] (h : x ≠ 0) :
    (padicValInt p x : ℕ∞) = emultiplicity (p : ℤ) x := by
  rw [padicValInt, padicValNat_eq_emultiplicity (Int.natAbs_ne_zero.mpr h),
    ← Int.natCast_emultiplicity, Int.natCast_natAbs]
  rcases le_total 0 x with u | u
  · rw [abs_of_nonneg u]
  rw [abs_of_nonpos u, emultiplicity_neg]

theorem powers [hp : Fact p.Prime] (hs : 0 < s) (even : p = 2 → 2 ≤ s)
    (hxy : (p : ℤ) ^ s ∣ x - y) (hx : ¬(p : ℤ) ∣ x)
    (h : x - y ≠ 0) (hg : 0 < g) (hne : x ^ g - y ^ g ≠ 0) :
    padicValInt p (x ^ g - y ^ g) = padicValInt p (x - y) + padicValNat p g := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, multiplicity hne, multiplicity h,
    padicValNat_eq_emultiplicity hg.ne']
  by_cases two : p = 2
  · subst p
    have e : 4 ∣ x - y := (by norm_num : (4 : ℤ) ∣ (2 : ℤ) ^ 2).trans
      ((pow_dvd_pow _ (even rfl)).trans hxy)
    rw [← Int.natCast_emultiplicity]
    exact Int.two_pow_sub_pow' g e hx
  exact Int.emultiplicity_pow_sub_pow hp.out (hp.out.odd_of_ne_two two)
    ((dvd_pow_self _ hs.ne').trans hxy) hx g

theorem depth [Fact p.Prime] (m : Model p s γ) (hc : c ≠ 0) :
    (p : ℤ) ^ s ∣ difference γ c := by
  have h := (OneUnit.iff_valuation.mp (Exceptional.original m c)).resolve_left
    (independent m hc)
  rw [Form.valuation m.depth (fun i => lt_trans zero_lt_one (m.large i))
    m.principal (nonzero m hc), Int.ofNat_le] at h
  exact (pow_dvd_pow _ h).trans (padicValInt_dvd _)

theorem toNat (g : ℕ) (z : ℤ) : ((g : ℤ) * z).toNat = z.toNat * g := by
  rcases le_total 0 z with h | h
  · rw [Int.toNat_mul (Int.natCast_nonneg g) h, Int.toNat_natCast, mul_comm]
  rw [Int.toNat_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg g) h),
    Int.toNat_eq_zero.mpr h, zero_mul]

theorem scaling (γ : Triple) (e : ∀ i, b i = g * c i) :
    weight γ (positive b) = weight γ (positive c) ^ g := by
  simp only [weight, positive, e, toNat, pow_mul, mul_pow]

theorem exact_loss (m : Model p s γ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hg : 0 < g) (e : ∀ i, b i = g * c i) :
    padicValRat p (Form.value γ b - 1) =
      padicValRat p (Form.value γ c - 1) + padicValNat p g := by
  letI : Fact p.Prime := ⟨m.prime⟩
  have pos (i) := lt_trans zero_lt_one (m.large i)
  rw [Form.valuation m.depth pos m.principal (nonzero m hb),
    Form.valuation m.depth pos m.principal (nonzero m hc), ← Nat.cast_add, Nat.cast_inj]
  have en (i) : (-b) i = g * (-c) i := by simp only [Pi.neg_apply, e, mul_neg]
  have d : difference γ b =
      weight γ (positive c) ^ g - weight γ (positive (-c)) ^ g := by
    rw [difference, scaling γ e, scaling γ en]
  rw [d]
  exact powers m.depth (fun h => le_trans (by decide) (m.even h))
    (depth m hc) (Form.units m.depth m.principal _) (nonzero m hc) hg
    (d.symm.trans_ne (nonzero m hb))

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Lifting
