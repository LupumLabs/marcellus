import Max.Hypotheses.PolyMax.Scratch.SignSpread.Obstruction
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Failure

/-! # Paying for common labels while retaining an exponential population

For an excessive count at denominator d, the loss threshold uses
k = floor(n/(4d)). We choose roughly k/(4 log₂(32d)) common labels.
Even after restricting to a single connected component at precision
2^floor(n/(64d)) bits, there is enough slack for exponentially many
roots. The estimates here do not assume a population bound for good
or bad components.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Rates

open Filter Rate

set_option autoImplicit false
noncomputable section

variable {n d k e b : ℕ}

def bits (d : ℕ) := Nat.clog 2 (32*d) + 1

def labels (n d : ℕ) := allowance n d / (4*bits d)

def depth (n d : ℕ) := n/(64*d)

theorem labels_eq (n d : ℕ) : labels n d = n/(16*d*bits d) := by
  unfold labels allowance
  rw [Nat.div_div_eq_div_mul]
  congr 1
  ring

theorem depth_le (n d : ℕ) : 16 * depth n d ≤ allowance n d := by
  unfold depth allowance
  rw [show 64*d = 4*d*16 by ring,← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

theorem scale (hd : 0 < d) (hn : 4*d ≤ n) : 4*n ≤ 2^(bits d) * allowance n d := by
  let k := allowance n d
  have h : 0 < k := (Nat.le_div_iff_mul_le (by omega : 0 < 4*d)).mpr (by simpa using hn)
  have rem := Nat.mod_lt n (by omega : 0 < 4*d)
  have div : n % (4*d) + 4*d*k = n := Nat.mod_add_div _ _
  have one := Nat.le_mul_of_pos_right d h
  rw [mul_assoc] at div
  have bd : 32*d ≤ 2^(bits d) := (Nat.le_pow_clog (by decide : 1 < 2) (32*d)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  apply le_trans _ (Nat.mul_le_mul_right k bd)
  rw [mul_assoc]
  omega

theorem small (n d : ℕ) : 4*labels n d ≤ allowance n d := by
  have le := Nat.mul_div_le (allowance n d) (4*bits d)
  exact le_trans (Nat.mul_le_mul_right _ (by unfold bits; omega)) le

theorem paid (big : 4*bits d ≤ allowance n d) :
    (2^bits d)^(labels n d+1) * 2^(8*depth n d) ≤ (2:ℕ)^(allowance n d) := by
  have le : 4*bits d * labels n d ≤ allowance n d := Nat.mul_div_le _ _
  rw [mul_assoc] at le
  rw [← pow_mul,← pow_add,mul_add,mul_one]
  exact Nat.pow_le_pow_right (by decide) (by have := depth_le n d; omega)

theorem fit (C n e : ℕ) (he : 1 ≤ e) (hn : C*n ≤ 2^e) :
    C*n*(2^e+1)^3 * 2^e ≤ 2^(8*e) := by
  have b : 2^e+1 ≤ 2^(e+1) := by
    rw [pow_succ]
    have : 1 ≤ (2:ℕ)^e := Nat.one_le_two_pow
    omega
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn (Nat.pow_le_pow_left b 3))) ?_
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem eventual (C : ℕ) (hd : 0 < d) : ∀ᶠ n : ℕ in atTop,
    4*d ≤ n ∧ 4*bits d ≤ allowance n d ∧ 1 ≤ depth n d ∧ C*n ≤ 2^depth n d := by
  filter_upwards [poly C (64*d) 1 (by omega),eventually_ge_atTop (64*d),
    eventually_ge_atTop (4*bits d*(4*d))] with n h h₁ h₂
  exact ⟨by omega,(Nat.le_div_iff_mul_le (by omega : 0 < 4*d)).mpr h₂,
    (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr (by simpa using h₁),
    by simpa [depth] using h⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Rates
