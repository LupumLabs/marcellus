import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteClaim
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExponent
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitBudget

/-! # A tolerance fixed by the original number of labels

At table level L, take tolerance 2^(-2^floor(L/2)). Eventually
this buys an error δ = 2^(-2·2^floor(L/4)−28), simultaneously
for all arrays. The more precise finite test budgets
(2n−2)(6B+73+9n)+3B+21 bits for error δ = 2^(-B).
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteBits

open JointWeakDeleteGuard JointWeakDeleteGain JointExponent JointBitBudget Filter
open RayShiftGrid SignSpread

set_option autoImplicit false
noncomputable section

variable {n K B d : ℕ}

def bitsFor (n B : ℕ) := (6*B+73+9*n)*2*(n-1)+3*B+21

def inverse (K : ℕ) := 1/(2:ℝ)^K

def margin (L : ℕ) := 2^(L/4)

def errorBits (L : ℕ) := 2*margin L+28

theorem pos (K : ℕ) : 0 < inverse K := by unfold inverse; positivity

theorem one (K : ℕ) : inverse K ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (by norm_num))

theorem safe (L : ℕ) : Safe (margin L) (inverse (errorBits L)) := by
  unfold Safe inverse errorBits
  rw [mul_one_div,div_self (by positivity)]

theorem price_cap (n : ℕ) : 8192*n*price n ≤ 2^(73+9*n) := by
  have small : (n:ℝ) ≤ 2^n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  have w : (width n:ℝ) ≤ 2^5 * (2^n)^2 := by
    rw [width]
    push_cast
    have ge := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg n : (0:ℝ) ≤ n) small 2]
  unfold price RayShiftGrid.scale
  calc
    _ ≤ 8192*2^n*(4*(256*(2^5*((2:ℝ)^n)^2)))^4 := by gcongr
    _ = _ := by rw [pow_add,Nat.mul_comm 9 n,pow_mul]; ring

theorem base_cap (hn : 0 < n) (B : ℕ) :
    inverse (6*B+73+9*n) ≤ base n (inverse B) := by
  have pp := RayShiftChoice.paid n
  have np : 0 < (n:ℝ) := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_left (pow_nonneg (pos B).le 6)
    (by positivity) (price_cap n))
  rw [show 6*B+73+9*n = 6*B+(73+9*n) by omega]
  unfold inverse
  rw [pow_add,Nat.mul_comm 6 B,pow_mul,div_pow,one_pow]
  field_simp; exact le_rfl

theorem affordable (hn : 0 < n) (budget : bitsFor n B ≤ K) :
    inverse K ≤ cost n (inverse B) := by
  have first : inverse K ≤ inverse (bitsFor n B) := by
    unfold inverse
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) budget)
  refine first.trans ?_
  have bp := base_cap hn B
  unfold cost
  calc
    _ = (inverse B)^3 * ((inverse (6*B+73+9*n))^2)^(n-1) / 2^21 := by
      unfold inverse bitsFor
      rw [pow_add,pow_add,pow_mul,pow_mul,Nat.mul_comm 3 B,pow_mul]
      simp only [div_pow,one_pow]
      field_simp
    _ ≤ _ := by
      have lo := pos B
      have hi := pos (6*B+73+9*n)
      gcongr
      norm_num

theorem size (hn : 0 < n) (L : ℕ) :
    bitsFor n (errorBits L) ≤ 1000*n^2 * margin L := by
  have ml : 1 ≤ margin L := Nat.one_le_two_pow
  have e : 6 * errorBits L + 73 + 9 * n ≤ 300*n*margin L := by
    unfold errorBits
    nlinarith
  have h : 3 * errorBits L + 21 ≤ 200 * margin L := by unfold errorBits; omega
  unfold bitsFor
  rw [Nat.add_assoc]
  apply le_trans (Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ e) (Nat.sub_le n 1)) h)
  nlinarith [Nat.mul_le_mul_right (margin L) (show 1 ≤ n^2 by nlinarith)]

theorem eventual (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, inverse (cut (bits n d)) ≤ cost n (inverse (errorBits (bits n d))) := by
  filter_upwards [Rate.poly 1000 (64*d*32*4) 2 (by omega),eventually_gt_atTop 0] with n le hn
  have eq : bits n d/4 = n/(64*d*32*4) := by
    unfold bits Rates.depth
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← Nat.mul_assoc]
  rw [← eq] at le
  apply affordable hn
  apply (size hn _).trans
  apply (Nat.mul_le_mul_right _ le).trans
  unfold cut margin
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteBits
