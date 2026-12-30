import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialPrice
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGrowth
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Pay the variable angular coefficient over a dyadic interval

Between consecutive doublings of D, use an exponential factor
exp(69.31 (n/D − 1)). At the doubling the jump of D^100 pays
for resetting this factor, since exp(69.31) < 2^100.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDyadic

open JointPolynomialPrice

set_option autoImplicit false
noncomputable section

def rate : ℝ := 6931 / 100
def depth (n : ℕ) : ℝ := linear n
def weight (n : ℕ) : ℝ := depth n ^ 100 * Real.exp (rate * (n / depth n - 1))
def major (n h : ℕ) : ℝ := (n:ℝ)^h * weight n

variable {n : ℕ}

theorem rate_pos : 0 < rate := by unfold rate; norm_num

theorem reset : Real.exp rate ≤ 2^100 := by
  have low : rate ≤ ((100:ℕ):ℝ)*Real.log 2 := by
    unfold rate
    push_cast
    linarith [Real.log_two_gt_d9]
  apply (Real.exp_le_exp.mpr low).trans_eq
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem pos (n : ℕ) : 0 < depth n := by
  unfold depth linear
  positivity

theorem lengths (hn : 0 < n) : depth n ≤ n ∧ (n:ℝ) < 2 * depth n := by
  letI : NeZero n := ⟨by omega⟩
  unfold depth
  exact_mod_cast JointPolynomialPrice.range n

theorem ratio (hn : 0 < n) : 1 ≤ n / depth n ∧ n / depth n < 2 :=
  ⟨(le_div_iff₀ (pos n)).mpr (by simpa using (lengths hn).1),
    (div_lt_iff₀ (pos n)).mpr (lengths hn).2⟩

theorem base (hn : 0 < n) : depth n ^ 100 ≤ weight n :=
  le_mul_of_one_le_right (pow_nonneg (pos n).le _)
    (Real.one_le_exp (mul_nonneg rate_pos.le (sub_nonneg.mpr (ratio hn).1)))

theorem lower (hn : 0 < n) (h : ℕ) : (n:ℝ)^(h+100) ≤ 2^100 * major n h := by
  have side := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) (lengths hn).2.le 100
  rw [mul_pow] at side
  rw [pow_add,major,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (side.trans (mul_le_mul_of_nonneg_left (base hn) (by positivity))) (by positivity)

theorem upper (hn : 0 < n) (h : ℕ) : major n h ≤ 2^100 * (n:ℝ)^(h+100) := by
  have fee : Real.exp (rate * (n / depth n - 1)) ≤ 2^100 := by
    apply le_trans _ reset
    apply Real.exp_le_exp.mpr
    exact mul_le_of_le_one_right rate_pos.le (by linarith [(ratio hn).2])
  rw [major,weight,pow_add,mul_left_comm (2^100:ℝ),mul_comm (2^100:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (pos n).le (lengths hn).1 _) fee
      (Real.exp_pos _).le (by positivity)) (by positivity)

theorem choices (n : ℕ) : depth (n-1) = depth n ∨ 2*depth (n-1) ≤ depth n := by
  rcases (Nat.log_mono_right (b := 2) (Nat.sub_le n 1)).eq_or_lt with eq|lt
  · left
    unfold depth linear
    rw [eq]
  right
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) lt
  rw [pow_succ'] at le
  unfold depth linear
  exact_mod_cast le

theorem rise (hn : 2 ≤ n) : Real.exp (rate/depth n) * weight (n-1) ≤ weight n := by
  have dn := pos n
  have dp := pos (n-1)
  have old : ((n-1:ℕ):ℝ) = n-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rcases choices n with eq|up
  · rw [weight,weight,eq,old,mul_left_comm,← Real.exp_add,
      show rate / depth n + rate * (((n:ℝ)-1) / depth n - 1) =
        rate * (n / depth n - 1) by ring]
  have prev := (lengths (by omega : 0 < n-1)).2
  have upper : (n:ℝ) ≤ 2 * depth (n-1) := by
    unfold depth at prev ⊢
    have : n-1 < 2*linear (n-1) := by exact_mod_cast prev
    exact_mod_cast (by omega : n ≤ 2*linear (n-1))
  have small : 1/depth n + ((n-1:ℕ):ℝ) / depth (n-1) ≤ 2 := by
    apply (add_le_add_left (one_div_le_one_div_of_le dp (by linarith : depth (n-1) ≤ depth n))
      _).trans
    rw [← add_div,old,add_sub_cancel,div_le_iff₀ dp]
    exact upper
  have lim : rate/depth n + rate * (((n-1:ℕ):ℝ) / depth (n-1) - 1) ≤ rate := by
    have rp := rate_pos
    linear_combination rate * small
  apply le_trans _ (base (by omega : 0 < n))
  rw [weight,mul_left_comm,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr lim).trans reset)
    (pow_nonneg dp.le _)).trans
  rw [mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) up _

theorem slope (hn : 2 ≤ n) (h : ℕ) :
    (n + ((h:ℝ) + rate * (n/depth n))) * major (n-1) h ≤ n * major n h := by
  have dn := pos n
  have rp := rate_pos
  have prev := pos (n-1)
  have sp : ((n:ℝ)+h)*((n-1:ℕ):ℝ)^h ≤ n*(n:ℝ)^h := by
    exact_mod_cast JointWeakDeleteGrowth.slope n h (by omega)
  have wp : 0 ≤ weight (n-1) := by unfold weight; positivity
  have low : ((n:ℝ) + (h + rate*(n/depth n))) ≤
      ((n:ℝ)+h) * Real.exp (rate/depth n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (rate/depth n))
      (by positivity : 0 ≤ (n:ℝ) + h))
    have part : 0 ≤ (h:ℝ)*(rate/depth n) := by positivity
    linear_combination part
  apply (mul_le_mul_of_nonneg_right low (show 0 ≤ major (n-1) h by unfold major; positivity)).trans
  rw [major,major,mul_mul_mul_comm,← mul_assoc (n:ℝ)]
  exact mul_le_mul sp (rise hn) (by positivity) (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDyadic
