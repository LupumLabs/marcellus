import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOrder
import Max.Hypotheses.PolyMax.Angular.Extraction

/-! # A polynomial extraction of one null moment

Rotate the unit observation direction in the plane of the chosen null
pair. Multiplication by ζᵏ clears all negative powers in the signed
Legendre polynomial of degree k on that circle. At the centre only its
extreme Fourier coefficient remains. Its reciprocal costs at most k+1.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveFourier

open Complex HeightAdaptiveOrder

set_option autoImplicit false
noncomputable section

def top : ℕ → ℝ
  | 0 => 1
  | k+1 => ((2*(k:ℝ)+1)*top k)/(2*((k:ℝ)+1))

theorem price (k : ℕ) : 1 ≤ ((k:ℝ)+1)*top k := by
  induction k with
  | zero => simp [top]
  | succ k ih =>
    have pos := pos_of_mul_pos_right (zero_lt_one.trans_le ih) (by positivity)
    rw [top,Nat.cast_succ,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ 2*((k:ℝ)+1) by positivity),
      mul_nonneg (Nat.cast_nonneg k) pos.le]

theorem positive (k : ℕ) : 0 < top k :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (price k)) (by positivity)

def bias (a b : ℝ) (ζ : ℂ) := (ζ^2+1)/2*a + (ζ^2-1)/(2*I)*b

theorem bias_zero (a b : ℝ) : bias a b 0 = (a+I*b)/2 := by
  rw [bias,zero_pow (by decide : 2 ≠ 0)]
  field_simp
  linear_combination -(b:ℂ)*I_sq

theorem bias_circle (a b : ℝ) {ζ : ℂ} (one : ‖ζ‖ = 1) :
    bias a b ζ = ζ * ((ζ.re*a+ζ.im*b : ℝ) : ℂ) := by
  have h := mul_conj ζ
  rw [normSq_eq_norm_sq,one,one_pow,ofReal_one] at h
  rw [bias,ofReal_add,ofReal_mul,ofReal_mul,re_eq_add_conj,im_eq_sub_conj]
  field_simp
  linear_combination ((b:ℂ)-I*a)*h

def lift (a b : ℝ) : ℕ → ℂ → ℂ
  | 0,_ => 1
  | 1,ζ => -bias a b ζ
  | k+2,ζ => -((2*(k:ℂ)+3)*(bias a b ζ * lift a b (k+1) ζ) +
      ((k:ℂ)+1)*ζ^2*lift a b k ζ) / ((k:ℂ)+2)

theorem smooth (a b : ℝ) (k : ℕ) : Differentiable ℂ (lift a b k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [show lift a b 0 = fun _ => 1 by funext; rw [lift]]
      using (differentiable_const (𝕜 := ℂ) (c := (1:ℂ)) (E := ℂ))
  | one =>
    rw [show lift a b 1 = fun ζ => -bias a b ζ by funext; rw [lift]]
    unfold bias
    fun_prop
  | more k h g =>
    rw [show lift a b (k+2) = _ from funext (fun ζ => lift.eq_3 a b ζ k)]
    unfold bias
    fun_prop

theorem lift_zero (a b : ℝ) (k : ℕ) :
    lift a b k 0 = (top k:ℂ) * (-(a+I*b))^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lift,top]
  | one =>
    rw [lift,top,top,bias_zero]
    push_cast
    ring
  | more k _ g =>
    rw [lift,top,bias_zero,g]
    push_cast
    rw [zero_pow (by decide : 2 ≠ 0),pow_succ _ (k+1),div_mul_eq_div_div]
    ring

theorem lift_circle (a b : ℝ) (k : ℕ) {ζ : ℂ} (one : ‖ζ‖ = 1) :
    lift a b k ζ = ζ^k * (poly k (ζ.re*a+ζ.im*b) : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lift,poly]
  | one => rw [lift,poly,bias_circle a b one,ofReal_neg,pow_one,mul_neg]
  | more k h g =>
    rw [lift,poly,bias_circle a b one,h,g]
    push_cast
    rw [pow_succ _ (k+1),pow_succ]
    ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveFourier
