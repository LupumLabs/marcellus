import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Average

/-! # Exact mass at a common direction -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private def mixed (a : Space) (d k : ℕ) :=
  mean ((1 + linear a)^d * linear a ^ k)

private theorem succ (a : Space) (d k : ℕ) :
    mixed a (d+1) k = mixed a d k + mixed a d (k+1) := by
  unfold mixed
  rw [← map_add,pow_succ,pow_succ]
  congr 1
  ring

private theorem recurrence (a : Space) (ha : ‖a‖ = 1) (d k : ℕ) :
    ((d:ℝ) + k + 2) * mixed a d (k+1) =
      k * mixed a d (k-1) + d * mixed a d k := by
  induction d generalizing k with
  | zero =>
    have id := moment (univ : Finset (Fin k)) (fun _ => a) a
    simp only [monomial,prod_const,card_univ,Fintype.card_fin,
      card_erase_of_mem (mem_univ _),real_inner_self_eq_norm_sq,ha,one_pow,one_mul,
      sum_const,nsmul_eq_mul] at id
    simpa only [mixed,pow_zero,one_mul,Nat.cast_zero,zero_add,zero_mul,add_zero,pow_succ']
      using id
  | succ d ih =>
    rw [succ,succ,succ]
    push_cast
    have left := ih k
    have right := ih (k+1)
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at right
    cases k with
    | zero =>
      simp only [Nat.cast_zero] at *
      linarith only [left,right]
    | succ k =>
      simp only [Nat.add_sub_cancel] at *
      linarith only [left,right]

private theorem mass (a : Space) (ha : ‖a‖ = 1) (d : ℕ) :
    ((d:ℝ)+1) * mixed a d 0 = 2^d := by
  induction d with
  | zero => simp [mixed]
  | succ d ih =>
    have id := recurrence a ha d 0
    rw [succ,pow_succ]
    push_cast
    simp only [Nat.cast_zero,add_zero,zero_mul,zero_add] at id
    linarith only [id,ih]

theorem mean_power (a : Space) (ha : ‖a‖ = 1) (d : ℕ) :
    mean ((1+linear a)^d) = 2^d / ((d:ℝ)+1) := by
  rw [eq_div_iff (by positivity),mul_comm]
  simpa only [mixed,pow_zero,mul_one] using mass a ha d

theorem mean_constant {ι : Type*} (s : Finset ι) (a : Space) (ha : ‖a‖ = 1) :
    mean (likelihood s (fun _ => a)) = 1 / ((s.card:ℝ)+1) := by
  rw [likelihood,prod_const,map_smul,smul_eq_mul,mean_power a ha]
  field_simp

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
