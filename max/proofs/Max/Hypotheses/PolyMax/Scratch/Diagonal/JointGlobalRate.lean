import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalCharge

/-! # Uniform cost of the global comparison at each K261 precision -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalRate

open Electrostatics JointGlobalPartition JointGlobalNested JointMixedRepeat
open JointGlobalFactors JointGlobalClear JointGlobalRadius JointGlobalTail JointGlobalCount
open JointMixedRegularTest JointMixedSectionPrice
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n]

theorem cubic (m : ℕ) : (m+2)^3 ≤ 64*2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases h : m < 3
    · interval_cases m <;> decide
    rw [pow_succ 2,← mul_assoc]
    have h₁ : 3 ≤ m := by omega
    have h₂ := Nat.mul_le_mul_right m h₁
    have h₃ := Nat.mul_le_mul_right (m*m) h₁
    nlinarith only [h₁,h₂,h₃,ih]

def rate := 1 + 10*(40000*4)^3*64

theorem price (n l : ℕ) [NeZero n] : cost n (finer (bits n l)) ≤ rate*n^(3*l+7) := by
  have pos := NeZero.pos n
  have one := Nat.one_le_pow l n pos
  have log : (Nat.log 2 n+2)^3 ≤ 64*n :=
    (cubic _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (NeZero.ne n)))
  have sp : span n (steps (finer (bits n l))) ≤ n * (40000*n^l) := by
    unfold span power steps finer depth scaleBits bits
    apply (Nat.add_le_add_left (show 1 ≤ n from pos) _).trans
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have sz : size n ≤ 4*n*(Nat.log 2 n+2) := by
    unfold size base order
    nlinarith
  rw [rate,add_mul,one_mul,cost,budget]
  refine Nat.add_le_add ((Nat.sub_le _ _).trans (Nat.le_self_pow (by omega) n)) ?_
  calc
    _ ≤ 2*(5*(n*(40000*n^l)*(4*n*(Nat.log 2 n+2)))^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul sp sz) _))
    _ = 10*(40000*4)^3*n^(3*l+6)*(Nat.log 2 n+2)^3 := by ring
    _ ≤ 10*(40000*4)^3*n^(3*l+6)*(64*n) := Nat.mul_le_mul_left _ log
    _ = _ := by ring

theorem all :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {S T : Finset Space}, Inventory p q S → T ⊆ S → ∀ l ≤ 18,
      S.card ≤ 2*charge p q T 18 l + 2*(S \ T).card + K*n^(max 55 (3*l+7)) := by
  obtain ⟨K,h⟩ := JointGlobalCharge.large
  refine ⟨rate+K,?_⟩
  intro n _ p q S T r sub l le
  apply (h r sub 18 l le).trans
  rw [add_assoc,add_mul]
  exact Nat.add_le_add_left (Nat.add_le_add ((price n l).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos n) (le_max_right ..))))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos n)
      (show JointMixedScaleBudget.order 18 + 1 ≤ max 55 (3*l+7) from le_max_left ..)))) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalRate
