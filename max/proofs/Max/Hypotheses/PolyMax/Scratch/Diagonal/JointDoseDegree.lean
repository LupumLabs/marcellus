import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRate

/-! # Only fifty degrees for the single omission charge

Apply the dyadic majorant to the square of the maximal inventory.
When the original inventory is already polynomial no step is needed.
Otherwise a single unit of slack absorbs the additive term.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDegree

open Challenge Filter JointPolynomialPrice JointMixedDyadic
set_option autoImplicit false
noncomputable section

variable {A C d : ℕ}

private theorem difference (x y : ℕ) : x^2-y^2 ≤ 2*(x-y)*x := by
  rcases le_total x y with le|le
  · rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left le _)]
    exact Nat.zero_le _
  rw [Nat.sub_le_iff_le_add]
  have eq := Nat.sub_add_cancel le
  nlinarith [congrArg (fun z : ℕ => z^2) eq,congrArg (fun z : ℕ => (x-y)*z) eq]

theorem square {n x y : ℕ} [NeZero n]
    (inc : 2000*linear n*n*(x-y) ≤ (2000*linear n*A+69304*n)*x+C*linear n*n^d)
    (large : C*n^d ≤ x) :
    1000*linear n*n*(x^2-y^2) ≤ (1000*linear n*(2*A)+69305*n)*x^2 := by
  have fee : C*linear n*n^d ≤ n*x := by
    rw [mul_comm C, mul_assoc]
    exact Nat.mul_le_mul (JointPolynomialPrice.range n).1 large
  calc
    _ ≤ 1000*linear n*n*(2*(x-y)*x) := Nat.mul_le_mul_left _ (difference ..)
    _ = 2000*linear n*n*(x-y)*x := by ring
    _ ≤ ((2000*linear n*A+69304*n)*x+n*x)*x :=
      Nat.mul_le_mul_right _ (inc.trans (Nat.add_le_add_left fee _))
    _ = _ := by ring

theorem isolated (inc : ∀ᶠ n : ℕ in atTop, 2000*linear n*n*(maxCount n - maxCount (n-1)) ≤
    (2000*linear n*A+69304*n)*maxCount n + C*linear n*n^d) :
    ∃ L : ℕ, IsolatedBound (fun n => L*n^(max d (A+50))) := by
  obtain ⟨N,high⟩ := eventually_atTop.mp inc
  let k := max d (A+50)
  let h := 2*k-100
  have eq : h+100 = k*2 := by unfold h k; omega
  have ha : 2*A ≤ h := by unfold h k; omega
  let b := max N (1000*(h+140)^2+2)
  let v := C+maxCount b
  let w := v^2*2^100
  have nb : N ≤ b := le_max_left ..
  have large : 1000*(h+140)^2+2 ≤ b := le_max_right ..
  have start (n) (hn : 0 < n) (low : maxCount n ≤ v*n^k) :
      ((maxCount n ^ 2 : ℕ):ℝ) ≤ w*major n h := by
    apply (Nat.cast_le.mpr (Nat.pow_le_pow_left low 2)).trans
    simp only [w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul,← eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (lower hn h) (by positivity)
  have bound (n) (hn : 0 < n) : ((maxCount n ^ 2 : ℕ):ℝ) ≤ w*major n h := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases small : n+1 ≤ b
      · exact start _ hn (((maxCount_mono hn small).trans (Nat.le_add_left ..)).trans
          (Nat.le_mul_of_pos_right v (pow_pos hn k)))
      rcases le_total (maxCount (n+1)) (C*(n+1)^d) with le|le
      · exact start _ hn (le.trans (Nat.mul_le_mul (Nat.le_add_right ..)
          (Nat.pow_le_pow_right hn (le_max_left ..))))
      have step := square (high (n+1) (by omega)) le
      apply JointMixedSurplus.step (d := 0) (C := 0) (by omega) ha (by omega)
        (Nat.zero_le _) (by simp) _ (step.trans (Nat.le_add_right ..))
      rw [Nat.succ_sub_one]
      exact ih (by omega)
  refine ⟨v*2^100,(bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr ?_)⟩
  intro n hn
  have final := (bound n hn).trans (mul_le_mul_of_nonneg_left (upper hn h) (Nat.cast_nonneg w))
  rw [← mul_assoc,eq,show w = v^2*2^100 from rfl,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_ofNat,pow_mul] at final
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow]
  have e := final.trans_eq (by
    ring : _ = (v:ℝ)^2 * ((2:ℝ)^100)^2 * ((n:ℝ)^k)^2)
  exact_mod_cast e

theorem degree {M k R a J K B : ℕ} (h : JointDoseTarget.Target M k R a J K A B d) :
    ∃ L : ℕ, IsolatedBound (fun n => L*n^(max (max d 56) (A+50))) := by
  obtain ⟨_,inc⟩ := JointDoseRate.recurrence h
  exact isolated inc

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDegree
