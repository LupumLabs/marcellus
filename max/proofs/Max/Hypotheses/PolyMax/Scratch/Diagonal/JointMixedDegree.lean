import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSurplus
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleTarget

/-! # Degree at the original K231 cutoff

The original one-donor inequality and the bound restricted to the
simultaneously crowded families give the very same degree. The
walk length only affects the leading constant.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDegree

open Challenge Filter JointPolynomialPrice JointMixedDyadic

set_option autoImplicit false
noncomputable section

variable {A B C d : ℕ}

theorem isolated (inc : ∀ᶠ n : ℕ in atTop, 1000*linear n*n*(maxCount n - maxCount (n-1)) ≤
    (1000*linear n*A+69305*n)*maxCount n + C*linear n*n^d) :
    ∃ L : ℕ, IsolatedBound (fun n => L * n^(max d (A+100))) := by
  obtain ⟨N,high⟩ := eventually_atTop.1 inc
  let h := max d (A+100) - 100
  have eq : h+100 = max d (A+100) := by unfold h; omega
  have ha : A ≤ h := by omega
  have hd : d ≤ h+100 := by omega
  let b := max N (1000*(h+140)^2+2)
  let w := (C + maxCount b)*2^100
  have fee : C*2^100 ≤ w := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have nb : N ≤ b := le_max_left ..
  have large : 1000*(h+140)^2+2 ≤ b := le_max_right ..
  have bound (n : ℕ) (hn : 0 < n) : (maxCount n:ℝ) ≤ w*major n h := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases small : n+1 ≤ b
      · have below : maxCount (n+1) ≤ C+maxCount b :=
          (maxCount_mono hn small).trans (Nat.le_add_left ..)
        have side := (one_le_pow₀
          (show (1:ℝ) ≤ ((n+1:ℕ):ℝ) by exact_mod_cast hn) (n := h+100)).trans (lower hn h)
        rw [show (w:ℝ) = ((C+maxCount b:ℕ):ℝ)*2^100 by
          unfold w
          rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat],mul_assoc]
        exact (Nat.cast_le.mpr below).trans (le_mul_of_one_le_right (by positivity) side)
      apply JointMixedSurplus.step (by omega) ha (by omega) hd fee _ (high (n+1) (by omega))
      rw [Nat.succ_sub_one]
      exact ih (by omega)
  refine ⟨w*2^100,(bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr ?_)⟩
  intro n hn
  have final := (bound n hn).trans (mul_le_mul_of_nonneg_left (upper hn h) (Nat.cast_nonneg w))
  rw [← mul_assoc,eq] at final
  exact_mod_cast final

theorem one (test : JointMixedOne.Target 8 A B d) :
    ∃ L : ℕ, IsolatedBound (fun n => L * n^(max (max d 56) (2*A+100))) := by
  obtain ⟨_,inc⟩ := JointMixedRate.recurrence test
  exact isolated inc

theorem residual (test : JointMixedScaleTarget.Target 18 A B d) :
    ∃ L : ℕ, IsolatedBound (fun n => L * n^(max (max d 56) (2*A+100))) := by
  obtain ⟨_,h⟩ := JointMixedScaleTarget.reduce test
  rw [show max 56 (3*18+2) = 56 by decide] at h
  simpa only [max_eq_left (le_max_right d 56)] using one h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDegree
