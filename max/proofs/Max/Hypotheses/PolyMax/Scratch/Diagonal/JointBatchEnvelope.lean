import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRise

/-! # One induction for changing shortening and one-donor wins

The factor f may be constant or absorb the cost of a rare vote.
No condition separates the sizes where the two estimates hold.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchEnvelope

open Challenge Filter JointPolynomialPrice JointMixedDyadic JointBatchRise
set_option autoImplicit false
noncomputable section

variable {f : ℕ → ℕ} {n m t h a A B C D L w : ℕ}

def Increment (n A B a : ℕ) :=
  1000*linear n*n*(maxCount n - maxCount (n-1)) ≤
    (1000*linear n*A+69305*n)*maxCount n + B*linear n*n^a

def Short (n : ℕ) (f : ℕ → ℕ) (C : ℕ) :=
  ∃ L t : ℕ, 0 < t ∧ 4*t ≤ 3*n ∧ L*f t ≤ 2^23*f n ∧
    maxCount n ≤ L*(maxCount t+C*n^55)

theorem shortening (hn : 0 < n) (ht : 0 < t) (drop : 4*t ≤ 3*n)
    (pos : 1 ≤ f t) (room : L*f t ≤ 2^23*f n) (fee : 2*(2^23*C)*2^100 ≤ w)
    (old : (maxCount t:ℝ) ≤ ((w*f t:ℕ):ℝ)*major t h)
    (le : maxCount n ≤ L*(maxCount t+C*n^55)) :
    (maxCount n:ℝ) ≤ ((w*f n:ℕ):ℝ)*major n h := by
  have pay := poly hn (by omega : 55 ≤ h+100) fee
  have small := shrink ht drop h room
  have low : (L:ℝ) ≤ (2:ℝ)^23*f n := by
    exact_mod_cast (Nat.le_mul_of_pos_right L pos).trans room
  have cut : (maxCount n:ℝ) ≤ L*(maxCount t+C*(n:ℝ)^55) := by exact_mod_cast le
  rw [Nat.cast_mul] at old ⊢
  push_cast at pay
  linear_combination cut + (L:ℝ)*old + (w:ℝ)*small/2 +
    (f n:ℝ)*pay/2 + (C:ℝ)*(n:ℝ)^55*low

theorem envelope (mono : Monotone f) (pos : ∀ t, 1 ≤ f t)
    (wins : ∀ᶠ n : ℕ in atTop, Short n f C ∨ Increment n A B a) :
    ∃ W : ℕ, ∀ n, 0 < n → maxCount n ≤ W*f n*n^(max a (A+100)) := by
  obtain ⟨N,high⟩ := eventually_atTop.mp wins
  let h := max a (A+100) - 100
  have eq : h+100 = max a (A+100) := by unfold h; omega
  have ha : A ≤ h := by omega
  have hd : a ≤ h+100 := by omega
  let b := max N (1000*(h+140)^2+2)
  let s := B + 2*(2^23*C) + maxCount b
  let w := s*2^100
  have fee : 2*(2^23*C)*2^100 ≤ w := Nat.mul_le_mul_right _ (by unfold s; omega)
  have nb : N ≤ b := le_max_left ..
  have large : 1000*(h+140)^2+2 ≤ b := le_max_right ..
  have bound (n : ℕ) (hn : 0 < n) : (maxCount n:ℝ) ≤ ((w*f n:ℕ):ℝ)*major n h := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have inc := Nat.le_mul_of_pos_right w (pos n)
      by_cases tiny : n ≤ b
      · have below : maxCount n ≤ s := (maxCount_mono hn tiny).trans (Nat.le_add_left ..)
        have side := (one_le_pow₀
          (show (1:ℝ) ≤ n by exact_mod_cast hn) (n := h+100)).trans (lower hn h)
        apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr inc) (nn ..))
        rw [show (w:ℝ) = (s:ℝ)*2^100 by
          unfold w
          rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat],mul_assoc]
        exact (Nat.cast_le.mpr below).trans (le_mul_of_one_le_right (by positivity) side)
      rcases high n (by omega) with ⟨L,t,ht,drop,room,le⟩|step
      · exact shortening hn ht drop (pos t) room fee (ih t (by omega) ht) le
      have price : B*2^100 ≤ w*f n :=
        (Nat.mul_le_mul_right _ (show B ≤ s by unfold s; omega)).trans inc
      apply JointMixedSurplus.step (by omega) ha (by omega) hd price _ step
      exact (ih (n-1) (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (mono (Nat.sub_le ..)))) (nn ..))
  refine ⟨w*2^100,fun n hn => ?_⟩
  have done := (bound n hn).trans
    (mul_le_mul_of_nonneg_left (upper hn h) (Nat.cast_nonneg _))
  rw [Nat.cast_mul,← mul_assoc,mul_right_comm (w:ℝ),eq] at done
  exact_mod_cast done

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchEnvelope
