import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBudget

/-! # A size-dependent alternative with arbitrary batch certificates

Use one original prepared family at each size. The reciprocal
coverage may include both a lost fraction of roots and a lost
fraction of votes. No common winning branch is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchEither

open Electrostatics Challenge Filter JointMixedNetwork JointMixedNetworkPrice
open JointMixedStar JointOrderStar JointWeakDeleteGeneric JointBatchEnvelope JointBatchBudget
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {f w : ℕ → ℕ} {n m M k R a J K h H A B d W D C E : ℕ}

def Target (M k R a J K h H A B d : ℕ) (w : ℕ → ℕ) :=
  ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], Win m M k R a J K h H A B d (w (m+1))

theorem growth (mono : Monotone f) (pos : ∀ t, 1 ≤ f t)
    (room : ∀ᶠ n : ℕ in atTop, ∀ t, 4*t ≤ 3*n → w n*f t ≤ 2^23*f n)
    (win : Target M k R a J K h H A B d w) :
    ∃ W : ℕ, ∀ n, 0 < n → maxCount n ≤ W*f n*n^(max (max d (56+a)) (A+12*H+4*h+106)) := by
  obtain ⟨C,E,pay⟩ := JointBatchBudget.step R B K
  obtain ⟨N,ok⟩ := eventually_atTop.mp win
  rw [show max (max d (56+a)) (A+12*H+4*h+106) =
    max (max (max d (56+a)) 60) (A+12*H+4*h+6+100) by omega]
  apply envelope (C := C) (B := E) mono pos
  filter_upwards [eventually_ge_atTop (N+2),eventually_ge_atTop 200000000,
    eventually_ge_atTop (1000*(A+12*H+4*h+6)+1),room] with n high large more small
  cases n with
  | zero => omega
  | succ m =>
    letI : NeZero m := ⟨by omega⟩
    rcases pay large more (ok m (by omega)) with ⟨L,le,t,ht,drop,fit⟩|inc
    · exact Or.inl ⟨L,t,ht,drop,(Nat.mul_le_mul_right _ le).trans (small t drop),fit⟩
    exact Or.inr inc

theorem degree (win : Target M k R a J K h H A B d (fun _ => 2^23)) :
    ∃ C : ℕ, IsolatedBound (fun n =>
      C*n^(max (max d (56+a)) (A+12*H+4*h+106))) := by
  obtain ⟨U,low⟩ := growth (f := fun _ => 1) monotone_const (fun _ => le_rfl)
    (Eventually.of_forall fun _ _ _ => le_rfl) win
  refine ⟨U,(bound_iff_isolated _).mp ((bound_iff_maxCount _).mpr ?_)⟩
  exact fun n hn => by simpa only [mul_one] using low n hn

theorem statement (win : Target M k R a J K h H A B d (fun _ => 2^23)) :
    ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
      Function.Injective p → (∀ j, q j ≠ 0) →
      (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
      (equilibria q p).encard ≤ (C*n^d : ℕ) := by
  obtain ⟨C,fit⟩ := degree win
  exact Challenge.polynomial_iff.mpr ⟨C,_,fit⟩

theorem subexp (win : ∀ s : ℕ, 0 < s → Target M k R a J K h H A B d (fun n => 2^(n/s))) :
    SignSpread.Rate.Subexp := by
  intro s hs
  let f : ℕ → ℕ := fun n => 2^(n/(2*s))
  have mono : Monotone f := fun _ _ le =>
    Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right le)
  have pos (t) : 1 ≤ f t := pow_pos (by decide : 0 < (2:ℕ)) (t/(2*s))
  have room (n t : ℕ) (drop : 4*t ≤ 3*n) :
      2^(n/(16*(2*s)))*f t ≤ 2^23*f n := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^23))
    have ok := JointBatchGrowth.scale (by omega : 0 < 2*s) drop
    unfold f
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨U,low⟩ := growth mono pos (Eventually.of_forall room) (win _ (by omega))
  filter_upwards [SignSpread.Rate.poly U (2*s) (max (max d (56+a)) (A+12*H+4*h+106))
    (by omega),eventually_gt_atTop 0] with n fit hn
  have le := low n hn
  rw [mul_right_comm] at le
  apply le.trans ((Nat.mul_le_mul_right _ fit).trans ?_)
  unfold f
  rw [← pow_add,← two_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hs).mpr
  rw [mul_assoc,mul_left_comm]
  exact Nat.div_mul_le_self _ _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchEither
